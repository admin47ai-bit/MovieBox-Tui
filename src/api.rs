//! Local JSON API plus the touch web UI used by `moviebox-tui serve`.
//!
//! Covers MovieBox and 4KHDHub: home, search, details, streams, subtitles,
//! favorites, recent plays, "play on this phone" and resumable downloads.
//!
//! The server listens on 127.0.0.1 only. It refuses requests whose Host header
//! is not a loopback name (DNS rebinding) and requires a custom header on POSTs
//! (so a web page on another site cannot trigger playback).

use std::collections::{HashMap, HashSet};
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::{Arc, Mutex};

use serde_json::{Value, json};
use tokio::io::{AsyncReadExt, AsyncWriteExt};
use tokio::net::{TcpListener, TcpStream};

use crate::favorites::{FavoriteItem, FavoritesManager};
use crate::history::{HistoryManager, WatchHistoryItem};
use crate::providers::{
    CatalogItem, MediaDetails, MediaType, ProviderKind, Release, SubtitleOption,
};
use crate::service::MovieBoxService;

const INDEX_HTML: &str = include_str!("../web/index.html");
const MANIFEST: &str = r##"{"name":"MovieBox","short_name":"MovieBox","description":"Search, play and download movies and series","start_url":"/","scope":"/","display":"standalone","orientation":"any","background_color":"#0A0C12","theme_color":"#0A0C12","icons":[{"src":"/icon-192.png","sizes":"192x192","type":"image/png","purpose":"any"},{"src":"/icon-512.png","sizes":"512x512","type":"image/png","purpose":"any"},{"src":"/icon-maskable.png","sizes":"512x512","type":"image/png","purpose":"maskable"}]}"##;
/// Network-first app shell: always loads the newest page, and shows the last copy if the
/// server is not reachable. API calls are never cached.
const SW_JS: &str = r##"const C="mb-shell-v1";
self.addEventListener("install",()=>self.skipWaiting());
self.addEventListener("activate",e=>e.waitUntil(caches.keys().then(k=>Promise.all(k.filter(x=>x!==C).map(x=>caches.delete(x)))).then(()=>self.clients.claim())));
self.addEventListener("fetch",e=>{const r=e.request;if(r.mode!=="navigate")return;
e.respondWith(fetch(r).then(res=>{if(res.ok){const copy=res.clone();caches.open(C).then(c=>c.put("/",copy));}return res;})
.catch(()=>caches.match("/").then(m=>m||new Response("The MovieBox server is not running. Start it in Termux, then reload.",{status:503,headers:{"Content-Type":"text/plain"}}))));});"##;
static ICON_192: &[u8] = include_bytes!("../web/icon-192.png");
static ICON_512: &[u8] = include_bytes!("../web/icon-512.png");
static ICON_MASKABLE: &[u8] = include_bytes!("../web/icon-maskable.png");
const MAX_REQUEST_BYTES: usize = 64 * 1024;
const HOME_TAB_ID: &str = "2";

type Reply = (u16, &'static str, Vec<u8>);

struct ApiState {
    service: Arc<MovieBoxService>,
    inited: AtomicBool,
    details: Mutex<HashMap<String, MediaDetails>>,
    releases: Mutex<HashMap<String, Vec<Release>>>,
    subtitles: Mutex<HashMap<String, Vec<SubtitleOption>>>,
    jobs: Mutex<HashMap<u64, Job>>,
    next_job: AtomicU64,
    /// PIN for other devices on the Wi-Fi (set only when started with `--lan`).
    pin: Option<String>,
    sessions: Mutex<HashSet<String>>,
    login_guard: Mutex<LoginGuard>,
    /// Host names (besides IP addresses) other devices may use, e.g. the tunnel's address.
    public_hosts: Mutex<Vec<String>>,
    /// True when reachable from the internet: longer lockouts.
    strict: bool,
    links: Mutex<Vec<(String, Link)>>,
    /// The port this server listens on (the converter reads our own stream link through it).
    port: u16,
    /// Resolved 4KHDHub file links, kept briefly so Play then Download (or a retry) is instant.
    resolved: Mutex<HashMap<String, (std::time::Instant, Resolved)>>,
}

#[derive(Default)]
struct LoginGuard {
    /// Per client: (failed attempts, locked until)
    per_client: HashMap<String, (u32, Option<std::time::Instant>)>,
    recent_fails: Vec<std::time::Instant>,
    global_lock: Option<std::time::Instant>,
}

/// How the server was started.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ServeOptions {
    pub port: u16,
    /// Let other devices on the same Wi-Fi connect.
    pub lan: bool,
    /// Open a free Cloudflare quick tunnel so any network can connect.
    pub tunnel: bool,
    /// A host name you already forward to this server (Tailscale Funnel, ngrok, your own domain).
    pub public_host: Option<String>,
    pub pin: Option<String>,
}

impl Default for ServeOptions {
    fn default() -> Self {
        Self {
            port: 8787,
            lan: false,
            tunnel: false,
            public_host: None,
            pin: None,
        }
    }
}

impl ServeOptions {
    /// Anyone other than the phone itself may connect, so a PIN is required.
    pub fn protected(&self) -> bool {
        self.lan || self.internet()
    }
    pub fn internet(&self) -> bool {
        self.tunnel || self.public_host.is_some()
    }
}

/// "https://My.Host.com:443/path" -> "my.host.com". None if it is not a plain host name.
pub fn normalize_host(input: &str) -> Option<String> {
    let t = input.trim().to_ascii_lowercase();
    let t = t
        .strip_prefix("https://")
        .or_else(|| t.strip_prefix("http://"))
        .unwrap_or(&t);
    let t = t.split(['/', '?', '#']).next().unwrap_or("");
    let t = t
        .rsplit_once(':')
        .filter(|(_, p)| p.chars().all(|c| c.is_ascii_digit()))
        .map_or(t, |(h, _)| h);
    let ok = !t.is_empty()
        && t.len() <= 253
        && t.contains('.')
        && t.split('.')
            .all(|l| !l.is_empty() && l.chars().all(|c| c.is_ascii_alphanumeric() || c == '-'));
    ok.then(|| t.to_string())
}

/// Finds the address cloudflared prints when its quick tunnel is ready.
fn extract_tunnel_url(line: &str) -> Option<String> {
    line.split_whitespace().find_map(|token| {
        let host = token.strip_prefix("https://")?;
        (host.ends_with(".trycloudflare.com")
            && host != "api.trycloudflare.com"
            && host
                .chars()
                .all(|c| c.is_ascii_alphanumeric() || c == '-' || c == '.'))
        .then(|| host.to_string())
    })
}

/// A one-off stream/file link handed to another device (laptop browser or player).
#[derive(Clone)]
struct Link {
    url: String,
    headers: Vec<(String, String)>,
    filename: String,
    subtitle: Option<String>,
}

const MAX_LINKS: usize = 40;

#[derive(Clone, Copy, PartialEq, Eq)]
enum JobStatus {
    Preparing,
    Downloading,
    Paused,
    Done,
    Failed,
}

impl JobStatus {
    fn key(self) -> &'static str {
        match self {
            Self::Preparing => "preparing",
            Self::Downloading => "downloading",
            Self::Paused => "paused",
            Self::Done => "done",
            Self::Failed => "failed",
        }
    }
}

#[derive(Clone)]
struct DownloadReq {
    provider: ProviderKind,
    id: String,
    season: usize,
    episode: usize,
    release_index: usize,
    mirror_index: Option<usize>,
}

struct Job {
    title: String,
    label: String,
    req: DownloadReq,
    status: JobStatus,
    downloaded: u64,
    total: Option<u64>,
    speed: f64,
    error: Option<String>,
    path: Option<String>,
    cancel: Arc<AtomicBool>,
    generation: u64,
}

struct Request {
    method: String,
    path: String,
    query: HashMap<String, String>,
    host: String,
    has_ui_header: bool,
    range: Option<String>,
    cookie: String,
    /// True for the phone itself (loopback) and for anyone holding a valid PIN session.
    trusted: bool,
    /// True when the request comes from another device: a non-loopback address, or a
    /// tunnel/proxy running on this phone (it adds forwarding headers).
    remote: bool,
    /// Forwarding headers were present (the request came through a tunnel or proxy).
    proxied: bool,
    /// The visitor used https (seen through the tunnel).
    https: bool,
    /// Who is asking, for PIN attempt limits.
    client: String,
    body: Vec<u8>,
}

pub async fn serve(opts: ServeOptions) -> std::io::Result<()> {
    let port = opts.port;
    let bind_addr = if opts.lan { "0.0.0.0" } else { "127.0.0.1" };
    let listener = TcpListener::bind((bind_addr, port)).await?;
    let pin = if opts.protected() {
        Some(opts.pin.clone().unwrap_or_else(|| {
            use rand::RngExt;
            if opts.internet() {
                format!("{:010}", rand::rng().random_range(0..10_000_000_000u64))
            } else {
                format!("{:06}", rand::rng().random_range(0..1_000_000u32))
            }
        }))
    } else {
        None
    };
    let state = Arc::new(ApiState {
        service: Arc::new(MovieBoxService::new()),
        inited: AtomicBool::new(false),
        details: Mutex::new(HashMap::new()),
        releases: Mutex::new(HashMap::new()),
        subtitles: Mutex::new(HashMap::new()),
        jobs: Mutex::new(HashMap::new()),
        next_job: AtomicU64::new(1),
        pin: pin.clone(),
        sessions: Mutex::new(HashSet::new()),
        login_guard: Mutex::new(LoginGuard::default()),
        public_hosts: Mutex::new(opts.public_host.clone().into_iter().collect()),
        strict: opts.internet(),
        links: Mutex::new(Vec::new()),
        port,
        resolved: Mutex::new(HashMap::new()),
    });
    println!("MovieBox phone app is running.");
    println!("On this phone, open http://127.0.0.1:{port} in Chrome.");
    if opts.lan {
        match lan_ip() {
            Some(ip) => println!("Same Wi-Fi: open http://{ip}:{port}"),
            None => println!("Same Wi-Fi: open http://<this phone's Wi-Fi address>:{port}"),
        }
    }
    if let Some(host) = &opts.public_host {
        println!("Your own address: https://{host}  (forward it to http://127.0.0.1:{port})");
    }
    if let Some(pin) = &pin {
        println!("PIN for other devices: {pin}");
        if opts.internet() {
            println!(
                "Anyone who has the link and the PIN can use this app from anywhere. Share them only with people you trust. Stop it with Ctrl+C when done."
            );
        } else {
            println!(
                "Anyone on your Wi-Fi who has the PIN can use this app. Stop it with Ctrl+C when done."
            );
        }
    } else {
        println!("Press Ctrl+C to stop.");
    }
    if opts.tunnel {
        println!("Starting the internet link (this takes a few seconds)...");
        tokio::spawn(run_tunnel(state.clone(), port));
    }
    loop {
        let (stream, peer) = listener.accept().await?;
        let state = state.clone();
        tokio::spawn(async move {
            if let Err(err) = handle(stream, peer, state, port).await {
                log::debug!("api connection error: {err}");
            }
        });
    }
}

/// Runs `cloudflared` (a free Cloudflare quick tunnel) and allows the address it reports.
async fn run_tunnel(state: Arc<ApiState>, port: u16) {
    use tokio::io::{AsyncBufReadExt, BufReader};
    let mut child = match tokio::process::Command::new("cloudflared")
        .args(["tunnel", "--no-autoupdate", "--url"])
        .arg(format!("http://127.0.0.1:{port}"))
        .stdin(std::process::Stdio::null())
        .stdout(std::process::Stdio::null())
        .stderr(std::process::Stdio::piped())
        .kill_on_drop(true)
        .spawn()
    {
        Ok(c) => c,
        Err(err) if err.kind() == std::io::ErrorKind::NotFound => {
            println!(
                "Internet link NOT started: cloudflared is not installed. In Termux run: pkg install cloudflared"
            );
            return;
        }
        Err(err) => {
            println!("Internet link NOT started: {err}");
            return;
        }
    };
    let Some(stderr) = child.stderr.take() else {
        return;
    };
    let mut lines = BufReader::new(stderr).lines();
    let mut announced = false;
    while let Ok(Some(line)) = lines.next_line().await {
        log::debug!("cloudflared: {line}");
        if !announced && let Some(host) = extract_tunnel_url(&line) {
            if let Ok(mut hosts) = state.public_hosts.lock() {
                hosts.push(host.clone());
            }
            announced = true;
            println!();
            println!("Open this on any device, on any network:");
            println!("    https://{host}");
            println!("Then enter the PIN above. This address changes every time you start.");
        }
    }
    println!("The internet link has stopped. Restart the server to get a new one.");
    let _ = child.wait().await;
}

/// The address other devices on the same Wi-Fi would use to reach this phone.
fn lan_ip() -> Option<std::net::IpAddr> {
    // Connecting a UDP socket sends nothing; it only asks the OS which address it would use.
    let socket = std::net::UdpSocket::bind("0.0.0.0:0").ok()?;
    socket.connect("192.0.2.1:9").ok()?;
    let ip = socket.local_addr().ok()?.ip();
    (!ip.is_loopback() && !ip.is_unspecified()).then_some(ip)
}

/// Host header rules. The phone itself uses 127.0.0.1/localhost. Other devices must use a
/// plain IP address or the one tunnel/public name you allowed (never any other name), which
/// blocks DNS-rebinding tricks from web pages.
fn host_allowed(host: &str, port: u16, remote: bool, public: &[String]) -> bool {
    let local = [format!("127.0.0.1:{port}"), format!("localhost:{port}")];
    if local.iter().any(|h| h.eq_ignore_ascii_case(host)) {
        return true;
    }
    if !remote {
        return false;
    }
    let name = host
        .rsplit_once(':')
        .filter(|(_, p)| !p.is_empty() && p.chars().all(|c| c.is_ascii_digit()))
        .map_or(host, |(n, _)| n);
    if public.iter().any(|p| p.eq_ignore_ascii_case(name)) {
        return true;
    }
    host.parse::<std::net::SocketAddr>()
        .is_ok_and(|addr| addr.port() == port)
}

fn cookie_value(cookies: &str, name: &str) -> Option<String> {
    cookies.split(';').find_map(|part| {
        let (k, v) = part.trim().split_once('=')?;
        (k == name).then(|| v.to_string())
    })
}

fn session_ok(state: &ApiState, cookies: &str) -> bool {
    cookie_value(cookies, "mb_session")
        .is_some_and(|c| state.sessions.lock().is_ok_and(|s| s.contains(&c)))
}

async fn handle(
    mut stream: TcpStream,
    peer: std::net::SocketAddr,
    state: Arc<ApiState>,
    port: u16,
) -> std::io::Result<()> {
    let mut request = match read_request(&mut stream).await {
        Some(r) => r,
        None => {
            return write_reply(&mut stream, json_err(400, "Bad request")).await;
        }
    };
    request.remote = !peer.ip().is_loopback() || request.proxied;
    if request.client.is_empty() {
        request.client = peer.ip().to_string();
    }
    let public_hosts = state
        .public_hosts
        .lock()
        .map(|h| h.clone())
        .unwrap_or_default();
    if !host_allowed(&request.host, port, request.remote, &public_hosts) {
        return write_reply(&mut stream, json_err(403, "Forbidden host")).await;
    }
    if request.method == "POST" && !request.has_ui_header {
        return write_reply(&mut stream, json_err(403, "Missing UI header")).await;
    }
    // The phone itself is trusted. Other devices need the PIN (a session cookie), except
    // for the page itself and the login calls. Stream links carry their own secret token.
    request.trusted = !request.remote || session_ok(&state, &request.cookie);
    let p = request.path.as_str();
    if p.starts_with("/s/") || p.starts_with("/sub/") {
        return serve_link(&mut stream, &state, &request).await;
    }
    if p.starts_with("/t/") {
        return serve_convert(&mut stream, &state, &request).await;
    }
    let open = matches!(
        p,
        "/" | "/index.html"
            | "/api/auth"
            | "/api/login"
            | "/manifest.webmanifest"
            | "/sw.js"
            | "/icon-192.png"
            | "/icon-512.png"
            | "/icon-maskable.png"
    );
    if !request.trusted && !open {
        return write_reply(&mut stream, json_err(401, "pin_required")).await;
    }
    let (reply, cookie) = if request.path == "/api/login" && request.method == "POST" {
        login(&state, &request)
    } else {
        (route(&state, &request).await, None)
    };
    write_reply_with(&mut stream, reply, cookie.as_deref()).await
}

fn login(state: &Arc<ApiState>, req: &Request) -> (Reply, Option<String>) {
    let Some(pin) = state.pin.as_deref() else {
        return (json_ok(json!({ "ok": true })), None);
    };
    let now = std::time::Instant::now();
    if let Ok(guard) = state.login_guard.lock() {
        if guard.global_lock.is_some_and(|until| until > now) {
            return (
                json_err(
                    429,
                    "Too many wrong PINs from many places. Try again in a few minutes.",
                ),
                None,
            );
        }
        if let Some((_, Some(until))) = guard.per_client.get(&req.client)
            && *until > now
        {
            let mins = (until.duration_since(now).as_secs() / 60) + 1;
            return (
                json_err(
                    429,
                    format!("Too many wrong PINs. Wait about {mins} min and try again."),
                ),
                None,
            );
        }
    }
    let given = serde_json::from_slice::<Value>(&req.body)
        .ok()
        .and_then(|b| {
            b.get("pin")
                .and_then(Value::as_str)
                .map(|p| p.trim().to_string())
        })
        .unwrap_or_default();
    let ok = given.len() == pin.len()
        && given
            .bytes()
            .zip(pin.bytes())
            .fold(0u8, |acc, (a, b)| acc | (a ^ b))
            == 0;
    if !ok {
        if let Ok(mut guard) = state.login_guard.lock() {
            if guard.per_client.len() > 200 {
                guard
                    .per_client
                    .retain(|_, (_, until)| until.is_some_and(|u| u > now));
            }
            let lock_for = std::time::Duration::from_secs(if state.strict { 300 } else { 60 });
            let entry = guard
                .per_client
                .entry(req.client.clone())
                .or_insert((0, None));
            entry.0 += 1;
            if entry.0 >= 5 {
                *entry = (0, Some(now + lock_for));
            }
            guard
                .recent_fails
                .retain(|t| now.duration_since(*t).as_secs() < 600);
            guard.recent_fails.push(now);
            if guard.recent_fails.len() >= 40 {
                guard.recent_fails.clear();
                guard.global_lock = Some(now + std::time::Duration::from_secs(600));
            }
        }
        return (json_err(401, "Wrong PIN."), None);
    }
    if let Ok(mut guard) = state.login_guard.lock() {
        guard.per_client.remove(&req.client);
    }
    let session = {
        use rand::RngExt;
        format!("{:032x}", rand::rng().random::<u128>())
    };
    if let Ok(mut sessions) = state.sessions.lock() {
        if sessions.len() > 50 {
            sessions.clear();
        }
        sessions.insert(session.clone());
    }
    let secure = if req.https { "; Secure" } else { "" };
    (
        json_ok(json!({ "ok": true })),
        Some(format!(
            "mb_session={session}; Path=/; HttpOnly; SameSite=Strict; Max-Age=2592000{secure}"
        )),
    )
}

async fn read_request(stream: &mut TcpStream) -> Option<Request> {
    let mut buf: Vec<u8> = Vec::with_capacity(2048);
    let mut chunk = [0u8; 2048];
    let header_end = loop {
        if let Some(pos) = find_subslice(&buf, b"\r\n\r\n") {
            break pos;
        }
        if buf.len() > MAX_REQUEST_BYTES {
            return None;
        }
        let n = stream.read(&mut chunk).await.ok()?;
        if n == 0 {
            return None;
        }
        buf.extend_from_slice(&chunk[..n]);
    };
    let head = String::from_utf8_lossy(&buf[..header_end]).to_string();
    let mut lines = head.split("\r\n");
    let request_line = lines.next()?;
    let mut parts = request_line.split_whitespace();
    let method = parts.next()?.to_ascii_uppercase();
    let target = parts.next()?;

    let mut host = String::new();
    let mut content_length = 0usize;
    let mut has_ui_header = false;
    let mut range = None;
    let mut cookie = String::new();
    let mut proxied = false;
    let mut https = false;
    let mut client = String::new();
    for line in lines {
        if let Some((name, value)) = line.split_once(':') {
            let name = name.trim().to_ascii_lowercase();
            let value = value.trim();
            match name.as_str() {
                "host" => host = value.to_string(),
                "content-length" => content_length = value.parse().unwrap_or(0),
                "x-moviebox-ui" => has_ui_header = value == "1",
                "range" => range = Some(value.to_string()),
                "cookie" => cookie = value.to_string(),
                // Added by tunnels and reverse proxies. A request that carries any of them did
                // not come from this phone, even though it arrives on 127.0.0.1.
                "cf-connecting-ip" => {
                    proxied = true;
                    client = value.to_string();
                }
                "x-forwarded-for" => {
                    proxied = true;
                    if client.is_empty() {
                        client = value.split(',').next().unwrap_or("").trim().to_string();
                    }
                }
                "x-real-ip" => {
                    proxied = true;
                    if client.is_empty() {
                        client = value.to_string();
                    }
                }
                "x-forwarded-proto" => {
                    proxied = true;
                    https |= value.to_ascii_lowercase().contains("https");
                }
                "cf-visitor" => {
                    proxied = true;
                    https |= value.to_ascii_lowercase().contains("https");
                }
                "forwarded" | "x-forwarded-host" | "cf-ray" | "tailscale-user-login" => {
                    proxied = true
                }
                _ => {}
            }
        }
    }
    if content_length > MAX_REQUEST_BYTES {
        return None;
    }
    let mut body = buf[header_end + 4..].to_vec();
    while body.len() < content_length {
        let n = stream.read(&mut chunk).await.ok()?;
        if n == 0 {
            return None;
        }
        body.extend_from_slice(&chunk[..n]);
    }
    body.truncate(content_length);

    let (path, query_str) = match target.split_once('?') {
        Some((p, q)) => (p.to_string(), q),
        None => (target.to_string(), ""),
    };
    let mut query = HashMap::new();
    for pair in query_str.split('&').filter(|p| !p.is_empty()) {
        let (k, v) = pair.split_once('=').unwrap_or((pair, ""));
        query.insert(percent_decode(k), percent_decode(v));
    }
    Some(Request {
        method,
        path,
        query,
        host,
        has_ui_header,
        range,
        cookie,
        trusted: false,
        remote: false,
        proxied,
        https,
        client,
        body,
    })
}

fn find_subslice(haystack: &[u8], needle: &[u8]) -> Option<usize> {
    haystack.windows(needle.len()).position(|w| w == needle)
}

fn percent_decode(s: &str) -> String {
    let s = s.replace('+', " ");
    percent_encoding::percent_decode_str(&s)
        .decode_utf8_lossy()
        .to_string()
}

fn reason_for(status: u16) -> &'static str {
    match status {
        200 => "OK",
        206 => "Partial Content",
        400 => "Bad Request",
        401 => "Unauthorized",
        403 => "Forbidden",
        404 => "Not Found",
        405 => "Method Not Allowed",
        409 => "Conflict",
        416 => "Range Not Satisfiable",
        422 => "Unprocessable Entity",
        429 => "Too Many Requests",
        500 => "Internal Server Error",
        501 => "Not Implemented",
        _ => "Bad Gateway",
    }
}

async fn write_reply(stream: &mut TcpStream, reply: Reply) -> std::io::Result<()> {
    write_reply_with(stream, reply, None).await
}

async fn write_reply_with(
    stream: &mut TcpStream,
    reply: Reply,
    set_cookie: Option<&str>,
) -> std::io::Result<()> {
    let (status, content_type, body) = reply;
    let reason = reason_for(status);
    let cookie_line = set_cookie
        .map(|c| format!("Set-Cookie: {c}\r\n"))
        .unwrap_or_default();
    let head = format!(
        "HTTP/1.1 {status} {reason}\r\nContent-Type: {content_type}\r\nContent-Length: {}\r\nCache-Control: no-store\r\nReferrer-Policy: no-referrer\r\nX-Content-Type-Options: nosniff\r\n{cookie_line}Connection: close\r\n\r\n",
        body.len()
    );
    stream.write_all(head.as_bytes()).await?;
    stream.write_all(&body).await?;
    stream.shutdown().await
}

fn json_ok(value: Value) -> Reply {
    (
        200,
        "application/json; charset=utf-8",
        serde_json::to_vec(&value).unwrap_or_default(),
    )
}

fn json_err(status: u16, message: impl Into<String>) -> Reply {
    (
        status,
        "application/json; charset=utf-8",
        serde_json::to_vec(&json!({ "error": message.into() })).unwrap_or_default(),
    )
}

async fn route(state: &Arc<ApiState>, req: &Request) -> Reply {
    match (req.method.as_str(), req.path.as_str()) {
        ("GET", "/") | ("GET", "/index.html") => (
            200,
            "text/html; charset=utf-8",
            INDEX_HTML.as_bytes().to_vec(),
        ),
        ("GET", "/manifest.webmanifest") => (
            200,
            "application/manifest+json",
            MANIFEST.as_bytes().to_vec(),
        ),
        ("GET", "/sw.js") => (
            200,
            "text/javascript; charset=utf-8",
            SW_JS.as_bytes().to_vec(),
        ),
        ("GET", "/icon-192.png") => (200, "image/png", ICON_192.to_vec()),
        ("GET", "/icon-512.png") => (200, "image/png", ICON_512.to_vec()),
        ("GET", "/icon-maskable.png") => (200, "image/png", ICON_MASKABLE.to_vec()),
        ("GET", "/api/health") => health(req),
        ("GET", "/api/auth") => json_ok(json!({
            "required": state.pin.is_some() && req.remote,
            "ok": req.trusted,
        })),
        ("POST", "/api/link") => link_create(state, req).await,
        ("GET", "/api/home") => home(state, req).await,
        ("GET", "/api/search") => search(state, req).await,
        ("GET", "/api/details") => details(state, req).await,
        ("GET", "/api/streams") => streams(state, req).await,
        ("GET", "/api/subtitles") => subtitles(state, req).await,
        ("GET", "/api/probe") => probe_link(state, req).await,
        ("GET", "/api/keyframe") => keyframe_link(state, req).await,
        ("GET", "/api/favorites") => favorites_list(),
        ("POST", "/api/favorites/toggle") => favorites_toggle(state, req).await,
        ("GET", "/api/recent") => recent_list(),
        ("POST", "/api/play") => play(state, req).await,
        ("POST", "/api/download") => download_start(state, req).await,
        ("GET", "/api/downloads") => downloads_list(state),
        ("POST", "/api/downloads/action") => downloads_action(state, req),
        _ => json_err(404, "Not found"),
    }
}

// ---------- helpers ----------

fn clean_title(raw: &str) -> String {
    let cleaned = crate::providers::moviebox::clean_moviebox_title(raw);
    if cleaned.trim().is_empty() {
        raw.to_string()
    } else {
        cleaned.to_string()
    }
}

fn media_kind(media_type: MediaType) -> &'static str {
    match media_type {
        MediaType::Movie => "movie",
        MediaType::Series => "series",
    }
}

fn catalog_json(item: &CatalogItem) -> Value {
    json!({
        "id": item.id.value,
        "provider": item.id.provider.cache_key(),
        "title": clean_title(&item.title),
        "type": media_kind(item.media_type),
        "year": item.year,
        "poster": item.poster_url,
        "seasons": item.season_count,
    })
}

/// Only the two sources this phone app supports. Anything else falls back to MovieBox.
fn provider_from(value: Option<&str>) -> ProviderKind {
    match value.map(|v| v.trim().to_ascii_lowercase()).as_deref() {
        Some("4khdhub") | Some("fourkhdhub") => ProviderKind::FourKHdHub,
        _ => ProviderKind::MovieBox,
    }
}

fn req_provider(req: &Request) -> ProviderKind {
    provider_from(req.query.get("provider").map(String::as_str))
}

fn body_provider(body: &Value) -> ProviderKind {
    provider_from(body.get("provider").and_then(Value::as_str))
}

fn param_usize(req: &Request, key: &str) -> usize {
    req.query.get(key).and_then(|v| v.parse().ok()).unwrap_or(0)
}

fn param_str<'a>(req: &'a Request, key: &str) -> &'a str {
    req.query.get(key).map(String::as_str).unwrap_or("")
}

async fn ensure_init(state: &ApiState) {
    if state.inited.load(Ordering::SeqCst) {
        return;
    }
    match state.service.init_moviebox().await {
        Ok(()) => state.inited.store(true, Ordering::SeqCst),
        Err(err) => log::warn!("moviebox init failed: {err}"),
    }
}

async fn cached_details(
    state: &ApiState,
    provider: ProviderKind,
    id: &str,
) -> Result<MediaDetails, String> {
    let key = format!("{}:{id}", provider.cache_key());
    if let Ok(map) = state.details.lock()
        && let Some(found) = map.get(&key)
    {
        return Ok(found.clone());
    }
    if provider == ProviderKind::MovieBox {
        ensure_init(state).await;
    }
    let fetched = state
        .service
        .details_typed(provider, id)
        .await
        .map_err(|e| e.to_string())?;
    if let Ok(mut map) = state.details.lock() {
        map.insert(key, fetched.clone());
    }
    Ok(fetched)
}

async fn cached_releases(
    state: &ApiState,
    provider: ProviderKind,
    id: &str,
    season: usize,
    episode: usize,
) -> Result<Vec<Release>, String> {
    let key = format!("{}:{id}:{season}:{episode}", provider.cache_key());
    if let Ok(map) = state.releases.lock()
        && let Some(found) = map.get(&key)
    {
        return Ok(found.clone());
    }
    if provider == ProviderKind::MovieBox {
        ensure_init(state).await;
    }
    let fetched = state
        .service
        .episode_streams(provider, id, season, episode)
        .await
        .map_err(|e| e.to_string())?;
    if let Ok(mut map) = state.releases.lock() {
        map.insert(key, fetched.clone());
    }
    Ok(fetched)
}

// ---------- routes ----------

fn health(req: &Request) -> Reply {
    let players: Vec<Value> = crate::player::detect()
        .into_iter()
        .map(|kind| json!({ "key": kind.config_key(), "label": kind.label() }))
        .collect();
    json_ok(json!({
        "ok": true,
        "version": env!("CARGO_PKG_VERSION"),
        "termux": crate::config::is_termux_environment(),
        "players": players,
        "remote": req.remote,
        "sources": [
            { "key": "moviebox", "label": "MovieBox" },
            { "key": "4khdhub", "label": "4KHDHub" },
        ],
    }))
}

async fn home(state: &Arc<ApiState>, req: &Request) -> Reply {
    ensure_init(state).await;
    let page = param_usize(req, "page").max(1);
    match state.service.homepage(HOME_TAB_ID, page).await {
        Ok((items, _metrics)) => json_ok(json!({
            "items": items.iter().map(catalog_json).collect::<Vec<_>>(),
        })),
        Err(err) => json_err(502, err),
    }
}

async fn search(state: &Arc<ApiState>, req: &Request) -> Reply {
    let query = param_str(req, "q").trim();
    if query.is_empty() {
        return json_ok(json!({ "items": [] }));
    }
    let provider = req_provider(req);
    if provider == ProviderKind::MovieBox {
        ensure_init(state).await;
    }
    let page = param_usize(req, "page").max(1);
    match state.service.search_typed(provider, query, page).await {
        Ok(items) => json_ok(json!({
            "provider": provider.cache_key(),
            "items": items.iter().map(catalog_json).collect::<Vec<_>>(),
        })),
        Err(err) => json_err(502, err.to_string()),
    }
}

async fn details(state: &Arc<ApiState>, req: &Request) -> Reply {
    let id = param_str(req, "id");
    if id.is_empty() {
        return json_err(400, "Missing id");
    }
    let provider = req_provider(req);
    let d = match cached_details(state, provider, id).await {
        Ok(d) => d,
        Err(err) => return json_err(502, err),
    };
    let favorite = FavoritesManager::new()
        .items
        .iter()
        .any(|f| f.subject_id == d.id.value && f.provider == provider.cache_key());
    let seasons: Vec<Value> = d
        .seasons
        .iter()
        .map(|s| {
            json!({
                "number": s.number,
                "episodes": s.episodes.iter().map(|e| json!({
                    "number": e.number,
                    "title": e.title,
                })).collect::<Vec<_>>(),
            })
        })
        .collect();
    json_ok(json!({
        "id": d.id.value,
        "provider": provider.cache_key(),
        "title": clean_title(&d.title),
        "type": if d.is_series() { "series" } else { "movie" },
        "year": d.year,
        "description": d.description,
        "tagline": d.tagline,
        "rating": d.imdb_rating,
        "director": d.director,
        "stars": d.stars,
        "duration": d.duration,
        "genres": d.genres,
        "poster": d.poster_url,
        "seasons": seasons,
        "favorite": favorite,
        "dubs": d.dubs.iter().map(|dub| json!({
            "id": dub.subject_id,
            "language": dub.language,
            "label": dub.label,
        })).collect::<Vec<_>>(),
    }))
}

async fn streams(state: &Arc<ApiState>, req: &Request) -> Reply {
    let id = param_str(req, "id");
    if id.is_empty() {
        return json_err(400, "Missing id");
    }
    let season = param_usize(req, "season");
    let episode = param_usize(req, "episode");
    let provider = req_provider(req);
    match cached_releases(state, provider, id, season, episode).await {
        Ok(releases) => {
            let list: Vec<Value> = releases
                .iter()
                .enumerate()
                .map(|(index, r)| {
                    json!({
                        "index": index,
                        "name": r.filename,
                        "quality": r.quality,
                        "codec": r.codec,
                        "language": r.language,
                        "size": r.size_bytes,
                        "playable": !r.mirrors.is_empty(),
                        "mirrors": r.mirrors.iter().enumerate().map(|(i, m)| json!({
                            "index": i,
                            "label": m.label,
                        })).collect::<Vec<_>>(),
                    })
                })
                .collect();
            json_ok(json!({ "releases": list }))
        }
        Err(err) => json_err(502, err),
    }
}

async fn subtitles(state: &Arc<ApiState>, req: &Request) -> Reply {
    let id = param_str(req, "id");
    if id.is_empty() {
        return json_err(400, "Missing id");
    }
    let season = param_usize(req, "season");
    let episode = param_usize(req, "episode");
    let release_index = param_usize(req, "release");
    let provider = req_provider(req);
    if provider != ProviderKind::MovieBox {
        return json_ok(json!({ "subtitles": [] }));
    }
    let releases = match cached_releases(state, provider, id, season, episode).await {
        Ok(r) => r,
        Err(err) => return json_err(502, err),
    };
    let Some(resource_id) = releases
        .get(release_index)
        .and_then(|r| r.resource_id.clone())
        .or_else(|| releases.iter().find_map(|r| r.resource_id.clone()))
    else {
        return json_ok(json!({ "subtitles": [] }));
    };
    let siblings = match cached_details(state, provider, id).await {
        Ok(d) => d.sibling_ids(),
        Err(_) => vec![id.to_string()],
    };
    let fetched = tokio::time::timeout(
        std::time::Duration::from_secs(15),
        state
            .service
            .get_ext_captions(id, &resource_id, &siblings, season, episode),
    )
    .await;
    let options = match fetched {
        Ok(Ok(list)) => list,
        Ok(Err(err)) => return json_err(502, err),
        Err(_) => Vec::new(),
    };
    let names: Vec<Value> = options
        .iter()
        .enumerate()
        .map(|(index, s)| json!({ "index": index, "name": s.name }))
        .collect();
    if let Ok(mut map) = state.subtitles.lock() {
        map.insert(format!("{id}:{season}:{episode}"), options);
    }
    json_ok(json!({ "subtitles": names }))
}

fn favorites_list() -> Reply {
    let manager = FavoritesManager::new();
    let items: Vec<Value> = manager
        .items
        .iter()
        .rev()
        .map(|f| {
            json!({
                "id": f.subject_id,
                "provider": f.provider,
                "title": f.title,
                "type": if f.stype == 2 { "series" } else { "movie" },
                "year": f.release_year,
                "poster": f.cover_url,
            })
        })
        .collect();
    json_ok(json!({ "items": items }))
}

async fn favorites_toggle(state: &Arc<ApiState>, req: &Request) -> Reply {
    let Ok(body) = serde_json::from_slice::<Value>(&req.body) else {
        return json_err(400, "Invalid JSON");
    };
    let Some(id) = body.get("id").and_then(Value::as_str) else {
        return json_err(400, "Missing id");
    };
    let provider = body_provider(&body);
    let details = match cached_details(state, provider, id).await {
        Ok(d) => d,
        Err(err) => return json_err(502, err),
    };
    let mut manager = FavoritesManager::new();
    let item = FavoriteItem::from_details(provider.cache_key(), &details);
    let favorite = manager.toggle(item);
    json_ok(json!({ "favorite": favorite }))
}

fn recent_list() -> Reply {
    let manager = HistoryManager::new();
    let items: Vec<Value> = manager
        .recent
        .iter()
        .take(20)
        .map(|h| {
            json!({
                "id": h.subject_id,
                "provider": h.provider,
                "title": h.title,
                "type": if h.stype == 2 { "series" } else { "movie" },
                "year": h.release_year,
                "poster": h.cover_url,
                "season": h.season,
                "episode": h.episode,
            })
        })
        .collect();
    json_ok(json!({ "items": items }))
}

async fn play(state: &Arc<ApiState>, req: &Request) -> Reply {
    let Ok(body) = serde_json::from_slice::<Value>(&req.body) else {
        return json_err(400, "Invalid JSON");
    };
    let Some(id) = body.get("id").and_then(Value::as_str) else {
        return json_err(400, "Missing id");
    };
    let season = body.get("season").and_then(Value::as_u64).unwrap_or(0) as usize;
    let episode = body.get("episode").and_then(Value::as_u64).unwrap_or(0) as usize;
    let release_index = body.get("release").and_then(Value::as_u64).unwrap_or(0) as usize;
    let subtitle_index = body
        .get("subtitle")
        .and_then(Value::as_u64)
        .map(|v| v as usize);
    let player_key = body.get("player").and_then(Value::as_str).unwrap_or("");
    let provider = body_provider(&body);

    let target = DownloadReq {
        provider,
        id: id.to_string(),
        season,
        episode,
        release_index,
        mirror_index: body
            .get("mirror")
            .and_then(Value::as_u64)
            .map(|m| m as usize),
    };
    let resolved =
        match resolve_link(state, &target, crate::providers::ResolutionIntent::Playback).await {
            Ok(r) => r,
            Err((status, message)) => return json_err(status, message),
        };
    let (url, headers, max_height) = (resolved.url, resolved.headers, resolved.max_height);

    let subtitle_url = subtitle_index.and_then(|index| {
        state
            .subtitles
            .lock()
            .ok()
            .and_then(|map| map.get(&format!("{id}:{season}:{episode}")).cloned())
            .and_then(|list| list.get(index).map(|s| s.url.clone()))
    });

    let available = crate::player::detect();
    if available.is_empty() {
        return json_err(
            422,
            "No video player found. In Termux run: pkg install termux-tools termux-am",
        );
    }
    let kind = crate::player::PlayerKind::parse(player_key)
        .filter(|k| available.contains(k))
        .unwrap_or(available[0]);

    // Same rule the terminal app uses: streams that need special headers (and every
    // Android play with subtitles) go through a small local proxy that adds them,
    // because Android players cannot send those headers themselves.
    let is_android = kind == crate::player::PlayerKind::AndroidIntent;
    let has_extra_headers = headers.iter().any(|(name, _)| {
        !name.eq_ignore_ascii_case("referer") && !name.eq_ignore_ascii_case("user-agent")
    });
    let needs_proxy = crate::player::is_dash_url(&url)
        || (kind == crate::player::PlayerKind::Vlc && has_extra_headers)
        || (is_android && (!headers.is_empty() || subtitle_url.is_some()));
    let mut effective_link = url.clone();
    let mut effective_sub = subtitle_url.clone();
    if needs_proxy {
        let (link_c, headers_c) = (url.clone(), headers.clone());
        let sidecar_sub = if is_android {
            subtitle_url.clone()
        } else {
            None
        };
        let spawned = tokio::task::spawn_blocking(move || {
            crate::proxy::spawn_sidecar(&link_c, &headers_c, sidecar_sub.as_deref(), max_height)
        })
        .await
        .unwrap_or_else(|e| Err(format!("join error: {e}")));
        match spawned {
            Ok((local_url, mut child)) => {
                if is_android {
                    effective_sub = subtitle_url
                        .as_deref()
                        .and_then(|remote| proxy_sub_url(&local_url, remote));
                }
                effective_link = local_url;
                // Reap the helper when it exits on its own (it stops after 10 idle minutes).
                std::thread::spawn(move || {
                    let _ = child.wait();
                });
            }
            Err(err) => {
                if matches!(
                    kind,
                    crate::player::PlayerKind::Mpv | crate::player::PlayerKind::Iina
                ) {
                    log::warn!("stream proxy failed ({err}); playing directly");
                } else {
                    return json_err(502, format!("The stream helper could not start: {err}"));
                }
            }
        }
    }

    if let Err(err) = launch(
        kind,
        &effective_link,
        effective_sub.as_deref(),
        &headers,
        max_height,
    )
    .await
    {
        return json_err(502, err);
    }

    if let Ok(details) = cached_details(state, provider, id).await {
        let item = WatchHistoryItem::from_details(provider.cache_key(), &details, season, episode);
        let mut history = HistoryManager::new();
        history.record_start(&item, 0);
        history.save();
    }
    json_ok(json!({ "started": true, "player": kind.label() }))
}

#[derive(Clone)]
struct Resolved {
    url: String,
    headers: Vec<(String, String)>,
    max_height: Option<u64>,
    filename: String,
}

/// Turns a chosen quality + server into a direct file link. For 4KHDHub a chosen server
/// opens only that hoster page; "auto" (no server given) tries every hoster at once and
/// keeps the best working one, which is what the terminal app does.
async fn resolve_link(
    state: &Arc<ApiState>,
    target: &DownloadReq,
    intent: crate::providers::ResolutionIntent,
) -> Result<Resolved, (u16, String)> {
    let DownloadReq {
        provider,
        id,
        season,
        episode,
        release_index,
        mirror_index,
    } = target.clone();
    let id = id.as_str();
    let releases = cached_releases(state, provider, id, season, episode)
        .await
        .map_err(|e| (502, e))?;
    let Some(release) = releases.get(release_index) else {
        return Err((
            422,
            "That quality is no longer available. Reload the list.".into(),
        ));
    };
    let mirror = release.mirrors.get(mirror_index.unwrap_or(0));
    let Some(mirror) = mirror.or_else(|| release.mirrors.first()) else {
        return Err((422, "No playable link was found for this quality.".into()));
    };
    let mut max_height = Some(release.resolution_u64()).filter(|&h| h > 0);
    let filename = release.filename.clone();
    if provider != ProviderKind::FourKHdHub {
        return Ok(Resolved {
            url: mirror.resolver_url.clone(),
            headers: mirror.headers.clone(),
            max_height,
            filename,
        });
    }
    let cache_key = format!(
        "{id}:{season}:{episode}:{release_index}:{}:{intent:?}",
        mirror_index.map_or("auto".to_string(), |m| m.to_string())
    );
    if let Ok(mut cache) = state.resolved.lock() {
        cache.retain(|_, (at, _)| at.elapsed() < std::time::Duration::from_secs(300));
        if let Some((_, hit)) = cache.get(&cache_key) {
            return Ok(hit.clone());
        }
    }
    let mut chosen = release.clone();
    if mirror_index.is_some() {
        chosen.mirrors = vec![mirror.clone()];
    }
    let resolved = tokio::time::timeout(
        std::time::Duration::from_secs(30),
        state.service.resolve_fourk_release(&chosen, intent),
    )
    .await;
    match resolved {
        Ok(Ok(source)) => {
            max_height = source.max_height.or(max_height);
            let out = Resolved {
                url: source.url,
                headers: source.headers,
                max_height,
                filename,
            };
            if let Ok(mut cache) = state.resolved.lock() {
                cache.insert(cache_key, (std::time::Instant::now(), out.clone()));
            }
            Ok(out)
        }
        Ok(Err(err)) => Err((
            502,
            format!(
                "{}{}",
                err.user_message(ProviderKind::FourKHdHub),
                if mirror_index.is_some() {
                    " Try another server, or choose Auto."
                } else {
                    " Try another quality."
                }
            ),
        )),
        Err(_) => Err((
            502,
            if mirror_index.is_some() {
                "4KHDHub took too long to answer. Try another server, or choose Auto.".into()
            } else {
                "4KHDHub took too long to answer. Try another quality.".into()
            },
        )),
    }
}

// ---------- downloads ----------

fn update_job(state: &ApiState, job_id: u64, generation: u64, f: impl FnOnce(&mut Job)) {
    if let Ok(mut jobs) = state.jobs.lock()
        && let Some(job) = jobs.get_mut(&job_id)
        && job.generation == generation
    {
        f(job);
    }
}

fn already_downloaded(dir: &std::path::Path, base: &str) -> bool {
    ["mp4", "mkv", "webm", "ts"].iter().any(|ext| {
        let file = dir.join(format!("{base}.{ext}"));
        let partial = dir.join(format!("{base}.{ext}.part"));
        let partial_meta = dir.join(format!("{base}.{ext}.part.json"));
        std::fs::metadata(&file).is_ok_and(|m| m.len() > 1024 * 1024)
            && !partial.exists()
            && !partial_meta.exists()
    })
}

fn start_job(state: &Arc<ApiState>, job_id: u64) {
    let (req, cancel, generation) = {
        let Ok(mut jobs) = state.jobs.lock() else {
            return;
        };
        let Some(job) = jobs.get_mut(&job_id) else {
            return;
        };
        job.generation += 1;
        job.cancel = Arc::new(AtomicBool::new(false));
        job.status = JobStatus::Preparing;
        job.error = None;
        job.speed = 0.0;
        (job.req.clone(), job.cancel.clone(), job.generation)
    };
    let state = state.clone();
    tokio::spawn(async move {
        let fail = |message: String| {
            update_job(&state, job_id, generation, |job| {
                job.status = JobStatus::Failed;
                job.error = Some(message);
            });
        };
        let resolved =
            match resolve_link(&state, &req, crate::providers::ResolutionIntent::Download).await {
                Ok(r) => r,
                Err((_, message)) => return fail(message),
            };
        if cancel.load(Ordering::Relaxed) {
            update_job(&state, job_id, generation, |job| {
                job.status = JobStatus::Paused
            });
            return;
        }
        if crate::player::is_dash_url(&resolved.url) {
            return fail(
                "This stream type cannot be saved as a file. Pick another quality or server."
                    .into(),
            );
        }
        let details = match cached_details(&state, req.provider, &req.id).await {
            Ok(d) => d,
            Err(err) => return fail(err),
        };
        if crate::config::is_termux_environment()
            && let Some(home) = dirs::home_dir()
            && !home.join("storage/downloads").exists()
        {
            return fail(
                "Phone storage is not linked yet. In Termux run: termux-setup-storage, allow access, then try again."
                    .into(),
            );
        }
        let raw_title = clean_title(&details.title);
        let safe_title = crate::download::safe_file_stem(&raw_title);
        let base_dir = crate::service::resolve_download_dir(None);
        let (target_dir, base_name) = crate::download::resolve_media_target(
            &base_dir,
            &safe_title,
            details.is_series(),
            req.season,
            req.episode,
        );
        let extension = pick_extension(&resolved.url, &resolved.filename);
        if already_downloaded(&target_dir, &base_name) {
            return fail("Already downloaded. Look in your Downloads folder.".into());
        }
        if let Err(err) = tokio::fs::create_dir_all(&target_dir).await {
            return fail(format!("Could not create the download folder: {err}"));
        }
        let destination = target_dir.join(format!("{base_name}.{extension}"));
        let shown = destination.display().to_string();
        update_job(&state, job_id, generation, |job| {
            job.status = JobStatus::Downloading;
            job.path = Some(shown);
        });

        let mut builder = crate::net::http_client_builder_base()
            .connect_timeout(std::time::Duration::from_secs(15))
            .tcp_keepalive(std::time::Duration::from_secs(30));
        let mut has_ua = false;
        let mut header_map = reqwest::header::HeaderMap::new();
        for (k, v) in &resolved.headers {
            if k.eq_ignore_ascii_case("user-agent") {
                has_ua = true;
                builder = builder.user_agent(v);
            } else if let (Ok(name), Ok(val)) = (
                reqwest::header::HeaderName::from_bytes(k.as_bytes()),
                reqwest::header::HeaderValue::from_str(v),
            ) {
                header_map.insert(name, val);
            }
        }
        if !has_ua {
            builder = builder.user_agent(state.service.user_agent().to_string());
        }
        let client = builder
            .default_headers(header_map)
            .build()
            .unwrap_or_else(|_| state.service.http_client().clone());

        let progress_state = state.clone();
        let mut last = std::time::Instant::now() - std::time::Duration::from_secs(1);
        let outcome = crate::download::download(
            &client,
            &resolved.url,
            &destination,
            cancel.clone(),
            move |p| {
                if last.elapsed() < std::time::Duration::from_millis(400) {
                    return;
                }
                last = std::time::Instant::now();
                update_job(&progress_state, job_id, generation, |job| {
                    job.status = JobStatus::Downloading;
                    job.downloaded = p.downloaded;
                    job.total = p.total;
                    job.speed = p.bytes_per_second;
                });
            },
        )
        .await;
        match outcome {
            Ok(crate::download::DownloadOutcome::Completed { bytes }) => {
                update_job(&state, job_id, generation, |job| {
                    job.status = JobStatus::Done;
                    job.downloaded = bytes;
                    job.total = Some(bytes);
                    job.speed = 0.0;
                });
            }
            Ok(crate::download::DownloadOutcome::Paused { bytes }) => {
                update_job(&state, job_id, generation, |job| {
                    job.status = JobStatus::Paused;
                    job.downloaded = bytes;
                    job.speed = 0.0;
                });
            }
            Err(err) => fail(err.user_message()),
        }
    });
}

async fn download_start(state: &Arc<ApiState>, req: &Request) -> Reply {
    let Ok(body) = serde_json::from_slice::<Value>(&req.body) else {
        return json_err(400, "Invalid JSON");
    };
    let Some(id) = body.get("id").and_then(Value::as_str) else {
        return json_err(400, "Missing id");
    };
    let provider = body_provider(&body);
    let number = |key: &str| body.get(key).and_then(Value::as_u64).unwrap_or(0) as usize;
    let dreq = DownloadReq {
        provider,
        id: id.to_string(),
        season: number("season"),
        episode: number("episode"),
        release_index: number("release"),
        mirror_index: body
            .get("mirror")
            .and_then(Value::as_u64)
            .map(|m| m as usize),
    };
    {
        let Ok(jobs) = state.jobs.lock() else {
            return json_err(500, "Busy, try again");
        };
        let duplicate = jobs.values().any(|j| {
            matches!(
                j.status,
                JobStatus::Preparing | JobStatus::Downloading | JobStatus::Paused
            ) && j.req.provider == dreq.provider
                && j.req.id == dreq.id
                && j.req.season == dreq.season
                && j.req.episode == dreq.episode
        });
        if duplicate {
            return json_err(409, "This is already in your Downloads.");
        }
        if jobs
            .values()
            .filter(|j| matches!(j.status, JobStatus::Preparing | JobStatus::Downloading))
            .count()
            >= 3
        {
            return json_err(
                429,
                "Three downloads are running. Wait for one to finish or pause it.",
            );
        }
    }
    let title = match cached_details(state, provider, id).await {
        Ok(d) => {
            let t = clean_title(&d.title);
            if d.is_series() {
                format!("{t} · S{} E{}", dreq.season, dreq.episode)
            } else {
                t
            }
        }
        Err(err) => return json_err(502, err),
    };
    let label = cached_releases(state, provider, id, dreq.season, dreq.episode)
        .await
        .ok()
        .and_then(|r| r.get(dreq.release_index).and_then(|r| r.quality.clone()))
        .unwrap_or_default();
    let job_id = state.next_job.fetch_add(1, Ordering::SeqCst);
    if let Ok(mut jobs) = state.jobs.lock() {
        jobs.insert(
            job_id,
            Job {
                title,
                label,
                req: dreq,
                status: JobStatus::Preparing,
                downloaded: 0,
                total: None,
                speed: 0.0,
                error: None,
                path: None,
                cancel: Arc::new(AtomicBool::new(false)),
                generation: 0,
            },
        );
    }
    start_job(state, job_id);
    json_ok(json!({ "started": true, "job": job_id }))
}

fn downloads_list(state: &Arc<ApiState>) -> Reply {
    let mut items: Vec<(u64, Value)> = Vec::new();
    if let Ok(jobs) = state.jobs.lock() {
        for (id, j) in jobs.iter() {
            items.push((
                *id,
                json!({
                    "id": id,
                    "title": j.title,
                    "label": j.label,
                    "status": j.status.key(),
                    "downloaded": j.downloaded,
                    "total": j.total,
                    "speed": j.speed,
                    "error": j.error,
                    "path": j.path,
                }),
            ));
        }
    }
    items.sort_by_key(|(id, _)| std::cmp::Reverse(*id));
    json_ok(json!({ "items": items.into_iter().map(|(_, v)| v).collect::<Vec<_>>() }))
}

fn downloads_action(state: &Arc<ApiState>, req: &Request) -> Reply {
    let Ok(body) = serde_json::from_slice::<Value>(&req.body) else {
        return json_err(400, "Invalid JSON");
    };
    let (Some(id), Some(action)) = (
        body.get("id").and_then(Value::as_u64),
        body.get("action").and_then(Value::as_str),
    ) else {
        return json_err(400, "Missing id or action");
    };
    let status = {
        let Ok(mut jobs) = state.jobs.lock() else {
            return json_err(500, "Busy, try again");
        };
        let Some(job) = jobs.get_mut(&id) else {
            return json_err(404, "That download is gone.");
        };
        match action {
            "pause" => {
                job.cancel.store(true, Ordering::Relaxed);
                if job.status == JobStatus::Preparing {
                    job.status = JobStatus::Paused;
                }
                job.status
            }
            "remove" => {
                job.cancel.store(true, Ordering::Relaxed);
                jobs.remove(&id);
                return json_ok(json!({ "ok": true }));
            }
            "resume" => {
                if !matches!(job.status, JobStatus::Paused | JobStatus::Failed) {
                    return json_err(409, "Nothing to resume.");
                }
                job.status
            }
            _ => return json_err(400, "Unknown action"),
        }
    };
    if action == "resume" && status != JobStatus::Done {
        start_job(state, id);
    }
    json_ok(json!({ "ok": true }))
}

// ---------- links for other devices (laptop browser / VLC) ----------

fn pick_extension(url: &str, filename: &str) -> String {
    let known = |e: &String| matches!(e.as_str(), "mp4" | "mkv" | "webm" | "ts");
    url.split(['?', '#'])
        .next()
        .and_then(|path| path.rsplit('.').next())
        .map(str::to_ascii_lowercase)
        .filter(known)
        .or_else(|| {
            filename
                .rsplit('.')
                .next()
                .map(str::to_ascii_lowercase)
                .filter(known)
        })
        .unwrap_or_else(|| "mp4".to_string())
}

fn srt_to_vtt(text: &str) -> String {
    let text = text.trim_start_matches('\u{feff}');
    if text.trim_start().starts_with("WEBVTT") {
        return text.to_string();
    }
    let mut out = String::from("WEBVTT\n\n");
    for line in text.replace("\r\n", "\n").lines() {
        if line.contains("-->") {
            out.push_str(&line.replace(',', "."));
        } else {
            out.push_str(line);
        }
        out.push('\n');
    }
    out
}

fn stream_client() -> &'static reqwest::Client {
    static CLIENT: std::sync::OnceLock<reqwest::Client> = std::sync::OnceLock::new();
    CLIENT.get_or_init(|| {
        crate::net::http_client_builder_base()
            .connect_timeout(std::time::Duration::from_secs(15))
            .read_timeout(std::time::Duration::from_secs(60))
            .tcp_keepalive(std::time::Duration::from_secs(30))
            // Keep connections to the video host open so a seek or resume does not pay for a new one.
            .pool_idle_timeout(std::time::Duration::from_secs(90))
            .pool_max_idle_per_host(8)
            .tcp_nodelay(true)
            .build()
            .unwrap_or_default()
    })
}

fn encode_path_segment(name: &str) -> String {
    percent_encoding::utf8_percent_encode(name, percent_encoding::NON_ALPHANUMERIC).to_string()
}

async fn link_create(state: &Arc<ApiState>, req: &Request) -> Reply {
    let Ok(body) = serde_json::from_slice::<Value>(&req.body) else {
        return json_err(400, "Invalid JSON");
    };
    let Some(id) = body.get("id").and_then(Value::as_str) else {
        return json_err(400, "Missing id");
    };
    let provider = body_provider(&body);
    let number = |key: &str| body.get(key).and_then(Value::as_u64).unwrap_or(0) as usize;
    let (season, episode) = (number("season"), number("episode"));
    let target = DownloadReq {
        provider,
        id: id.to_string(),
        season,
        episode,
        release_index: number("release"),
        mirror_index: body
            .get("mirror")
            .and_then(Value::as_u64)
            .map(|m| m as usize),
    };
    let intent = if body
        .get("download")
        .and_then(Value::as_bool)
        .unwrap_or(false)
    {
        crate::providers::ResolutionIntent::Download
    } else {
        crate::providers::ResolutionIntent::Playback
    };
    let resolved = match resolve_link(state, &target, intent).await {
        Ok(r) => r,
        Err((status, message)) => return json_err(status, message),
    };
    // Warm-up only: the page asks while the person is still choosing, so Play is instant later.
    if body
        .get("prefetch")
        .and_then(Value::as_bool)
        .unwrap_or(false)
    {
        return json_ok(json!({ "prefetched": true }));
    }
    if crate::player::is_dash_url(&resolved.url) || !crate::net::is_http_url(&resolved.url) {
        return json_err(
            422,
            "This stream type cannot be opened in a browser or saved as a file. Pick another quality or server.",
        );
    }
    let details = match cached_details(state, provider, id).await {
        Ok(d) => d,
        Err(err) => return json_err(502, err),
    };
    let stem = crate::download::safe_file_stem(&clean_title(&details.title));
    let name = if details.is_series() {
        format!("{stem} - S{season:02}E{episode:02}")
    } else {
        stem
    };
    let filename = format!(
        "{name}.{}",
        pick_extension(&resolved.url, &resolved.filename)
    );
    let subtitle = body
        .get("subtitle")
        .and_then(Value::as_u64)
        .and_then(|index| {
            state
                .subtitles
                .lock()
                .ok()
                .and_then(|map| map.get(&format!("{id}:{season}:{episode}")).cloned())
                .and_then(|list| list.get(index as usize).map(|s| s.url.clone()))
        })
        .filter(|u| crate::net::is_http_url(u));
    let token = {
        use rand::RngExt;
        format!("{:032x}", rand::rng().random::<u128>())
    };
    let has_sub = subtitle.is_some();
    if let Ok(mut links) = state.links.lock() {
        if links.len() >= MAX_LINKS {
            links.remove(0);
        }
        links.push((
            token.clone(),
            Link {
                url: resolved.url,
                headers: resolved.headers,
                filename: filename.clone(),
                subtitle,
            },
        ));
    }
    json_ok(json!({
        "url": format!("/s/{token}/{}", encode_path_segment(&filename)),
        "m3u": format!("/s/{token}/play.m3u"),
        "sub": has_sub.then(|| format!("/sub/{token}.vtt")),
        "name": filename,
    }))
}

// ---------- compatibility mode: ffmpeg converts what the browser cannot play ----------

static ACTIVE_CONVERSIONS: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
const MAX_CONVERSIONS: usize = 3;
const NO_FFMPEG: &str = "ffmpeg is not installed on the phone. In Termux run: pkg install ffmpeg";

/// Holds one of the few conversion slots (each one uses a lot of the phone's CPU).
struct ConversionSlot;

impl ConversionSlot {
    fn take() -> Option<Self> {
        use std::sync::atomic::Ordering::SeqCst;
        if ACTIVE_CONVERSIONS.fetch_add(1, SeqCst) >= MAX_CONVERSIONS {
            ACTIVE_CONVERSIONS.fetch_sub(1, SeqCst);
            None
        } else {
            Some(Self)
        }
    }
}

impl Drop for ConversionSlot {
    fn drop(&mut self) {
        ACTIVE_CONVERSIONS.fetch_sub(1, std::sync::atomic::Ordering::SeqCst);
    }
}

#[derive(Debug, PartialEq)]
struct ConvertOpts {
    start: f64,
    video_copy: bool,
    audio_copy: bool,
    height: u32,
    audio_index: usize,
    hvc1: bool,
}

fn convert_opts(query: &HashMap<String, String>) -> ConvertOpts {
    let num = |k: &str| query.get(k).and_then(|v| v.parse::<f64>().ok());
    ConvertOpts {
        start: num("start")
            .filter(|v| v.is_finite())
            .map_or(0.0, |v| v.clamp(0.0, 259_200.0)),
        video_copy: query.get("v").is_some_and(|v| v == "copy"),
        audio_copy: query.get("a").is_some_and(|v| v == "copy"),
        height: num("h")
            .map(|h| h as u32)
            .filter(|h| matches!(h, 0 | 360 | 480 | 720 | 1080))
            .unwrap_or(720),
        audio_index: num("ai")
            .map(|i| i as usize)
            .filter(|i| *i < 32)
            .unwrap_or(0),
        hvc1: query.get("tag").is_some_and(|v| v == "hvc1"),
    }
}

/// ffmpeg arguments: read `input`, write a fragmented MP4 (playable while it is still being
/// made) to stdout. Video is copied when the browser can already decode it, audio is
/// converted to stereo AAC unless the browser can already decode it.
fn ffmpeg_args(input: &str, o: &ConvertOpts) -> Vec<String> {
    let mut a: Vec<String> = [
        "-hide_banner",
        "-loglevel",
        "error",
        "-nostdin",
        "-fflags",
        "+genpts",
    ]
    .iter()
    .map(|s| s.to_string())
    .collect();
    let mut push = |items: &[&str]| a.extend(items.iter().map(|s| s.to_string()));
    if o.start > 0.0 {
        // When copying video ffmpeg lands one key frame early if the time is exactly on one,
        // so aim a hair past it: the picture then starts exactly at the key frame we asked for.
        let seek = if o.video_copy {
            o.start + 0.02
        } else {
            o.start
        };
        let start = format!("{seek:.3}");
        push(&["-ss", &start]);
    }
    let audio_map = format!("0:a:{}?", o.audio_index);
    push(&[
        "-i", input, "-map", "0:v:0", "-map", &audio_map, "-sn", "-dn",
    ]);
    if o.video_copy {
        push(&["-c:v", "copy", "-avoid_negative_ts", "make_zero"]);
        if o.hvc1 {
            push(&["-tag:v", "hvc1"]);
        }
    } else {
        push(&[
            "-c:v",
            "libx264",
            "-threads",
            "0",
            "-preset",
            "ultrafast",
            "-tune",
            "zerolatency",
            "-crf",
            "26",
            "-profile:v",
            "main",
            "-pix_fmt",
            "yuv420p",
            "-force_key_frames",
            "expr:gte(t,n_forced*2)",
        ]);
        if o.height > 0 {
            let vf = format!("scale=w=-2:h='min({},ih)':flags=fast_bilinear", o.height);
            push(&["-vf", &vf]);
        }
    }
    if o.audio_copy {
        push(&["-c:a", "copy"]);
    } else {
        push(&["-c:a", "aac", "-b:a", "160k", "-ac", "2"]);
    }
    push(&[
        "-max_muxing_queue_size",
        "2048",
        "-movflags",
        "frag_keyframe+empty_moov+default_base_moof",
        "-f",
        "mp4",
        "pipe:1",
    ]);
    a
}

/// Our own stream link on this phone: it already adds the headers the file server needs,
/// so ffmpeg and ffprobe can read it like any plain file.
fn local_stream_url(state: &ApiState, token: &str, link: &Link) -> String {
    format!(
        "http://127.0.0.1:{}/s/{}/{}",
        state.port,
        token,
        encode_path_segment(&link.filename)
    )
}

/// Picks what the browser needs to know out of `ffprobe -print_format json` output.
fn parse_probe(v: &Value) -> Value {
    let streams = v["streams"].as_array().cloned().unwrap_or_default();
    let video = streams.iter().find(|s| {
        s["codec_type"] == "video" && s["disposition"]["attached_pic"].as_i64() != Some(1)
    });
    let audio: Vec<Value> = streams
        .iter()
        .filter(|s| s["codec_type"] == "audio")
        .enumerate()
        .map(|(i, s)| {
            json!({
                "index": i,
                "codec": s["codec_name"],
                "channels": s["channels"],
                "lang": s["tags"]["language"],
                "title": s["tags"]["title"],
            })
        })
        .collect();
    let seconds = |x: &Value| x.as_str().and_then(|d| d.parse::<f64>().ok());
    let duration = seconds(&v["format"]["duration"])
        .or_else(|| video.and_then(|s| seconds(&s["duration"])))
        .filter(|d| d.is_finite() && *d > 0.0);
    json!({
        "duration": duration,
        "container": v["format"]["format_name"],
        "video": video.map(|s| json!({
            "codec": s["codec_name"],
            "profile": s["profile"],
            "pix_fmt": s["pix_fmt"],
            "width": s["width"],
            "height": s["height"],
        })),
        "audio": audio,
    })
}

async fn probe_link(state: &Arc<ApiState>, req: &Request) -> Reply {
    let Some(token) = req.query.get("token") else {
        return json_err(400, "Missing link");
    };
    let Some(link) = find_link(state, token) else {
        return json_err(404, "This link has expired. Start it again.");
    };
    let url = local_stream_url(state, token, &link);
    let child = tokio::process::Command::new("ffprobe")
        .args([
            "-v",
            "error",
            "-print_format",
            "json",
            "-show_format",
            "-show_streams",
            "-probesize",
            "10000000",
            "-analyzeduration",
            "10000000",
            "-i",
            &url,
        ])
        .stdin(std::process::Stdio::null())
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::piped())
        .kill_on_drop(true)
        .spawn();
    let child = match child {
        Ok(c) => c,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return json_err(501, NO_FFMPEG),
        Err(e) => return json_err(500, format!("Could not start ffprobe: {e}")),
    };
    let out =
        match tokio::time::timeout(std::time::Duration::from_secs(40), child.wait_with_output())
            .await
        {
            Ok(Ok(o)) => o,
            Ok(Err(e)) => return json_err(500, format!("ffprobe failed: {e}")),
            Err(_) => {
                return json_err(
                    502,
                    "Reading this file took too long. Try another server for this quality.",
                );
            }
        };
    if !out.status.success() {
        let text = String::from_utf8_lossy(&out.stderr);
        let tail = text.trim().lines().last().unwrap_or("no details");
        return json_err(
            502,
            format!("The converter could not read this file: {tail}"),
        );
    }
    match serde_json::from_slice::<Value>(&out.stdout) {
        Ok(v) => json_ok(parse_probe(&v)),
        Err(_) => json_err(502, "The converter returned something unreadable."),
    }
}

/// From `ffprobe -show_entries packet=pts_time,flags -of csv=p=0` lines like `12.345000,K__`:
/// the time of the last key frame at or before `at` (copying video can only start on one).
fn parse_keyframe(text: &str, at: f64) -> f64 {
    let keys: Vec<f64> = text
        .lines()
        .filter_map(|l| {
            let (t, flags) = l.trim().split_once(',')?;
            flags.contains('K').then(|| t.parse::<f64>().ok()).flatten()
        })
        .filter(|t| t.is_finite() && *t >= 0.0)
        .collect();
    keys.iter()
        .copied()
        .filter(|t| *t <= at + 0.05)
        .fold(None, |best: Option<f64>, t| {
            Some(best.map_or(t, |b| b.max(t)))
        })
        .or_else(|| keys.first().copied())
        .unwrap_or(at)
}

async fn keyframe_link(state: &Arc<ApiState>, req: &Request) -> Reply {
    let Some(token) = req.query.get("token") else {
        return json_err(400, "Missing link");
    };
    let Some(link) = find_link(state, token) else {
        return json_err(404, "This link has expired. Start it again.");
    };
    let at = req
        .query
        .get("at")
        .and_then(|v| v.parse::<f64>().ok())
        .filter(|v| v.is_finite())
        .map_or(0.0, |v| v.clamp(0.0, 259_200.0));
    if at < 0.5 {
        return json_ok(json!({ "start": 0.0 }));
    }
    let url = local_stream_url(state, token, &link);
    let window = format!("{at:.3}%+12");
    let child = tokio::process::Command::new("ffprobe")
        .args([
            "-v",
            "error",
            "-select_streams",
            "v:0",
            "-read_intervals",
            &window,
            "-show_entries",
            "packet=pts_time,flags",
            "-of",
            "csv=p=0",
            "-i",
            &url,
        ])
        .stdin(std::process::Stdio::null())
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::null())
        .kill_on_drop(true)
        .spawn();
    let child = match child {
        Ok(c) => c,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return json_err(501, NO_FFMPEG),
        Err(e) => return json_err(500, format!("Could not start ffprobe: {e}")),
    };
    let out = tokio::time::timeout(std::time::Duration::from_secs(25), child.wait_with_output())
        .await
        .ok()
        .and_then(Result::ok);
    // If it cannot be worked out, start at the requested time: the picture may begin a little
    // earlier than the slider says, which is better than failing.
    let start = out
        .map(|o| parse_keyframe(&String::from_utf8_lossy(&o.stdout), at))
        .unwrap_or(at);
    json_ok(json!({ "start": start }))
}

async fn serve_convert(
    stream: &mut TcpStream,
    state: &Arc<ApiState>,
    req: &Request,
) -> std::io::Result<()> {
    use tokio::io::AsyncReadExt;
    if req.method != "GET" {
        return write_reply(stream, json_err(405, "Method not allowed")).await;
    }
    let rest = req.path.strip_prefix("/t/").unwrap_or("");
    let (token, name) = rest.split_once('/').unwrap_or((rest, ""));
    if name != "stream.mp4" {
        return write_reply(stream, json_err(404, "Not found")).await;
    }
    let Some(link) = find_link(state, token) else {
        return write_reply(
            stream,
            json_err(404, "This link has expired. Start it again."),
        )
        .await;
    };
    let Some(_slot) = ConversionSlot::take() else {
        return write_reply(
            stream,
            json_err(
                429,
                "The phone is already converting other videos. Close one and try again.",
            ),
        )
        .await;
    };
    let opts = convert_opts(&req.query);
    let url = local_stream_url(state, token, &link);
    let spawned = tokio::process::Command::new("ffmpeg")
        .args(ffmpeg_args(&url, &opts))
        .stdin(std::process::Stdio::null())
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::piped())
        .kill_on_drop(true)
        .spawn();
    let mut child = match spawned {
        Ok(c) => c,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
            return write_reply(stream, json_err(501, NO_FFMPEG)).await;
        }
        Err(e) => {
            return write_reply(
                stream,
                json_err(500, format!("Could not start ffmpeg: {e}")),
            )
            .await;
        }
    };
    let (Some(mut out), Some(err)) = (child.stdout.take(), child.stderr.take()) else {
        return write_reply(stream, json_err(500, "Could not read from ffmpeg")).await;
    };
    let mut buf = vec![0u8; 64 * 1024];
    let first = tokio::time::timeout(std::time::Duration::from_secs(90), out.read(&mut buf)).await;
    let n = match first {
        Ok(Ok(n)) if n > 0 => n,
        other => {
            let mut text = String::new();
            let _ = tokio::time::timeout(
                std::time::Duration::from_secs(2),
                err.take(4096).read_to_string(&mut text),
            )
            .await;
            let _ = child.start_kill();
            let tail = match (text.trim().lines().last(), other.is_err()) {
                (Some(t), _) => t.to_string(),
                (None, true) => "it took too long to start".to_string(),
                (None, false) => "no details".to_string(),
            };
            return write_reply(
                stream,
                json_err(
                    502,
                    format!("Could not convert this file for the browser: {tail}"),
                ),
            )
            .await;
        }
    };
    let head = "HTTP/1.1 200 OK\r\nContent-Type: video/mp4\r\nAccept-Ranges: none\r\nCache-Control: no-store\r\nX-Content-Type-Options: nosniff\r\nConnection: close\r\n\r\n";
    stream.write_all(head.as_bytes()).await?;
    // Stop as soon as the browser goes away (it does when you seek or close the player).
    let (mut rd, mut wr) = stream.split();
    let mut one = [0u8; 1];
    let mut len = n;
    loop {
        let wrote = tokio::select! {
            r = wr.write_all(&buf[..len]) => r.is_ok(),
            _ = rd.read(&mut one) => false,
        };
        if !wrote {
            break;
        }
        len = tokio::select! {
            r = out.read(&mut buf) => match r { Ok(n) if n > 0 => n, _ => break },
            _ = rd.read(&mut one) => break,
        };
    }
    let _ = child.start_kill();
    let _ = wr.shutdown().await;
    Ok(())
}

fn find_link(state: &ApiState, token: &str) -> Option<Link> {
    state.links.lock().ok().and_then(|links| {
        links
            .iter()
            .find(|(t, _)| t == token)
            .map(|(_, l)| l.clone())
    })
}

fn video_type(link: &Link, upstream: Option<&str>) -> &'static str {
    if let Some(ct) = upstream {
        if ct.starts_with("video/mp4") {
            return "video/mp4";
        }
        if ct.starts_with("video/webm") {
            return "video/webm";
        }
        if ct.starts_with("video/x-matroska") {
            return "video/x-matroska";
        }
    }
    match link.filename.rsplit('.').next() {
        Some("mkv") => "video/x-matroska",
        Some("webm") => "video/webm",
        Some("ts") => "video/mp2t",
        _ => "video/mp4",
    }
}

async fn serve_link(
    stream: &mut TcpStream,
    state: &Arc<ApiState>,
    req: &Request,
) -> std::io::Result<()> {
    // HEAD is only meaningful for the video itself: some browser players (movi-player) ask for the
    // file size this way before they start, and give up when they are refused.
    let is_head =
        req.method == "HEAD" && req.path.starts_with("/s/") && !req.path.ends_with("/play.m3u");
    if req.method != "GET" && !is_head {
        return write_reply(stream, json_err(405, "Method not allowed")).await;
    }
    // Subtitles for the browser player (converted to WebVTT).
    if let Some(token) = req
        .path
        .strip_prefix("/sub/")
        .and_then(|t| t.strip_suffix(".vtt"))
    {
        let Some(sub_url) = find_link(state, token).and_then(|l| l.subtitle) else {
            return write_reply(stream, json_err(404, "Not found")).await;
        };
        let fetched = tokio::time::timeout(std::time::Duration::from_secs(15), async {
            let resp = stream_client().get(&sub_url).send().await.ok()?;
            let bytes = resp.bytes().await.ok()?;
            (bytes.len() <= 2 * 1024 * 1024).then(|| String::from_utf8_lossy(&bytes).to_string())
        })
        .await
        .ok()
        .flatten();
        return match fetched {
            Some(text) => {
                write_reply(
                    stream,
                    (
                        200,
                        "text/vtt; charset=utf-8",
                        srt_to_vtt(&text).into_bytes(),
                    ),
                )
                .await
            }
            None => write_reply(stream, json_err(502, "Subtitle could not be loaded")).await,
        };
    }
    let rest = req.path.strip_prefix("/s/").unwrap_or("");
    let (token, name) = rest.split_once('/').unwrap_or((rest, ""));
    let Some(link) = find_link(state, token) else {
        return write_reply(
            stream,
            json_err(404, "This link has expired. Start it again."),
        )
        .await;
    };
    if name == "play.m3u" {
        let body = format!(
            "#EXTM3U\n#EXTINF:-1,{}\nhttp://{}/s/{}/{}\n",
            link.filename,
            req.host,
            token,
            encode_path_segment(&link.filename)
        );
        let head = format!(
            "HTTP/1.1 200 OK\r\nContent-Type: audio/x-mpegurl\r\nContent-Disposition: attachment; filename=\"play.m3u\"\r\nContent-Length: {}\r\nCache-Control: no-store\r\nConnection: close\r\n\r\n",
            body.len()
        );
        stream.write_all(head.as_bytes()).await?;
        stream.write_all(body.as_bytes()).await?;
        return stream.shutdown().await;
    }

    let mut request = stream_client().get(&link.url);
    let mut has_ua = false;
    for (k, v) in &link.headers {
        if k.eq_ignore_ascii_case("user-agent") {
            has_ua = true;
        }
        request = request.header(k.as_str(), v.as_str());
    }
    if !has_ua {
        request = request.header("User-Agent", state.service.user_agent());
    }
    if let Some(range) = &req.range {
        request = request.header("Range", range.as_str());
    } else if is_head {
        // Ask for one byte: the answer carries the full size and works on servers that refuse HEAD.
        request = request.header("Range", "bytes=0-0");
    }
    let upstream = match request.send().await {
        Ok(r) => r,
        Err(err) => {
            return write_reply(
                stream,
                json_err(502, format!("Could not reach the server: {err}")),
            )
            .await;
        }
    };
    let status = upstream.status().as_u16();
    if !matches!(status, 200 | 206 | 416) {
        return write_reply(
            stream,
            json_err(
                502,
                format!(
                    "The file server answered HTTP {status}. Try another server for this quality."
                ),
            ),
        )
        .await;
    }
    let header = |name: &str| {
        upstream
            .headers()
            .get(name)
            .and_then(|v| v.to_str().ok())
            .map(str::to_string)
    };
    let content_type = video_type(&link, header("content-type").as_deref());
    let (status, head_len) = if is_head && req.range.is_none() {
        // Report the whole file (status 200, full length), as a real HEAD would.
        let total = header("content-range")
            .and_then(|r| {
                r.rsplit('/')
                    .next()
                    .and_then(|t| t.trim().parse::<u64>().ok())
            })
            .or_else(|| {
                (status == 200)
                    .then(|| header("content-length").and_then(|l| l.parse::<u64>().ok()))
                    .flatten()
            });
        (200, total)
    } else {
        (status, None)
    };
    let mut head = format!(
        "HTTP/1.1 {status} {}\r\nContent-Type: {content_type}\r\nAccept-Ranges: bytes\r\nCache-Control: no-store\r\nX-Content-Type-Options: nosniff\r\nConnection: close\r\n",
        reason_for(status)
    );
    if is_head && req.range.is_none() {
        if let Some(len) = head_len {
            head.push_str(&format!("Content-Length: {len}\r\n"));
        }
    } else {
        if let Some(len) = header("content-length") {
            head.push_str(&format!("Content-Length: {len}\r\n"));
        }
        if let Some(range) = header("content-range") {
            head.push_str(&format!("Content-Range: {range}\r\n"));
        }
    }
    if req.query.get("dl").is_some_and(|v| v == "1") {
        let ascii: String = link
            .filename
            .chars()
            .map(|c| {
                if c.is_ascii() && c != '"' && c != '\\' {
                    c
                } else {
                    '_'
                }
            })
            .collect();
        head.push_str(&format!(
            "Content-Disposition: attachment; filename=\"{ascii}\"; filename*=UTF-8''{}\r\n",
            encode_path_segment(&link.filename)
        ));
    }
    head.push_str("\r\n");
    stream.write_all(head.as_bytes()).await?;
    if is_head {
        return stream.shutdown().await;
    }
    use futures::StreamExt;
    // Read ahead: a separate task keeps pulling from the video host into a buffer (up to about
    // 8 MB) while this one feeds the player, so a short stall on either side does not interrupt
    // playback. When the player goes away the channel closes and the download stops.
    let (tx, mut rx) = tokio::sync::mpsc::channel(READ_AHEAD_CHUNKS);
    let pump = tokio::spawn(async move {
        let mut body = upstream.bytes_stream();
        while let Some(Ok(chunk)) = body.next().await {
            if tx.send(chunk).await.is_err() {
                break;
            }
        }
    });
    while let Some(bytes) = rx.recv().await {
        if stream.write_all(&bytes).await.is_err() {
            pump.abort();
            return Ok(());
        }
    }
    stream.shutdown().await
}

/// How many network chunks (usually 16 to 64 KB each) may wait in the read-ahead buffer.
const READ_AHEAD_CHUNKS: usize = 256;

fn proxy_sub_url(local_url: &str, remote_sub: &str) -> Option<String> {
    let rest = local_url.strip_prefix("http://")?;
    let mut parts = rest.split('/');
    let (authority, token) = (parts.next()?, parts.next()?);
    if authority.is_empty() || token.is_empty() {
        return None;
    }
    let encoded =
        percent_encoding::utf8_percent_encode(remote_sub, percent_encoding::NON_ALPHANUMERIC);
    Some(format!("http://{authority}/{token}/sub/{encoded}"))
}

async fn launch(
    kind: crate::player::PlayerKind,
    url: &str,
    subtitle: Option<&str>,
    headers: &[(String, String)],
    max_height: Option<u64>,
) -> Result<(), String> {
    if kind != crate::player::PlayerKind::AndroidIntent {
        let mut cmd =
            crate::player::command(kind, url, subtitle, headers, None, None, None, max_height);
        cmd.stdin(std::process::Stdio::null())
            .stdout(std::process::Stdio::null())
            .stderr(std::process::Stdio::null());
        crate::player::configure_detached_process(&mut cmd);
        let mut child = cmd.spawn().map_err(|e| e.to_string())?;
        std::thread::spawn(move || {
            let _ = child.wait();
        });
        return Ok(());
    }

    // Android: try each opener in turn and look at what it says, because a failed
    // launch (for example "Could not connect to socket") still starts the process.
    let mut last = String::from("no launcher available");
    for (opener, mut cmd) in crate::player::android_intent_commands(url, subtitle, headers) {
        let outcome = tokio::task::spawn_blocking(move || run_opener(&mut cmd))
            .await
            .unwrap_or_else(|e| Err(e.to_string()));
        match outcome {
            Ok(()) => return Ok(()),
            Err(msg) => {
                log::warn!("android opener {opener:?} failed: {msg}");
                last = msg;
            }
        }
    }
    Err(explain_launch_error(&last))
}

fn run_opener(cmd: &mut std::process::Command) -> Result<(), String> {
    use std::process::Stdio;
    cmd.stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    crate::player::configure_detached_process(cmd);
    let child = cmd.spawn().map_err(|e| e.to_string())?;
    let (tx, rx) = std::sync::mpsc::channel();
    std::thread::spawn(move || {
        let _ = tx.send(child.wait_with_output());
    });
    match rx.recv_timeout(std::time::Duration::from_secs(10)) {
        Ok(Ok(out)) => {
            let text = format!(
                "{}{}",
                String::from_utf8_lossy(&out.stdout),
                String::from_utf8_lossy(&out.stderr)
            );
            let lower = text.to_ascii_lowercase();
            let bad_output = lower.contains("could not connect to socket")
                || lower.contains("error:")
                || lower.contains("exception");
            if out.status.success() && !bad_output {
                Ok(())
            } else if text.trim().is_empty() {
                Err(format!("exit status {}", out.status))
            } else {
                Err(text.trim().to_string())
            }
        }
        Ok(Err(e)) => Err(e.to_string()),
        // Still running after 10 seconds: the opener has handed off to the player.
        Err(_) => Ok(()),
    }
}

fn explain_launch_error(raw: &str) -> String {
    let lower = raw.to_ascii_lowercase();
    if lower.contains("socket") || lower.contains("am.sock") {
        "Termux's app-launch helper is not running. Fully close and reopen Termux (or update the Termux app), then try again.".to_string()
    } else if lower.contains("unable to resolve intent") || lower.contains("no activity found") {
        "No video player app can open this. Install MX Player or VLC and open it once, then try again.".to_string()
    } else {
        let short: String = raw.chars().take(200).collect();
        format!("Android could not open the player: {short}")
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn sh(script: &str) -> std::process::Command {
        let mut cmd = std::process::Command::new("sh");
        cmd.arg("-c").arg(script);
        cmd
    }

    #[test]
    fn proxy_sub_url_uses_the_proxy_authority_and_token() {
        let url = proxy_sub_url(
            "http://127.0.0.1:5555/abc123/https/cdn.example/v.mp4",
            "https://s.example/en.srt?x=1",
        )
        .unwrap();
        assert_eq!(
            url,
            "http://127.0.0.1:5555/abc123/sub/https%3A%2F%2Fs%2Eexample%2Fen%2Esrt%3Fx%3D1"
        );
        assert!(proxy_sub_url("not-a-url", "x").is_none());
    }

    #[test]
    fn opener_success_when_output_is_clean() {
        assert!(run_opener(&mut sh("echo 'Starting: Intent { act=VIEW }'")).is_ok());
    }

    #[test]
    fn opener_fails_on_socket_error_even_with_exit_zero() {
        let err = run_opener(&mut sh("echo 'Could not connect to socket' >&2")).unwrap_err();
        assert!(err.contains("socket"));
    }

    #[test]
    fn opener_fails_on_nonzero_exit() {
        assert!(run_opener(&mut sh("exit 3")).is_err());
    }

    #[test]
    fn opener_fails_on_unresolved_intent() {
        let err = run_opener(&mut sh(
            "echo 'Error: Activity not started, unable to resolve Intent' ; exit 0",
        ))
        .unwrap_err();
        assert!(explain_launch_error(&err).contains("No video player"));
    }

    fn test_state(pin: Option<&str>) -> Arc<ApiState> {
        Arc::new(ApiState {
            service: Arc::new(MovieBoxService::new()),
            inited: AtomicBool::new(true),
            details: Mutex::new(HashMap::new()),
            releases: Mutex::new(HashMap::new()),
            subtitles: Mutex::new(HashMap::new()),
            jobs: Mutex::new(HashMap::new()),
            next_job: AtomicU64::new(1),
            pin: pin.map(str::to_string),
            sessions: Mutex::new(HashSet::new()),
            login_guard: Mutex::new(LoginGuard::default()),
            public_hosts: Mutex::new(Vec::new()),
            strict: false,
            links: Mutex::new(Vec::new()),
            port: 0,
            resolved: Mutex::new(HashMap::new()),
        })
    }

    async fn raw_get(port: u16, request: &str) -> Vec<u8> {
        use tokio::io::{AsyncReadExt, AsyncWriteExt};
        let mut sock = tokio::net::TcpStream::connect(("127.0.0.1", port))
            .await
            .unwrap();
        sock.write_all(request.as_bytes()).await.unwrap();
        let mut out = Vec::new();
        sock.read_to_end(&mut out).await.unwrap();
        out
    }

    #[tokio::test]
    async fn stream_link_proxies_range_requests_with_headers() {
        use tokio::io::{AsyncReadExt, AsyncWriteExt};
        // Upstream file server: needs a Referer header, supports "bytes=A-B".
        let upstream = tokio::net::TcpListener::bind("127.0.0.1:0").await.unwrap();
        let up_port = upstream.local_addr().unwrap().port();
        let data: Vec<u8> = (0..100_000u32).map(|i| (i % 251) as u8).collect();
        let served = data.clone();
        tokio::spawn(async move {
            loop {
                let Ok((mut sock, _)) = upstream.accept().await else {
                    return;
                };
                let served = served.clone();
                tokio::spawn(async move {
                    let mut buf = vec![0u8; 8192];
                    let n = sock.read(&mut buf).await.unwrap_or(0);
                    let req = String::from_utf8_lossy(&buf[..n]).to_lowercase();
                    if !req.contains("referer: https://hoster.example") {
                        let _ = sock
                            .write_all(b"HTTP/1.1 403 Forbidden\r\nContent-Length: 0\r\n\r\n")
                            .await;
                        return;
                    }
                    let (status, body, extra) =
                        match req.lines().find_map(|l| l.strip_prefix("range: bytes=")) {
                            Some(r) => {
                                let (a, b) = r.split_once('-').unwrap();
                                let a: usize = a.parse().unwrap();
                                let b: usize = b.trim().parse().unwrap_or(served.len() - 1);
                                (
                                    "206 Partial Content",
                                    served[a..=b].to_vec(),
                                    format!("Content-Range: bytes {a}-{b}/{}\r\n", served.len()),
                                )
                            }
                            None => ("200 OK", served.clone(), String::new()),
                        };
                    let head = format!(
                        "HTTP/1.1 {status}\r\nContent-Length: {}\r\nContent-Type: application/octet-stream\r\n{extra}\r\n",
                        body.len()
                    );
                    let _ = sock.write_all(head.as_bytes()).await;
                    let _ = sock.write_all(&body).await;
                });
            }
        });

        let state = test_state(None);
        state.links.lock().unwrap().push((
            "tok123".into(),
            Link {
                url: format!("http://127.0.0.1:{up_port}/video.mkv"),
                headers: vec![("Referer".into(), "https://hoster.example/".into())],
                filename: "My Film.mkv".into(),
                subtitle: None,
            },
        ));
        let listener = tokio::net::TcpListener::bind("127.0.0.1:0").await.unwrap();
        let port = listener.local_addr().unwrap().port();
        let st = state.clone();
        tokio::spawn(async move {
            loop {
                let Ok((stream, peer)) = listener.accept().await else {
                    return;
                };
                let st = st.clone();
                tokio::spawn(async move {
                    let _ = handle(stream, peer, st, port).await;
                });
            }
        });

        let host = format!("127.0.0.1:{port}");
        // Ranged request -> 206 with the right slice and Content-Range.
        let out = raw_get(
            port,
            &format!(
                "GET /s/tok123/My%20Film.mkv HTTP/1.1\r\nHost: {host}\r\nRange: bytes=10-19\r\n\r\n"
            ),
        )
        .await;
        let split = out.windows(4).position(|w| w == b"\r\n\r\n").unwrap();
        let head = String::from_utf8_lossy(&out[..split]).to_string();
        assert!(head.starts_with("HTTP/1.1 206"), "{head}");
        assert!(head.contains("Content-Range: bytes 10-19/100000"), "{head}");
        assert!(head.contains("Content-Type: video/x-matroska"), "{head}");
        assert_eq!(&out[split + 4..], &data[10..=19]);

        // Full download with attachment name.
        let out = raw_get(
            port,
            &format!("GET /s/tok123/My%20Film.mkv?dl=1 HTTP/1.1\r\nHost: {host}\r\n\r\n"),
        )
        .await;
        let split = out.windows(4).position(|w| w == b"\r\n\r\n").unwrap();
        let head = String::from_utf8_lossy(&out[..split]).to_string();
        assert!(head.starts_with("HTTP/1.1 200"), "{head}");
        assert!(
            head.contains("Content-Disposition: attachment; filename=\"My Film.mkv\""),
            "{head}"
        );
        assert_eq!(out.len() - split - 4, data.len());

        // m3u for VLC points back at this server.
        let out = raw_get(
            port,
            &format!("GET /s/tok123/play.m3u HTTP/1.1\r\nHost: {host}\r\n\r\n"),
        )
        .await;
        let text = String::from_utf8_lossy(&out).to_string();
        assert!(
            text.contains(&format!("http://{host}/s/tok123/My%20Film%2Emkv")),
            "{text}"
        );

        // HEAD (browser players ask for the size first): 200, the full length, no body.
        let out = raw_get(
            port,
            &format!("HEAD /s/tok123/My%20Film.mkv HTTP/1.1\r\nHost: {host}\r\n\r\n"),
        )
        .await;
        let split = out.windows(4).position(|w| w == b"\r\n\r\n").unwrap();
        let head = String::from_utf8_lossy(&out[..split]).to_string();
        assert!(head.starts_with("HTTP/1.1 200"), "{head}");
        assert!(head.contains("Content-Length: 100000"), "{head}");
        assert!(head.contains("Accept-Ranges: bytes"), "{head}");
        assert_eq!(out.len(), split + 4, "HEAD must not send a body");
        // HEAD is not offered for the playlist file.
        let out = raw_get(
            port,
            &format!("HEAD /s/tok123/play.m3u HTTP/1.1\r\nHost: {host}\r\n\r\n"),
        )
        .await;
        assert!(String::from_utf8_lossy(&out).starts_with("HTTP/1.1 405"));

        // Unknown token -> 404.
        let out = raw_get(
            port,
            &format!("GET /s/nope/x.mkv HTTP/1.1\r\nHost: {host}\r\n\r\n"),
        )
        .await;
        assert!(String::from_utf8_lossy(&out).starts_with("HTTP/1.1 404"));
    }

    #[test]
    fn wrong_pin_is_rejected_and_five_misses_lock_out() {
        let state = test_state(Some("123456"));
        let mk = |pin: &str| Request {
            method: "POST".into(),
            path: "/api/login".into(),
            query: HashMap::new(),
            host: String::new(),
            has_ui_header: true,
            range: None,
            cookie: String::new(),
            trusted: false,
            remote: true,
            proxied: false,
            https: false,
            client: "203.0.113.9".into(),
            body: serde_json::to_vec(&json!({ "pin": pin })).unwrap(),
        };
        for _ in 0..5 {
            assert_eq!(login(&state, &mk("000000")).0.0, 401);
        }
        // Locked out now, even for the right PIN.
        assert_eq!(login(&state, &mk("123456")).0.0, 429);
        *state.login_guard.lock().unwrap() = LoginGuard::default();
        let (reply, cookie) = login(&state, &mk("123456"));
        assert_eq!(reply.0, 200);
        let cookie = cookie.expect("session cookie");
        assert!(cookie.contains("HttpOnly") && cookie.contains("SameSite=Strict"));
        let value = cookie.split(';').next().unwrap().to_string();
        assert!(session_ok(&state, &value));
        assert!(!session_ok(&state, "mb_session=forged"));
    }

    #[test]
    fn host_rules_block_names_for_remote_devices() {
        let none: Vec<String> = Vec::new();
        assert!(host_allowed("127.0.0.1:8787", 8787, false, &none));
        assert!(host_allowed("localhost:8787", 8787, true, &none));
        assert!(host_allowed("192.168.1.20:8787", 8787, true, &none));
        assert!(!host_allowed("192.168.1.20:8787", 8787, false, &none));
        assert!(!host_allowed("evil.example.com:8787", 8787, true, &none));
        assert!(!host_allowed("192.168.1.20:9999", 8787, true, &none));
        assert!(!host_allowed("192.168.1.20", 8787, true, &none));
        // Only the allowed public name works, and only for remote requests.
        let public = vec!["abc-def.trycloudflare.com".to_string()];
        assert!(host_allowed(
            "abc-def.trycloudflare.com",
            8787,
            true,
            &public
        ));
        assert!(host_allowed(
            "ABC-DEF.trycloudflare.com:443",
            8787,
            true,
            &public
        ));
        assert!(!host_allowed(
            "abc-def.trycloudflare.com",
            8787,
            false,
            &public
        ));
        assert!(!host_allowed("evil.trycloudflare.com", 8787, true, &public));
    }

    #[test]
    fn tunnel_url_is_found_in_cloudflared_output() {
        let line = "2026-12-23T09:00:00Z INF |  https://quiet-river-1234.trycloudflare.com                |";
        assert_eq!(
            extract_tunnel_url(line).as_deref(),
            Some("quiet-river-1234.trycloudflare.com")
        );
        assert_eq!(
            extract_tunnel_url("Requesting new quick Tunnel on trycloudflare.com..."),
            None
        );
        assert_eq!(
            extract_tunnel_url("see https://api.trycloudflare.com for help"),
            None
        );
        assert_eq!(
            extract_tunnel_url("https://evil.com/x.trycloudflare.com"),
            None
        );
    }

    #[test]
    fn public_host_names_are_cleaned_up() {
        assert_eq!(
            normalize_host("https://My.Phone.example.com:443/x").as_deref(),
            Some("my.phone.example.com")
        );
        assert_eq!(
            normalize_host("phone.ts.net").as_deref(),
            Some("phone.ts.net")
        );
        assert_eq!(normalize_host("nodots"), None);
        assert_eq!(normalize_host("bad host.com"), None);
        assert_eq!(normalize_host(""), None);
    }

    #[test]
    fn tunnel_requests_on_loopback_are_still_remote() {
        // The tunnel program connects from 127.0.0.1 but adds forwarding headers.
        let raw = b"GET /api/home HTTP/1.1\r\nHost: x.trycloudflare.com\r\nCF-Connecting-IP: 198.51.100.7\r\nX-Forwarded-Proto: https\r\n\r\n";
        let rt = tokio::runtime::Builder::new_current_thread()
            .enable_all()
            .build()
            .unwrap();
        rt.block_on(async {
            let l = tokio::net::TcpListener::bind("127.0.0.1:0").await.unwrap();
            let port = l.local_addr().unwrap().port();
            let client = tokio::spawn(async move {
                use tokio::io::AsyncWriteExt;
                let mut c = tokio::net::TcpStream::connect(("127.0.0.1", port))
                    .await
                    .unwrap();
                c.write_all(raw).await.unwrap();
                tokio::time::sleep(std::time::Duration::from_millis(100)).await;
            });
            let (mut s, _) = l.accept().await.unwrap();
            let req = read_request(&mut s).await.unwrap();
            assert!(req.proxied && req.https);
            assert_eq!(req.client, "198.51.100.7");
            client.await.unwrap();
        });
    }

    #[test]
    fn srt_is_converted_to_webvtt() {
        let out = srt_to_vtt("1\r\n00:00:01,500 --> 00:00:03,000\r\nHello\r\n");
        assert!(out.starts_with("WEBVTT\n\n"));
        assert!(out.contains("00:00:01.500 --> 00:00:03.000"));
        assert_eq!(srt_to_vtt("WEBVTT\n\nx"), "WEBVTT\n\nx");
    }

    #[test]
    fn extension_prefers_url_then_filename() {
        assert_eq!(pick_extension("https://a/b/c.mkv?x=1", "f.mp4"), "mkv");
        assert_eq!(pick_extension("https://a/b/stream", "f.webm"), "webm");
        assert_eq!(pick_extension("https://a/b/stream", "noext"), "mp4");
    }

    #[test]
    fn cookie_parsing_finds_the_session() {
        assert_eq!(
            cookie_value("a=1; mb_session=abc; b=2", "mb_session").as_deref(),
            Some("abc")
        );
        assert_eq!(cookie_value("a=1", "mb_session"), None);
    }

    #[test]
    fn convert_options_are_clamped_and_defaulted() {
        let q = |pairs: &[(&str, &str)]| -> HashMap<String, String> {
            pairs
                .iter()
                .map(|(k, v)| (k.to_string(), v.to_string()))
                .collect()
        };
        let d = convert_opts(&q(&[]));
        assert_eq!(
            d,
            ConvertOpts {
                start: 0.0,
                video_copy: false,
                audio_copy: false,
                height: 720,
                audio_index: 0,
                hvc1: false
            }
        );
        let o = convert_opts(&q(&[
            ("start", "-50"),
            ("v", "copy"),
            ("a", "copy"),
            ("h", "999"),
            ("ai", "99"),
            ("tag", "hvc1"),
        ]));
        assert_eq!(o.start, 0.0);
        assert!(o.video_copy && o.audio_copy && o.hvc1);
        assert_eq!(o.height, 720);
        assert_eq!(o.audio_index, 0);
        assert_eq!(convert_opts(&q(&[("start", "inf")])).start, 0.0);
        assert_eq!(convert_opts(&q(&[("start", "1e12")])).start, 259_200.0);
        assert_eq!(convert_opts(&q(&[("h", "480")])).height, 480);
        assert_eq!(convert_opts(&q(&[("ai", "2")])).audio_index, 2);
    }

    #[test]
    fn ffmpeg_arguments_copy_or_convert() {
        let copy = ffmpeg_args(
            "http://127.0.0.1:1/s/t/a.mkv",
            &ConvertOpts {
                start: 90.5,
                video_copy: true,
                audio_copy: false,
                height: 720,
                audio_index: 1,
                hvc1: true,
            },
        );
        let joined = copy.join(" ");
        assert!(joined.contains("-ss 90.520 -i http://127.0.0.1:1/s/t/a.mkv"));
        assert!(joined.contains("-map 0:a:1?"));
        assert!(joined.contains("-c:v copy"));
        assert!(joined.contains("-tag:v hvc1"));
        assert!(joined.contains("-c:a aac -b:a 160k -ac 2"));
        assert!(!joined.contains("libx264"));
        assert!(joined.ends_with("-f mp4 pipe:1"));
        let conv = ffmpeg_args(
            "u",
            &ConvertOpts {
                start: 0.0,
                video_copy: false,
                audio_copy: true,
                height: 480,
                audio_index: 0,
                hvc1: false,
            },
        )
        .join(" ");
        assert!(!conv.contains("-ss"));
        assert!(conv.contains("libx264"));
        assert!(conv.contains("min(480,ih)"));
        assert!(conv.contains("-c:a copy"));
    }

    #[test]
    fn keyframe_is_the_last_one_before_the_wanted_time() {
        let text = "0.000000,K__\n0.041000,___\n2.000000,K__\n2.041000,___\n4.000000,K__\n";
        assert_eq!(parse_keyframe(text, 3.2), 2.0);
        assert_eq!(parse_keyframe(text, 4.0), 4.0);
        assert_eq!(parse_keyframe(text, 100.0), 4.0);
        assert_eq!(parse_keyframe("", 7.5), 7.5);
        // Nothing before the wanted time: the first key frame available.
        assert_eq!(parse_keyframe("5.000000,K__\n", 1.0), 5.0);
    }

    #[test]
    fn probe_output_is_reduced_to_what_the_browser_needs() {
        let v = json!({
            "format": { "duration": "5400.25", "format_name": "matroska,webm" },
            "streams": [
                { "codec_type": "video", "codec_name": "hevc", "profile": "Main 10", "pix_fmt": "yuv420p10le", "width": 1920, "height": 1080 },
                { "codec_type": "audio", "codec_name": "eac3", "channels": 6, "tags": { "language": "eng" } },
                { "codec_type": "audio", "codec_name": "aac", "channels": 2, "tags": { "language": "hin", "title": "Hindi" } },
                { "codec_type": "subtitle", "codec_name": "subrip" }
            ]
        });
        let p = parse_probe(&v);
        assert_eq!(p["duration"], 5400.25);
        assert_eq!(p["video"]["codec"], "hevc");
        assert_eq!(p["video"]["pix_fmt"], "yuv420p10le");
        assert_eq!(p["audio"].as_array().unwrap().len(), 2);
        assert_eq!(p["audio"][1]["index"], 1);
        assert_eq!(p["audio"][1]["lang"], "hin");
        let empty = parse_probe(&json!({}));
        assert!(empty["duration"].is_null());
        assert!(empty["video"].is_null());
    }

    #[test]
    fn provider_param_only_allows_the_two_supported_sources() {
        assert_eq!(provider_from(None), ProviderKind::MovieBox);
        assert_eq!(provider_from(Some("4khdhub")), ProviderKind::FourKHdHub);
        assert_eq!(provider_from(Some("4KHDHub")), ProviderKind::FourKHdHub);
        assert_eq!(
            provider_from(Some("bdix_circleftp")),
            ProviderKind::MovieBox
        );
        assert_eq!(provider_from(Some("")), ProviderKind::MovieBox);
    }

    #[test]
    fn socket_error_gets_a_friendly_message() {
        assert!(
            explain_launch_error("Could not connect to socket: No such file")
                .contains("reopen Termux")
        );
    }
}
