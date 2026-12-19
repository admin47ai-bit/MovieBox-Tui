//! Local JSON API plus the touch web UI used by `moviebox-tui serve`.
//!
//! Version 1 covers the MovieBox source only: home, search, details, streams,
//! subtitles, favorites, recent plays and "play on this phone".
//!
//! The server listens on 127.0.0.1 only. It refuses requests whose Host header
//! is not a loopback name (DNS rebinding) and requires a custom header on POSTs
//! (so a web page on another site cannot trigger playback).

use std::collections::HashMap;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex};

use serde_json::{Value, json};
use tokio::io::{AsyncReadExt, AsyncWriteExt};
use tokio::net::{TcpListener, TcpStream};

use crate::favorites::{FavoriteItem, FavoritesManager};
use crate::history::{HistoryManager, WatchHistoryItem};
use crate::providers::{CatalogItem, MediaDetails, MediaType, ProviderKind, Release, SubtitleOption};
use crate::service::MovieBoxService;

const INDEX_HTML: &str = include_str!("../web/index.html");
const MAX_REQUEST_BYTES: usize = 64 * 1024;
const HOME_TAB_ID: &str = "2";

type Reply = (u16, &'static str, Vec<u8>);

struct ApiState {
    service: Arc<MovieBoxService>,
    inited: AtomicBool,
    details: Mutex<HashMap<String, MediaDetails>>,
    releases: Mutex<HashMap<String, Vec<Release>>>,
    subtitles: Mutex<HashMap<String, Vec<SubtitleOption>>>,
}

struct Request {
    method: String,
    path: String,
    query: HashMap<String, String>,
    host: String,
    has_ui_header: bool,
    body: Vec<u8>,
}

pub async fn serve(port: u16) -> std::io::Result<()> {
    let listener = TcpListener::bind(("127.0.0.1", port)).await?;
    let state = Arc::new(ApiState {
        service: Arc::new(MovieBoxService::new()),
        inited: AtomicBool::new(false),
        details: Mutex::new(HashMap::new()),
        releases: Mutex::new(HashMap::new()),
        subtitles: Mutex::new(HashMap::new()),
    });
    println!("MovieBox phone app is running.");
    println!("Open http://127.0.0.1:{port} in your browser. Press Ctrl+C to stop.");
    loop {
        let (stream, _) = listener.accept().await?;
        let state = state.clone();
        tokio::spawn(async move {
            if let Err(err) = handle(stream, state, port).await {
                log::debug!("api connection error: {err}");
            }
        });
    }
}

async fn handle(mut stream: TcpStream, state: Arc<ApiState>, port: u16) -> std::io::Result<()> {
    let request = match read_request(&mut stream).await {
        Some(r) => r,
        None => {
            return write_reply(&mut stream, json_err(400, "Bad request")).await;
        }
    };
    let allowed_hosts = [format!("127.0.0.1:{port}"), format!("localhost:{port}")];
    if !allowed_hosts.iter().any(|h| h.eq_ignore_ascii_case(&request.host)) {
        return write_reply(&mut stream, json_err(403, "Forbidden host")).await;
    }
    if request.method == "POST" && !request.has_ui_header {
        return write_reply(&mut stream, json_err(403, "Missing UI header")).await;
    }
    let reply = route(&state, &request).await;
    write_reply(&mut stream, reply).await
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
    for line in lines {
        if let Some((name, value)) = line.split_once(':') {
            let name = name.trim().to_ascii_lowercase();
            let value = value.trim();
            match name.as_str() {
                "host" => host = value.to_string(),
                "content-length" => content_length = value.parse().unwrap_or(0),
                "x-moviebox-ui" => has_ui_header = value == "1",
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

async fn write_reply(stream: &mut TcpStream, reply: Reply) -> std::io::Result<()> {
    let (status, content_type, body) = reply;
    let reason = match status {
        200 => "OK",
        400 => "Bad Request",
        403 => "Forbidden",
        404 => "Not Found",
        422 => "Unprocessable Entity",
        _ => "Bad Gateway",
    };
    let head = format!(
        "HTTP/1.1 {status} {reason}\r\nContent-Type: {content_type}\r\nContent-Length: {}\r\nCache-Control: no-store\r\nReferrer-Policy: no-referrer\r\nX-Content-Type-Options: nosniff\r\nConnection: close\r\n\r\n",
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
        ("GET", "/api/health") => health(),
        ("GET", "/api/home") => home(state, req).await,
        ("GET", "/api/search") => search(state, req).await,
        ("GET", "/api/details") => details(state, req).await,
        ("GET", "/api/streams") => streams(state, req).await,
        ("GET", "/api/subtitles") => subtitles(state, req).await,
        ("GET", "/api/favorites") => favorites_list(),
        ("POST", "/api/favorites/toggle") => favorites_toggle(state, req).await,
        ("GET", "/api/recent") => recent_list(),
        ("POST", "/api/play") => play(state, req).await,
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
        "title": clean_title(&item.title),
        "type": media_kind(item.media_type),
        "year": item.year,
        "poster": item.poster_url,
        "seasons": item.season_count,
    })
}

fn param_usize(req: &Request, key: &str) -> usize {
    req.query
        .get(key)
        .and_then(|v| v.parse().ok())
        .unwrap_or(0)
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

async fn cached_details(state: &ApiState, id: &str) -> Result<MediaDetails, String> {
    if let Ok(map) = state.details.lock()
        && let Some(found) = map.get(id)
    {
        return Ok(found.clone());
    }
    ensure_init(state).await;
    let fetched = state
        .service
        .details_typed(ProviderKind::MovieBox, id)
        .await
        .map_err(|e| e.to_string())?;
    if let Ok(mut map) = state.details.lock() {
        map.insert(id.to_string(), fetched.clone());
    }
    Ok(fetched)
}

async fn cached_releases(
    state: &ApiState,
    id: &str,
    season: usize,
    episode: usize,
) -> Result<Vec<Release>, String> {
    let key = format!("{id}:{season}:{episode}");
    if let Ok(map) = state.releases.lock()
        && let Some(found) = map.get(&key)
    {
        return Ok(found.clone());
    }
    ensure_init(state).await;
    let fetched = state
        .service
        .episode_streams(ProviderKind::MovieBox, id, season, episode)
        .await
        .map_err(|e| e.to_string())?;
    if let Ok(mut map) = state.releases.lock() {
        map.insert(key, fetched.clone());
    }
    Ok(fetched)
}

// ---------- routes ----------

fn health() -> Reply {
    let players: Vec<Value> = crate::player::detect()
        .into_iter()
        .map(|kind| json!({ "key": kind.config_key(), "label": kind.label() }))
        .collect();
    json_ok(json!({
        "ok": true,
        "version": env!("CARGO_PKG_VERSION"),
        "termux": crate::config::is_termux_environment(),
        "players": players,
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
    ensure_init(state).await;
    let page = param_usize(req, "page").max(1);
    match state
        .service
        .search_typed(ProviderKind::MovieBox, query, page)
        .await
    {
        Ok(items) => json_ok(json!({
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
    let d = match cached_details(state, id).await {
        Ok(d) => d,
        Err(err) => return json_err(502, err),
    };
    let favorite = FavoritesManager::new()
        .items
        .iter()
        .any(|f| f.subject_id == d.id.value);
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
    }))
}

async fn streams(state: &Arc<ApiState>, req: &Request) -> Reply {
    let id = param_str(req, "id");
    if id.is_empty() {
        return json_err(400, "Missing id");
    }
    let season = param_usize(req, "season");
    let episode = param_usize(req, "episode");
    match cached_releases(state, id, season, episode).await {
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
    let releases = match cached_releases(state, id, season, episode).await {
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
    let siblings = match cached_details(state, id).await {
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
    let details = match cached_details(state, id).await {
        Ok(d) => d,
        Err(err) => return json_err(502, err),
    };
    let mut manager = FavoritesManager::new();
    let item = FavoriteItem::from_details(ProviderKind::MovieBox.cache_key(), &details);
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
    let subtitle_index = body.get("subtitle").and_then(Value::as_u64).map(|v| v as usize);
    let player_key = body.get("player").and_then(Value::as_str).unwrap_or("");

    let releases = match cached_releases(state, id, season, episode).await {
        Ok(r) => r,
        Err(err) => return json_err(502, err),
    };
    let Some(release) = releases.get(release_index) else {
        return json_err(422, "That quality is no longer available. Reload the list.");
    };
    let Some(mirror) = release.mirrors.first() else {
        return json_err(422, "No playable link was found for this quality.");
    };
    let url = mirror.resolver_url.clone();
    let headers = mirror.headers.clone();
    let max_height = Some(release.resolution_u64()).filter(|&h| h > 0);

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

    let spawned = launch(kind, &url, subtitle_url.as_deref(), &headers, max_height);
    if let Err(err) = spawned {
        return json_err(502, format!("Could not start the player: {err}"));
    }

    if let Ok(details) = cached_details(state, id).await {
        let item = WatchHistoryItem::from_details(
            ProviderKind::MovieBox.cache_key(),
            &details,
            season,
            episode,
        );
        let mut history = HistoryManager::new();
        history.record_start(&item, 0);
        history.save();
    }
    json_ok(json!({ "started": true, "player": kind.label() }))
}

fn launch(
    kind: crate::player::PlayerKind,
    url: &str,
    subtitle: Option<&str>,
    headers: &[(String, String)],
    max_height: Option<u64>,
) -> std::io::Result<()> {
    let mut candidates: Vec<std::process::Command> = Vec::new();
    if kind == crate::player::PlayerKind::AndroidIntent {
        for (_, cmd) in crate::player::android_intent_commands(url, subtitle, headers) {
            candidates.push(cmd);
        }
    } else {
        candidates.push(crate::player::command(
            kind, url, subtitle, headers, None, None, None, max_height,
        ));
    }
    let mut last_err = std::io::Error::other("no launcher available");
    for mut cmd in candidates {
        cmd.stdin(std::process::Stdio::null())
            .stdout(std::process::Stdio::null())
            .stderr(std::process::Stdio::null());
        crate::player::configure_detached_process(&mut cmd);
        match cmd.spawn() {
            Ok(mut child) => {
                std::thread::spawn(move || {
                    let _ = child.wait();
                });
                return Ok(());
            }
            Err(err) => last_err = err,
        }
    }
    Err(last_err)
}
