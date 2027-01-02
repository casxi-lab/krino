//! Long-lived interactive Lean language-server worker binary launched by
//! `krino-source` under `krino-job`'s `HostBackend` (`Compile`, `ExecRight::None`).
//!
//! Reads `lean --server` stdout on a dedicated thread and drains stderr bounded
//! (`<= 64 KiB`) on a second dedicated thread so the main event loop handles
//! inbound notifications, cancellation, `didChange`, and shutdown promptly
//! without blocking on LSP stdout reads.

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, VecDeque};
use std::env;
use std::fs;
use std::io::{self, BufReader, BufWriter, Read, Write};
use std::path::{Path, PathBuf};
use std::process::{Child, Command, ExitCode, Stdio};
use std::sync::{Arc, Mutex, mpsc};
use std::thread;
use std::time::{Duration, Instant};

use krino_source::json::{JsonError, JsonValue, MAX_LSP_FRAME_BYTES, truncate_for_error};
use krino_source::lsp::{
    LspError, MAX_SERVER_STDERR_BYTES, build_cancel_request_notification,
    build_did_change_full_notification, build_did_open_notification, build_document_symbol_request,
    build_exit_notification, build_initialize_request, build_initialized_notification,
    build_shutdown_request, build_wait_for_diagnostics_request, json_obj, read_lsp_frame,
    write_lsp_frame,
};
use krino_source::session::{
    BlobDescriptor, LATEST_SOURCE_VERSION_FILE, MAX_ASSEMBLED_TEXT_BYTES,
    MAX_NOTIFICATION_FILE_BYTES, read_verified_blob, read_verified_raw_bytes, write_file_atomic,
    write_response_blob,
};

const POLL_INTERVAL: Duration = Duration::from_millis(5);
const HANDSHAKE_TIMEOUT: Duration = Duration::from_secs(30);
const MAX_QUEUED_NOTIF_FILES: usize = 64;
const MAX_FRAMES_PER_TICK: usize = 128;
const NOTIF_OVERFLOW_FRAME_FILE: &str = "notif-overflow-frame.json";
const MAX_STDERR_SNIPPET_CHARS: usize = 512;
const STDERR_JOIN_TIMEOUT: Duration = Duration::from_millis(500);

struct Cli {
    session_dir: PathBuf,
    blobs_dir: PathBuf,
    lean_bin: PathBuf,
    root_uri: String,
    lake_blocked_path: Option<PathBuf>,
    allow_lake_for_tests: bool,
    lean_args: Vec<String>,
}

fn parse_cli() -> Result<Cli, String> {
    let mut args = env::args().skip(1);
    let (mut session_dir, mut blobs_dir, mut lean_bin) = (None, None, None);
    let mut root_uri = "file:///".to_owned();
    let mut lake_blocked_path = None;
    let mut allow_lake_for_tests = false;
    let mut lean_args = Vec::new();
    while let Some(arg) = args.next() {
        let mut next = |flag: &str| {
            args.next()
                .ok_or_else(|| format!("missing value for {flag}"))
        };
        match arg.as_str() {
            "--session-dir" => session_dir = Some(PathBuf::from(next("--session-dir")?)),
            "--blobs-dir" => blobs_dir = Some(PathBuf::from(next("--blobs-dir")?)),
            "--lean-bin" => lean_bin = Some(PathBuf::from(next("--lean-bin")?)),
            "--root-uri" => root_uri = next("--root-uri")?,
            "--lake-blocked-path" => {
                lake_blocked_path = Some(PathBuf::from(next("--lake-blocked-path")?));
            }
            "--allow-lake-for-tests" => allow_lake_for_tests = true,
            "--lean-arg" => lean_args.push(next("--lean-arg")?),
            other => return Err(format!("unknown argument '{other}'")),
        }
    }
    if lake_blocked_path.is_none() && !allow_lake_for_tests {
        return Err("missing --lake-blocked-path (or --allow-lake-for-tests)".into());
    }
    if lake_blocked_path.is_some() && allow_lake_for_tests {
        return Err("--lake-blocked-path and --allow-lake-for-tests are mutually exclusive".into());
    }
    Ok(Cli {
        session_dir: session_dir.ok_or("missing --session-dir")?,
        blobs_dir: blobs_dir.ok_or("missing --blobs-dir")?,
        lean_bin: lean_bin.ok_or("missing --lean-bin")?,
        root_uri,
        lake_blocked_path,
        allow_lake_for_tests,
        lean_args,
    })
}

enum Inbound {
    Frame(JsonValue),
    ContentLimitExceeded,
    Eof,
    Err(String),
}

fn is_recoverable_content_limit(err: &LspError) -> bool {
    matches!(
        err,
        LspError::Json(
            JsonError::DepthExceeded { .. }
                | JsonError::TooManyNodes { .. }
                | JsonError::StringTooLong { .. }
        )
    )
}

fn is_jsonrpc_response(val: &JsonValue) -> bool {
    val.get("id").is_some() && val.get("method").is_none()
}

fn is_jsonrpc_request(val: &JsonValue) -> bool {
    val.get("id").is_some() && val.get("method").is_some()
}

fn validate_jsonrpc_response(val: &JsonValue) -> Result<(), String> {
    if val.get("result").is_some() == val.get("error").is_some() {
        return Err(
            "malformed JSON-RPC response: must carry exactly one of 'result' or 'error'".into(),
        );
    }
    if let Some(err) = val.get("error")
        && !matches!(err, JsonValue::Object(_))
    {
        return Err("malformed JSON-RPC response: 'error' must be an object".into());
    }
    Ok(())
}

fn check_null_id_error(val: &JsonValue) -> Result<(), String> {
    if matches!(val.get("id"), Some(JsonValue::Null))
        && let Some(err_val) = val.get("error")
        && !matches!(err_val, JsonValue::Null)
    {
        return Err(format!(
            "lean --server JSON-RPC error with null id: {}",
            truncate_for_error(&err_val.to_json_string())
        ));
    }
    Ok(())
}

fn reply_method_not_found<W: Write>(stdin: &mut W, req_id: &JsonValue) -> Result<(), String> {
    let msg = json_obj(vec![
        ("jsonrpc", JsonValue::String("2.0".to_owned())),
        ("id", req_id.clone()),
        (
            "error",
            json_obj(vec![
                ("code", JsonValue::int(-32601)),
                (
                    "message",
                    JsonValue::String("method not supported".to_owned()),
                ),
            ]),
        ),
    ]);
    write_lsp_frame(stdin, &msg).map_err(|e| format!("send method-not-found reply: {e}"))
}

fn emit_limit_overflow(blobs_dir: &Path) -> Result<(), String> {
    let ov = json_obj(vec![
        ("overflow", JsonValue::Bool(true)),
        ("method", JsonValue::String("lsp_frame_limit".to_owned())),
        ("bytes", JsonValue::uint(0)),
    ]);
    write_file_atomic(
        blobs_dir,
        NOTIF_OVERFLOW_FRAME_FILE,
        ov.to_json_string().as_bytes(),
    )
    .map_err(|e| format!("write frame-limit overflow sentinel: {e}"))
}

enum WorkerOp {
    Sync(String),
    WaitDiagnostics,
    DocumentSymbols,
}

struct PendingSync {
    req_id: u64,
    source_version: u64,
    lsp_version: i64,
    uri: String,
    op: WorkerOp,
}

struct InFlightWait {
    req_id: u64,
    source_version: u64,
    lsp_version: i64,
    lsp_id: u64,
    user_cancelled: bool,
    superseded: bool,
}

fn parse_req_file(text: &str) -> Option<(u64, u64, String)> {
    let (mut id, mut source, mut payload) = (None, None, None);
    for line in text.lines() {
        if let Some((k, v)) = line.split_once('=') {
            match k {
                "id" => id = v.parse::<u64>().ok(),
                "source" => source = v.parse::<u64>().ok(),
                "payload" => payload = Some(v.to_owned()),
                _ => {}
            }
        }
    }
    Some((id?, source?, payload?))
}

fn parse_cancel_file(text: &str) -> Option<u64> {
    text.lines().find_map(|line| {
        let (k, v) = line.split_once('=')?;
        (k == "id").then(|| v.parse::<u64>().ok()).flatten()
    })
}

fn read_latest_source_version(blobs_dir: &Path) -> Option<u64> {
    fs::read_to_string(blobs_dir.join(LATEST_SOURCE_VERSION_FILE))
        .ok()?
        .trim()
        .parse::<u64>()
        .ok()
}

fn write_resp_cancelled(
    session_dir: &Path,
    req_id: u64,
    source: u64,
    pid: u32,
    seq: u64,
) -> Result<(), String> {
    let body = format!("id={req_id}\nsource={source}\npid={pid}\nseq={seq}\nstatus=cancelled\n");
    write_file_atomic(session_dir, &format!("resp-{req_id}.txt"), body.as_bytes())
        .map_err(|e| format!("write cancelled response {req_id}: {e}"))
}

fn write_resp_ok(
    session_dir: &Path,
    req_id: u64,
    source: u64,
    pid: u32,
    seq: u64,
    desc: &BlobDescriptor,
) -> Result<(), String> {
    let body = format!(
        "id={req_id}\nsource={source}\npid={pid}\nseq={seq}\nstatus=ok\npayload={}\n",
        desc.encode()
    );
    write_file_atomic(session_dir, &format!("resp-{req_id}.txt"), body.as_bytes())
        .map_err(|e| format!("write ok response {req_id}: {e}"))
}

fn count_pending_notif_files(blobs_dir: &Path) -> Result<usize, String> {
    let rd = fs::read_dir(blobs_dir).map_err(|e| format!("read blobs dir: {e}"))?;
    Ok(rd
        .flatten()
        .filter(|e| {
            let s = e.file_name();
            let s = s.to_string_lossy();
            s.starts_with("notif-") && s.ends_with(".json")
        })
        .count())
}

fn write_one_notification(
    blobs_dir: &Path,
    notif_seq: &mut u64,
    method: &str,
    params: &JsonValue,
) -> Result<(), String> {
    *notif_seq += 1;
    let payload = json_obj(vec![
        ("method", JsonValue::String(method.to_owned())),
        ("params", params.clone()),
    ]);
    let raw = payload.to_json_string();
    let name = format!("notif-{:08}.json", *notif_seq);
    if raw.len() > MAX_NOTIFICATION_FILE_BYTES {
        let version = match method {
            "textDocument/publishDiagnostics" => params.get("version").and_then(JsonValue::as_i64),
            "$/lean/fileProgress" => params
                .get("textDocument")
                .and_then(|td| td.get("version"))
                .and_then(JsonValue::as_i64),
            _ => None,
        };
        let ov = json_obj(vec![
            ("overflow", JsonValue::Bool(true)),
            ("method", JsonValue::String(method.to_owned())),
            ("version", version.map_or(JsonValue::Null, JsonValue::int)),
            ("bytes", JsonValue::uint(raw.len() as u64)),
        ]);
        write_file_atomic(blobs_dir, &name, ov.to_json_string().as_bytes())
            .map_err(|e| format!("write oversized notification sentinel '{name}': {e}"))
    } else {
        write_file_atomic(blobs_dir, &name, raw.as_bytes())
            .map_err(|e| format!("write notification '{name}': {e}"))
    }
}

struct DeferredNotif {
    order: u64,
    method: &'static str,
    params: JsonValue,
}

#[derive(Default)]
struct DeferredNotifs {
    diagnostics: Option<DeferredNotif>,
    progress: Option<DeferredNotif>,
    next_order: u64,
}

impl DeferredNotifs {
    fn is_empty(&self) -> bool {
        self.diagnostics.is_none() && self.progress.is_none()
    }

    fn record(&mut self, method: &'static str, params: JsonValue) {
        self.next_order += 1;
        let entry = DeferredNotif {
            order: self.next_order,
            method,
            params,
        };
        match method {
            "textDocument/publishDiagnostics" => self.diagnostics = Some(entry),
            "$/lean/fileProgress" => self.progress = Some(entry),
            _ => {}
        }
    }

    fn pop_oldest(&mut self) -> Option<DeferredNotif> {
        match (&self.diagnostics, &self.progress) {
            (Some(d), Some(p)) if d.order <= p.order => self.diagnostics.take(),
            (Some(_), Some(_)) => self.progress.take(),
            (Some(_), None) => self.diagnostics.take(),
            (None, Some(_)) => self.progress.take(),
            (None, None) => None,
        }
    }

    fn flush_available(&mut self, blobs_dir: &Path, notif_seq: &mut u64) -> Result<(), String> {
        if self.is_empty() {
            return Ok(());
        }
        let mut pending = count_pending_notif_files(blobs_dir)?;
        while pending < MAX_QUEUED_NOTIF_FILES
            && let Some(item) = self.pop_oldest()
        {
            write_one_notification(blobs_dir, notif_seq, item.method, &item.params)?;
            pending += 1;
        }
        Ok(())
    }

    fn flush_all(&mut self, blobs_dir: &Path, notif_seq: &mut u64) -> Result<(), String> {
        while let Some(item) = self.pop_oldest() {
            write_one_notification(blobs_dir, notif_seq, item.method, &item.params)?;
        }
        Ok(())
    }
}

fn known_notif_method(method: &str) -> Option<&'static str> {
    match method {
        "textDocument/publishDiagnostics" => Some("textDocument/publishDiagnostics"),
        "$/lean/fileProgress" => Some("$/lean/fileProgress"),
        _ => None,
    }
}

fn emit_notification(
    deferred: &mut DeferredNotifs,
    blobs_dir: &Path,
    notif_seq: &mut u64,
    method: &'static str,
    params: &JsonValue,
) -> Result<(), String> {
    let mut pending = count_pending_notif_files(blobs_dir)?;
    while pending < MAX_QUEUED_NOTIF_FILES
        && let Some(item) = deferred.pop_oldest()
    {
        write_one_notification(blobs_dir, notif_seq, item.method, &item.params)?;
        pending += 1;
    }
    if pending < MAX_QUEUED_NOTIF_FILES && deferred.is_empty() {
        write_one_notification(blobs_dir, notif_seq, method, params)?;
    } else {
        deferred.record(method, params.clone());
    }
    Ok(())
}

fn list_numbered_files(dir: &Path, prefix: &str) -> Vec<(u64, PathBuf)> {
    let Ok(rd) = fs::read_dir(dir) else {
        return Vec::new();
    };
    let mut out = Vec::new();
    for entry in rd.flatten() {
        let name = entry.file_name().to_string_lossy().into_owned();
        if let Some(mid) = name
            .strip_prefix(prefix)
            .and_then(|s| s.strip_suffix(".txt"))
            && let Ok(num) = mid.parse::<u64>()
        {
            out.push((num, entry.path()));
        }
    }
    out.sort_by_key(|(n, _)| *n);
    out
}

fn shutdown_child<W: Write>(stdin: &mut W, child: &mut Child, next_lsp_id: &mut u64) {
    let id = *next_lsp_id;
    *next_lsp_id += 1;
    let _ = write_lsp_frame(stdin, &build_shutdown_request(id));
    let _ = write_lsp_frame(stdin, &build_exit_notification());
    let deadline = Instant::now() + Duration::from_millis(200);
    while Instant::now() < deadline {
        if let Ok(Some(_)) = child.try_wait() {
            return;
        }
        thread::sleep(Duration::from_millis(10));
    }
    let _ = child.kill();
    let _ = child.wait();
}

fn format_stderr_snippet(stderr_buf: &Arc<Mutex<Vec<u8>>>) -> String {
    let Ok(guard) = stderr_buf.lock() else {
        return String::new();
    };
    if guard.is_empty() {
        return String::new();
    }
    let text = String::from_utf8_lossy(&guard);
    let mut out = String::new();
    let mut truncated = false;
    for (count, ch) in text.chars().flat_map(char::escape_debug).enumerate() {
        if count >= MAX_STDERR_SNIPPET_CHARS {
            truncated = true;
            break;
        }
        out.push(ch);
    }
    if truncated {
        out.push_str("...");
    }
    out
}

#[allow(clippy::too_many_arguments)]
fn poll_host_requests_and_cancels<W: Write>(
    cli: &Cli,
    child_stdin: &mut W,
    deferred: &mut DeferredNotifs,
    notif_seq: &mut u64,
    latest_source_version: &mut u64,
    pending_reqs: &mut VecDeque<PendingSync>,
    in_flight: &mut BTreeMap<u64, InFlightWait>,
    worker_pid: u32,
    incremental_seq: u64,
) -> Result<(), String> {
    // List cancel-* BEFORE reading latest-source-version.txt AND BEFORE listing
    // req-*:
    // 1. The host always atomically updates latest-source-version.txt before
    //    advance_versions emits superseding cancel-* files, so reading the
    //    version marker after listing cancel-* guarantees any superseding
    //    cancel observes the newer version.
    // 2. The host always writes req-N before cancel-N, so listing cancel-*
    //    before req-* and applying cancels only after loading req-* guarantees
    //    every listed cancel-N finds its target in pending_reqs or in_flight
    //    (or the target already settled) and never drops a cancel for a
    //    request not yet listed.
    let cancel_files = list_numbered_files(&cli.session_dir, "cancel-");
    if let Some(ver) = read_latest_source_version(&cli.blobs_dir) {
        *latest_source_version = (*latest_source_version).max(ver);
    }

    for (_, req_path) in list_numbered_files(&cli.session_dir, "req-") {
        let Ok(raw) = fs::read_to_string(&req_path) else {
            continue;
        };
        let _ = fs::remove_file(&req_path);
        let Some((req_id, source_version, payload)) = parse_req_file(&raw) else {
            return Err(format!("malformed request file '{}'", req_path.display()));
        };
        *latest_source_version = (*latest_source_version).max(source_version);
        let desc = BlobDescriptor::decode(&payload).map_err(|e| e.to_string())?;
        let body = read_verified_blob(&cli.blobs_dir, &desc, MAX_LSP_FRAME_BYTES)
            .map_err(|e| e.to_string())?;
        let op = body
            .get("op")
            .and_then(JsonValue::as_str)
            .ok_or("worker request missing op")?;
        let lsp_version = body
            .get("lsp_version")
            .and_then(JsonValue::as_i64)
            .ok_or("worker request missing lsp_version")?;
        let uri = body
            .get("uri")
            .and_then(JsonValue::as_str)
            .ok_or("worker request missing uri")?
            .to_owned();
        let worker_op = match op {
            "sync" => {
                let text_blob_raw = body
                    .get("text_blob")
                    .and_then(JsonValue::as_str)
                    .ok_or("sync request missing text_blob")?;
                let text_desc = BlobDescriptor::decode(text_blob_raw).map_err(|e| e.to_string())?;
                if text_desc.kind != "src" {
                    return Err(format!(
                        "sync request text_blob has unexpected kind '{}'",
                        truncate_for_error(&text_desc.kind)
                    ));
                }
                let raw_text =
                    read_verified_raw_bytes(&cli.blobs_dir, &text_desc, MAX_ASSEMBLED_TEXT_BYTES)
                        .map_err(|e| e.to_string())?;
                let text = String::from_utf8(raw_text).map_err(|e| {
                    format!(
                        "source blob '{}' is not valid UTF-8: {e}",
                        truncate_for_error(&text_desc.filename)
                    )
                })?;
                WorkerOp::Sync(text)
            }
            "wait_diagnostics" => WorkerOp::WaitDiagnostics,
            "document_symbols" => WorkerOp::DocumentSymbols,
            _ => return Err("unsupported worker op".into()),
        };
        pending_reqs.push_back(PendingSync {
            req_id,
            source_version,
            lsp_version,
            uri,
            op: worker_op,
        });
    }

    for (_, cancel_path) in cancel_files {
        let Ok(raw) = fs::read_to_string(&cancel_path) else {
            continue;
        };
        let _ = fs::remove_file(&cancel_path);
        let Some(target_id) = parse_cancel_file(&raw) else {
            continue;
        };
        if let Some(pos) = pending_reqs.iter().position(|r| r.req_id == target_id) {
            let removed = pending_reqs.remove(pos).expect("valid index");
            deferred.flush_all(&cli.blobs_dir, notif_seq)?;
            write_resp_cancelled(
                &cli.session_dir,
                removed.req_id,
                removed.source_version,
                worker_pid,
                incremental_seq,
            )?;
            continue;
        }
        if let Some(entry) = in_flight.values_mut().find(|e| e.req_id == target_id) {
            if *latest_source_version > entry.source_version {
                entry.superseded = true;
            } else if !entry.user_cancelled {
                entry.user_cancelled = true;
                write_lsp_frame(
                    child_stdin,
                    &build_cancel_request_notification(entry.lsp_id),
                )
                .map_err(|e| format!("send $/cancelRequest: {e}"))?;
            }
        }
    }
    Ok(())
}

fn run_session<W: Write>(
    cli: &Cli,
    child: &mut Child,
    child_stdin: &mut W,
    rx: &mpsc::Receiver<Inbound>,
    lean_pid: u32,
) -> Result<(), String> {
    let worker_pid = std::process::id();
    let shutdown_path = cli.session_dir.join("shutdown.txt");
    let mut next_lsp_id: u64 = 1;
    let init_id = next_lsp_id;
    next_lsp_id += 1;
    write_lsp_frame(
        child_stdin,
        &build_initialize_request(init_id, &cli.root_uri),
    )
    .map_err(|e| format!("send initialize: {e}"))?;

    let mut notif_seq: u64 = 0;
    let mut deferred = DeferredNotifs::default();
    let mut incremental_seq: u64 = 0;
    let mut latest_source_version: u64 = 0;
    let mut pending_reqs: VecDeque<PendingSync> = VecDeque::new();
    let mut in_flight: BTreeMap<u64, InFlightWait> = BTreeMap::new();

    let handshake_deadline = Instant::now() + HANDSHAKE_TIMEOUT;
    let mut initialized = false;
    while !initialized {
        if shutdown_path.exists() {
            let _ = fs::remove_file(&shutdown_path);
            shutdown_child(child_stdin, child, &mut next_lsp_id);
            return Ok(());
        }
        if Instant::now() >= handshake_deadline {
            return Err("lean --server initialize handshake timed out".to_owned());
        }
        if let Ok(Some(status)) = child.try_wait() {
            return Err(format!("lean --server exited before initialize: {status}"));
        }
        deferred.flush_available(&cli.blobs_dir, &mut notif_seq)?;
        poll_host_requests_and_cancels(
            cli,
            child_stdin,
            &mut deferred,
            &mut notif_seq,
            &mut latest_source_version,
            &mut pending_reqs,
            &mut in_flight,
            worker_pid,
            incremental_seq,
        )?;
        match rx.recv_timeout(POLL_INTERVAL) {
            Ok(Inbound::Frame(val)) => {
                if is_jsonrpc_response(&val) {
                    check_null_id_error(&val)?;
                    if val.get("id").and_then(JsonValue::as_u64) == Some(init_id) {
                        validate_jsonrpc_response(&val)?;
                        if let Some(err_val) = val.get("error")
                            && !matches!(err_val, JsonValue::Null)
                        {
                            return Err(format!(
                                "lean --server initialize returned error: {}",
                                truncate_for_error(&err_val.to_json_string())
                            ));
                        }
                        initialized = true;
                    }
                } else if is_jsonrpc_request(&val)
                    && let Some(req_id) = val.get("id")
                {
                    reply_method_not_found(child_stdin, req_id)?;
                } else if let Some(method) = val
                    .get("method")
                    .and_then(JsonValue::as_str)
                    .and_then(known_notif_method)
                {
                    let params = val
                        .get("params")
                        .ok_or_else(|| format!("LSP notification '{method}' missing params"))?;
                    emit_notification(
                        &mut deferred,
                        &cli.blobs_dir,
                        &mut notif_seq,
                        method,
                        params,
                    )?;
                }
            }
            Ok(Inbound::ContentLimitExceeded) => {
                emit_limit_overflow(&cli.blobs_dir)?;
            }
            Ok(Inbound::Eof) => {
                return Err("lean --server exited before initialize response".into());
            }
            Ok(Inbound::Err(e)) => {
                return Err(format!("LSP stream framing error during initialize: {e}"));
            }
            Err(mpsc::RecvTimeoutError::Timeout) => {}
            Err(mpsc::RecvTimeoutError::Disconnected) => {
                return Err("LSP reader disconnected".into());
            }
        }
    }
    write_lsp_frame(child_stdin, &build_initialized_notification())
        .map_err(|e| format!("send initialized: {e}"))?;

    let mut doc_opened = false;

    loop {
        if shutdown_path.exists() {
            let _ = fs::remove_file(&shutdown_path);
            shutdown_child(child_stdin, child, &mut next_lsp_id);
            return Ok(());
        }
        deferred.flush_available(&cli.blobs_dir, &mut notif_seq)?;

        let mut first = match rx.recv_timeout(POLL_INTERVAL) {
            Ok(msg) => Some(msg),
            Err(mpsc::RecvTimeoutError::Timeout) => None,
            Err(mpsc::RecvTimeoutError::Disconnected) => Some(Inbound::Eof),
        };
        let mut processed = 0usize;
        while processed < MAX_FRAMES_PER_TICK
            && let Some(msg) = first.take().or_else(|| rx.try_recv().ok())
        {
            processed += 1;
            match msg {
                Inbound::Eof => return Err("lean --server stdout closed unexpectedly".into()),
                Inbound::ContentLimitExceeded => {
                    emit_limit_overflow(&cli.blobs_dir)?;
                }
                Inbound::Err(e) => {
                    return Err(format!("LSP stream framing error: {e}"));
                }
                Inbound::Frame(val) => {
                    if is_jsonrpc_response(&val) {
                        check_null_id_error(&val)?;
                        if let Some(lsp_id) = val.get("id").and_then(JsonValue::as_u64)
                            && let Some(entry) = in_flight.remove(&lsp_id)
                        {
                            validate_jsonrpc_response(&val)?;
                            deferred.flush_all(&cli.blobs_dir, &mut notif_seq)?;
                            if entry.user_cancelled {
                                write_resp_cancelled(
                                    &cli.session_dir,
                                    entry.req_id,
                                    entry.source_version,
                                    worker_pid,
                                    incremental_seq,
                                )?;
                            } else {
                                incremental_seq += 1;
                                let resp_json = json_obj(vec![
                                    ("lsp_version", JsonValue::int(entry.lsp_version)),
                                    ("lean_pid", JsonValue::uint(u64::from(lean_pid))),
                                    (
                                        "result",
                                        val.get("result").cloned().unwrap_or(JsonValue::Null),
                                    ),
                                    (
                                        "error",
                                        val.get("error").cloned().unwrap_or(JsonValue::Null),
                                    ),
                                ]);
                                let desc =
                                    write_response_blob(&cli.blobs_dir, entry.req_id, &resp_json)
                                        .map_err(|e| e.to_string())?;
                                write_resp_ok(
                                    &cli.session_dir,
                                    entry.req_id,
                                    entry.source_version,
                                    worker_pid,
                                    incremental_seq,
                                    &desc,
                                )?;
                            }
                        }
                    } else if is_jsonrpc_request(&val)
                        && let Some(req_id) = val.get("id")
                    {
                        reply_method_not_found(child_stdin, req_id)?;
                    } else if let Some(method) = val
                        .get("method")
                        .and_then(JsonValue::as_str)
                        .and_then(known_notif_method)
                    {
                        let params = val
                            .get("params")
                            .ok_or_else(|| format!("LSP notification '{method}' missing params"))?;
                        emit_notification(
                            &mut deferred,
                            &cli.blobs_dir,
                            &mut notif_seq,
                            method,
                            params,
                        )?;
                    }
                }
            }
        }

        if let Ok(Some(status)) = child.try_wait() {
            return Err(format!("lean --server exited prematurely: {status}"));
        }

        poll_host_requests_and_cancels(
            cli,
            child_stdin,
            &mut deferred,
            &mut notif_seq,
            &mut latest_source_version,
            &mut pending_reqs,
            &mut in_flight,
            worker_pid,
            incremental_seq,
        )?;

        while let Some(req) = pending_reqs.pop_front() {
            if let WorkerOp::Sync(text) = &req.op {
                if !doc_opened {
                    write_lsp_frame(
                        child_stdin,
                        &build_did_open_notification(&req.uri, req.lsp_version, text),
                    )
                    .map_err(|e| format!("send didOpen: {e}"))?;
                    doc_opened = true;
                } else {
                    write_lsp_frame(
                        child_stdin,
                        &build_did_change_full_notification(&req.uri, req.lsp_version, text),
                    )
                    .map_err(|e| format!("send didChange: {e}"))?;
                }

                let older_lsp_ids: Vec<u64> = in_flight
                    .iter()
                    .filter_map(|(&lid, e)| {
                        ((e.superseded || e.user_cancelled)
                            && e.source_version < req.source_version)
                            .then_some(lid)
                    })
                    .collect();
                for old_lid in older_lsp_ids {
                    if let Some(old) = in_flight.remove(&old_lid) {
                        if !old.user_cancelled {
                            write_lsp_frame(
                                child_stdin,
                                &build_cancel_request_notification(old.lsp_id),
                            )
                            .map_err(|e| format!("send superseded $/cancelRequest: {e}"))?;
                        }
                        deferred.flush_all(&cli.blobs_dir, &mut notif_seq)?;
                        write_resp_cancelled(
                            &cli.session_dir,
                            old.req_id,
                            old.source_version,
                            worker_pid,
                            incremental_seq,
                        )?;
                    }
                }
            }

            let lsp_id = next_lsp_id;
            next_lsp_id += 1;
            let frame = match req.op {
                WorkerOp::Sync(_) | WorkerOp::WaitDiagnostics => {
                    build_wait_for_diagnostics_request(lsp_id, &req.uri, req.lsp_version)
                }
                WorkerOp::DocumentSymbols => build_document_symbol_request(lsp_id, &req.uri),
            };
            write_lsp_frame(child_stdin, &frame)
                .map_err(|e| format!("send LSP request {lsp_id}: {e}"))?;
            in_flight.insert(
                lsp_id,
                InFlightWait {
                    req_id: req.req_id,
                    source_version: req.source_version,
                    lsp_version: req.lsp_version,
                    lsp_id,
                    user_cancelled: false,
                    superseded: false,
                },
            );
        }

        // If a superseding edit was itself cancelled while queued, settle any
        // remaining in-flight superseded waits immediately so they cannot trip
        // HungRequest.
        if pending_reqs.is_empty() {
            let orphan_superseded: Vec<u64> = in_flight
                .iter()
                .filter_map(|(&lid, e)| e.superseded.then_some(lid))
                .collect();
            for old_lid in orphan_superseded {
                if let Some(old) = in_flight.remove(&old_lid) {
                    write_lsp_frame(child_stdin, &build_cancel_request_notification(old.lsp_id))
                        .map_err(|e| format!("send superseded $/cancelRequest: {e}"))?;
                    deferred.flush_all(&cli.blobs_dir, &mut notif_seq)?;
                    write_resp_cancelled(
                        &cli.session_dir,
                        old.req_id,
                        old.source_version,
                        worker_pid,
                        incremental_seq,
                    )?;
                }
            }
        }
    }
}

fn run(cli: Cli) -> Result<(), String> {
    let mut cmd = Command::new(&cli.lean_bin);
    cmd.arg("--server")
        .args(&cli.lean_args)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    if let Some(blocked) = &cli.lake_blocked_path {
        if fs::symlink_metadata(blocked).is_ok() {
            return Err(format!(
                "lake-blocked-path '{}' must not exist",
                blocked.display()
            ));
        }
        cmd.env("LAKE", blocked);
    } else if cli.allow_lake_for_tests {
        if env::var_os("HOME").is_none()
            && let Some(tmp) = env::var_os("TMPDIR")
        {
            cmd.env("HOME", tmp);
        }
        if let Some(bin_dir) = cli.lean_bin.parent() {
            let cur_path = env::var("PATH").unwrap_or_else(|_| "/usr/bin:/bin".to_owned());
            cmd.env("PATH", format!("{}:{cur_path}", bin_dir.display()));
        }
    }
    let mut child = cmd
        .spawn()
        .map_err(|e| format!("spawn lean --server: {e}"))?;
    let lean_pid = child.id();

    let mut child_stdin = BufWriter::new(child.stdin.take().ok_or("missing child stdin")?);
    let child_stdout = child.stdout.take().ok_or("missing child stdout")?;
    let child_stderr = child.stderr.take().ok_or("missing child stderr")?;

    let (tx, rx) = mpsc::channel::<Inbound>();
    thread::spawn(move || {
        let mut reader = BufReader::new(child_stdout);
        loop {
            match read_lsp_frame(&mut reader) {
                Ok(Some(val)) => {
                    if tx.send(Inbound::Frame(val)).is_err() {
                        break;
                    }
                }
                Ok(None) => {
                    let _ = tx.send(Inbound::Eof);
                    break;
                }
                Err(err) if is_recoverable_content_limit(&err) => {
                    if tx.send(Inbound::ContentLimitExceeded).is_err() {
                        break;
                    }
                }
                Err(err) => {
                    let _ = tx.send(Inbound::Err(err.to_string()));
                    break;
                }
            }
        }
    });

    let stderr_buf = Arc::new(Mutex::new(Vec::<u8>::new()));
    let stderr_clone = Arc::clone(&stderr_buf);
    let stderr_handle = thread::spawn(move || {
        let mut r = child_stderr;
        let mut chunk = [0u8; 4096];
        loop {
            match r.read(&mut chunk) {
                Ok(0) | Err(_) => break,
                Ok(n) => {
                    if let Ok(mut guard) = stderr_clone.lock()
                        && guard.len() < MAX_SERVER_STDERR_BYTES
                    {
                        let rem = MAX_SERVER_STDERR_BYTES - guard.len();
                        guard.extend_from_slice(&chunk[..n.min(rem)]);
                    }
                }
            }
        }
    });

    let res = run_session(&cli, &mut child, &mut child_stdin, &rx, lean_pid);
    match res {
        Ok(()) => Ok(()),
        Err(msg) => {
            let _ = child.kill();
            let _ = child.wait();
            let deadline = Instant::now() + STDERR_JOIN_TIMEOUT;
            while !stderr_handle.is_finished() && Instant::now() < deadline {
                thread::sleep(Duration::from_millis(10));
            }
            if stderr_handle.is_finished() {
                let _ = stderr_handle.join();
            }
            let snippet = format_stderr_snippet(&stderr_buf);
            if snippet.is_empty() {
                Err(msg)
            } else {
                Err(format!("{msg}; lean stderr: {snippet}"))
            }
        }
    }
}

fn main() -> ExitCode {
    let cli = match parse_cli() {
        Ok(c) => c,
        Err(msg) => {
            let _ = writeln!(io::stderr(), "krino-source-worker: {msg}");
            return ExitCode::from(2);
        }
    };
    match run(cli) {
        Ok(()) => ExitCode::SUCCESS,
        Err(msg) => {
            let _ = writeln!(io::stderr(), "krino-source-worker: {msg}");
            ExitCode::from(1)
        }
    }
}
