//! Bounded LSP `Content-Length` framing and inbound Lean notification decoders.
//!
//! All inbound frames are untrusted input validated against [`MAX_LSP_FRAME_BYTES`],
//! [`crate::json::MAX_JSON_DEPTH`], [`crate::json::MAX_JSON_STRING_BYTES`], and
//! [`crate::json::MAX_JSON_NODES`].

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::fmt;
use std::io::{self, BufRead, Write};

use crate::json::{
    JsonError, JsonLimits, JsonValue, MAX_LSP_FRAME_BYTES, parse_json_bytes_with_limits,
    truncate_for_error,
};
use crate::position::{LspPosition, LspRange};

/// Maximum single LSP header line length (`8 KiB`).
pub const MAX_LSP_HEADER_LINE_BYTES: usize = 8 * 1024;

/// Maximum number of header lines preceding one LSP frame (`32`).
pub const MAX_LSP_HEADER_LINES: usize = 32;

/// Frozen upper bound on captured `lean --server` stderr bytes (`64 KiB`).
pub const MAX_SERVER_STDERR_BYTES: usize = 64 * 1024;

/// Frozen upper bound on retained diagnostics per unit bucket (`1024`).
pub const MAX_DIAGNOSTICS_PER_UNIT: usize = 1024;

/// Lean JSON-RPC error code emitted by `Watchdog` when a `lean --worker` exits (`-32901`).
pub const LSP_ERROR_WORKER_EXITED: i64 = -32901;

/// Lean JSON-RPC error code emitted by `Watchdog` when a `lean --worker` crashes (`-32902`).
pub const LSP_ERROR_WORKER_CRASHED: i64 = -32902;

/// Typed errors returned by bounded LSP framing and message decoding.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LspError {
    FrameTooLarge { len: usize, max_bytes: usize },
    HeaderTooLong { len: usize, max_bytes: usize },
    TooManyHeaders { max_headers: usize },
    MissingContentLength,
    DuplicateContentLength,
    InvalidHeader(String),
    UnexpectedEof,
    Io(String),
    Json(JsonError),
    Protocol(String),
}

impl fmt::Display for LspError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::FrameTooLarge { len, max_bytes } => {
                write!(f, "LSP frame length {len} exceeds limit {max_bytes}")
            }
            Self::HeaderTooLong { len, max_bytes } => {
                write!(f, "LSP header line length {len} exceeds limit {max_bytes}")
            }
            Self::TooManyHeaders { max_headers } => {
                write!(f, "LSP header count exceeds limit {max_headers}")
            }
            Self::MissingContentLength => f.write_str("LSP frame missing Content-Length"),
            Self::DuplicateContentLength => f.write_str("LSP frame has duplicate Content-Length"),
            Self::InvalidHeader(msg) => write!(f, "invalid LSP header: {msg}"),
            Self::UnexpectedEof => f.write_str("unexpected EOF mid-LSP frame"),
            Self::Io(msg) => write!(f, "LSP I/O error: {msg}"),
            Self::Json(err) => write!(f, "LSP JSON error: {err}"),
            Self::Protocol(msg) => write!(f, "LSP protocol error: {msg}"),
        }
    }
}

impl std::error::Error for LspError {}

/// Reads one bounded LSP `Content-Length` frame and parses its JSON body.
/// Returns `Ok(None)` on clean EOF between frames.
pub fn read_lsp_frame<R: BufRead>(reader: &mut R) -> Result<Option<JsonValue>, LspError> {
    read_lsp_frame_with_limits(reader, JsonLimits::DEFAULT)
}

/// Reads one bounded LSP frame under explicit [`JsonLimits`] (clamped to
/// [`JsonLimits::DEFAULT`] ceilings).
///
/// Stream synchronization contract: only when `Err(LspError::Json(_))` is
/// returned has the full `Content-Length` frame body already been consumed so
/// the reader remains aligned at the next frame header; on any other error the
/// stream must be treated as desynchronized and closed.
pub fn read_lsp_frame_with_limits<R: BufRead>(
    reader: &mut R,
    limits: JsonLimits,
) -> Result<Option<JsonValue>, LspError> {
    let limits = limits.clamped();
    let mut content_length: Option<usize> = None;
    let mut header_lines = 0usize;
    let mut line_buf = Vec::new();

    loop {
        line_buf.clear();
        let mut total = 0usize;
        loop {
            let avail = loop {
                match reader.fill_buf() {
                    Ok(buf) => break buf,
                    Err(e) if e.kind() == io::ErrorKind::Interrupted => continue,
                    Err(e) => return Err(LspError::Io(e.to_string())),
                }
            };
            if avail.is_empty() {
                if total == 0 && header_lines == 0 && content_length.is_none() {
                    return Ok(None);
                }
                return Err(LspError::UnexpectedEof);
            }
            let (take, done) = match avail.iter().position(|&b| b == b'\n') {
                Some(nl) => (nl + 1, true),
                None => (avail.len(), false),
            };
            total += take;
            if total > MAX_LSP_HEADER_LINE_BYTES {
                return Err(LspError::HeaderTooLong {
                    len: total,
                    max_bytes: MAX_LSP_HEADER_LINE_BYTES,
                });
            }
            line_buf.extend_from_slice(&avail[..take]);
            reader.consume(take);
            if done {
                break;
            }
        }

        let line = std::str::from_utf8(&line_buf)
            .map_err(|_| LspError::InvalidHeader("non-UTF-8 header line".to_owned()))?;
        let trimmed = line.trim_end_matches(['\r', '\n']);
        if trimmed.is_empty() {
            if content_length.is_some() {
                break;
            }
            return Err(LspError::MissingContentLength);
        }
        header_lines += 1;
        if header_lines > MAX_LSP_HEADER_LINES {
            return Err(LspError::TooManyHeaders {
                max_headers: MAX_LSP_HEADER_LINES,
            });
        }
        let (name, value) = trimmed.split_once(':').ok_or_else(|| {
            LspError::InvalidHeader(format!("missing ':' in '{}'", truncate_for_error(trimmed)))
        })?;
        if name.trim().eq_ignore_ascii_case("content-length") {
            if content_length.is_some() {
                return Err(LspError::DuplicateContentLength);
            }
            let digits = value.trim();
            if digits.is_empty() || !digits.bytes().all(|b| b.is_ascii_digit()) {
                return Err(LspError::InvalidHeader(format!(
                    "invalid Content-Length '{}'",
                    truncate_for_error(digits)
                )));
            }
            let len: usize = digits.parse().map_err(|_| {
                LspError::InvalidHeader(format!(
                    "Content-Length overflow '{}'",
                    truncate_for_error(digits)
                ))
            })?;
            if len > limits.max_bytes {
                return Err(LspError::FrameTooLarge {
                    len,
                    max_bytes: limits.max_bytes,
                });
            }
            content_length = Some(len);
        }
    }

    let len = content_length.ok_or(LspError::MissingContentLength)?;
    let mut body = vec![0u8; len];
    reader.read_exact(&mut body).map_err(|e| {
        if e.kind() == io::ErrorKind::UnexpectedEof {
            LspError::UnexpectedEof
        } else {
            LspError::Io(e.to_string())
        }
    })?;
    parse_json_bytes_with_limits(&body, limits)
        .map(Some)
        .map_err(LspError::Json)
}

/// Writes one LSP `Content-Length` frame, rejecting payloads exceeding [`MAX_LSP_FRAME_BYTES`].
pub fn write_lsp_frame<W: Write>(writer: &mut W, msg: &JsonValue) -> Result<(), LspError> {
    let body = msg.to_json_string();
    if body.len() > MAX_LSP_FRAME_BYTES {
        return Err(LspError::FrameTooLarge {
            len: body.len(),
            max_bytes: MAX_LSP_FRAME_BYTES,
        });
    }
    let header = format!("Content-Length: {}\r\n\r\n", body.len());
    writer
        .write_all(header.as_bytes())
        .and_then(|()| writer.write_all(body.as_bytes()))
        .and_then(|()| writer.flush())
        .map_err(|e| LspError::Io(e.to_string()))
}

/// Raw diagnostic decoded from `textDocument/publishDiagnostics`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RawLspDiagnostic {
    pub range: LspRange,
    pub full_range: Option<LspRange>,
    pub severity: Option<u32>,
    pub message: String,
    pub is_silent: Option<bool>,
    pub lean_tags: Vec<u32>,
}

/// Decoded `textDocument/publishDiagnostics` notification preserving `Option<i64>` version.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PublishDiagnosticsNotification {
    pub uri: String,
    pub version: Option<i64>,
    pub diagnostics: Vec<RawLspDiagnostic>,
}

/// Strict `$/lean/fileProgress` processing kind (unknown numeric kinds are rejected).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum FileProgressKind {
    Processing = 1,
    FatalError = 2,
}

/// One processing range entry in `$/lean/fileProgress`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FileProgressRange {
    pub range: LspRange,
    pub kind: FileProgressKind,
}

/// Decoded `$/lean/fileProgress` notification preserving `Option<i64>` version.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FileProgressNotification {
    pub uri: String,
    pub version: Option<i64>,
    pub processing: Vec<FileProgressRange>,
}

/// Builds a JSON object from `(key, value)` pairs.
pub fn json_obj(entries: Vec<(&str, JsonValue)>) -> JsonValue {
    let mut map = BTreeMap::new();
    for (k, v) in entries {
        map.insert(k.to_owned(), v);
    }
    JsonValue::Object(map)
}

fn rpc_req(id: u64, method: &str, params: JsonValue) -> JsonValue {
    json_obj(vec![
        ("jsonrpc", JsonValue::String("2.0".to_owned())),
        ("id", JsonValue::uint(id)),
        ("method", JsonValue::String(method.to_owned())),
        ("params", params),
    ])
}

fn rpc_notif(method: &str, params: JsonValue) -> JsonValue {
    json_obj(vec![
        ("jsonrpc", JsonValue::String("2.0".to_owned())),
        ("method", JsonValue::String(method.to_owned())),
        ("params", params),
    ])
}

pub fn build_initialize_request(id: u64, root_uri: &str) -> JsonValue {
    rpc_req(
        id,
        "initialize",
        json_obj(vec![
            ("processId", JsonValue::Null),
            ("rootUri", JsonValue::String(root_uri.to_owned())),
            (
                "capabilities",
                json_obj(vec![(
                    "lean",
                    json_obj(vec![
                        ("silentDiagnosticSupport", JsonValue::Bool(true)),
                        ("rpcWireFormat", JsonValue::String("v1".to_owned())),
                    ]),
                )]),
            ),
        ]),
    )
}

pub fn build_initialized_notification() -> JsonValue {
    rpc_notif("initialized", json_obj(vec![]))
}

pub fn build_did_open_notification(uri: &str, version: i64, text: &str) -> JsonValue {
    rpc_notif(
        "textDocument/didOpen",
        json_obj(vec![
            (
                "textDocument",
                json_obj(vec![
                    ("uri", JsonValue::String(uri.to_owned())),
                    ("languageId", JsonValue::String("lean".to_owned())),
                    ("version", JsonValue::int(version)),
                    ("text", JsonValue::String(text.to_owned())),
                ]),
            ),
            ("dependencyBuildMode", JsonValue::String("never".to_owned())),
        ]),
    )
}

pub fn build_did_change_full_notification(uri: &str, version: i64, text: &str) -> JsonValue {
    rpc_notif(
        "textDocument/didChange",
        json_obj(vec![
            (
                "textDocument",
                json_obj(vec![
                    ("uri", JsonValue::String(uri.to_owned())),
                    ("version", JsonValue::int(version)),
                ]),
            ),
            (
                "contentChanges",
                JsonValue::Array(vec![json_obj(vec![(
                    "text",
                    JsonValue::String(text.to_owned()),
                )])]),
            ),
        ]),
    )
}

/// Maximum number of `DocumentSymbol` nodes collected recursively per response (`16_384`).
pub const MAX_DOCUMENT_SYMBOLS: usize = 16_384;

pub fn build_wait_for_diagnostics_request(id: u64, uri: &str, version: i64) -> JsonValue {
    rpc_req(
        id,
        "textDocument/waitForDiagnostics",
        json_obj(vec![
            ("uri", JsonValue::String(uri.to_owned())),
            ("version", JsonValue::int(version)),
        ]),
    )
}

pub fn build_document_symbol_request(id: u64, uri: &str) -> JsonValue {
    rpc_req(
        id,
        "textDocument/documentSymbol",
        json_obj(vec![(
            "textDocument",
            json_obj(vec![("uri", JsonValue::String(uri.to_owned()))]),
        )]),
    )
}

pub fn build_cancel_request_notification(target_id: u64) -> JsonValue {
    rpc_notif(
        "$/cancelRequest",
        json_obj(vec![("id", JsonValue::uint(target_id))]),
    )
}

pub fn build_shutdown_request(id: u64) -> JsonValue {
    rpc_req(id, "shutdown", JsonValue::Null)
}

pub fn build_exit_notification() -> JsonValue {
    rpc_notif("exit", JsonValue::Null)
}

fn req_u32(obj: &JsonValue, key: &str, ctx: &str) -> Result<u32, LspError> {
    obj.get(key)
        .and_then(JsonValue::as_u64)
        .and_then(|v| u32::try_from(v).ok())
        .ok_or_else(|| LspError::Protocol(format!("invalid {ctx}.{key}")))
}

fn opt_u32(obj: &JsonValue, key: &str, ctx: &str) -> Result<Option<u32>, LspError> {
    match obj.get(key) {
        None | Some(JsonValue::Null) => Ok(None),
        Some(v) => v
            .as_u64()
            .and_then(|n| u32::try_from(n).ok())
            .map(Some)
            .ok_or_else(|| LspError::Protocol(format!("invalid {ctx}.{key}"))),
    }
}

fn opt_i64(obj: &JsonValue, key: &str, ctx: &str) -> Result<Option<i64>, LspError> {
    match obj.get(key) {
        None | Some(JsonValue::Null) => Ok(None),
        Some(v) => v
            .as_i64()
            .map(Some)
            .ok_or_else(|| LspError::Protocol(format!("invalid {ctx}.{key}"))),
    }
}

pub fn parse_lsp_position(val: &JsonValue) -> Result<LspPosition, LspError> {
    Ok(LspPosition::new(
        req_u32(val, "line", "position")?,
        req_u32(val, "character", "position")?,
    ))
}

pub fn parse_lsp_range(val: &JsonValue) -> Result<LspRange, LspError> {
    let start = val
        .get("start")
        .ok_or_else(|| LspError::Protocol("missing range.start".into()))?;
    let end = val
        .get("end")
        .ok_or_else(|| LspError::Protocol("missing range.end".into()))?;
    Ok(LspRange::new(
        parse_lsp_position(start)?,
        parse_lsp_position(end)?,
    ))
}

pub fn parse_publish_diagnostics(
    params: &JsonValue,
) -> Result<PublishDiagnosticsNotification, LspError> {
    match params.get("isIncremental") {
        None | Some(JsonValue::Null) | Some(JsonValue::Bool(false)) => {}
        Some(JsonValue::Bool(true)) => {
            return Err(LspError::Protocol(
                "incremental publishDiagnostics is not supported".into(),
            ));
        }
        Some(_) => {
            return Err(LspError::Protocol(
                "invalid publishDiagnostics.isIncremental".into(),
            ));
        }
    }
    let uri = params
        .get("uri")
        .and_then(JsonValue::as_str)
        .ok_or_else(|| LspError::Protocol("publishDiagnostics missing uri".into()))?
        .to_owned();
    let version = opt_i64(params, "version", "publishDiagnostics")?;
    let arr = params
        .get("diagnostics")
        .and_then(JsonValue::as_array)
        .ok_or_else(|| LspError::Protocol("publishDiagnostics missing diagnostics".into()))?;
    let mut diagnostics = Vec::with_capacity(arr.len());
    for item in arr {
        let range = parse_lsp_range(
            item.get("range")
                .ok_or_else(|| LspError::Protocol("diagnostic missing range".into()))?,
        )?;
        let full_range = match item.get("fullRange") {
            None | Some(JsonValue::Null) => None,
            Some(fr) => Some(parse_lsp_range(fr)?),
        };
        let severity = opt_u32(item, "severity", "diagnostic")?;
        if let Some(s) = severity
            && !(1..=4).contains(&s)
        {
            return Err(LspError::Protocol(format!(
                "invalid diagnostic.severity {s}"
            )));
        }
        let message = item
            .get("message")
            .and_then(JsonValue::as_str)
            .ok_or_else(|| LspError::Protocol("diagnostic missing message".into()))?
            .to_owned();
        let is_silent = match item.get("isSilent") {
            None | Some(JsonValue::Null) => None,
            Some(b) => Some(
                b.as_bool()
                    .ok_or_else(|| LspError::Protocol("invalid diagnostic.isSilent".into()))?,
            ),
        };
        let mut lean_tags = Vec::new();
        if let Some(tv) = item.get("leanTags")
            && !matches!(tv, JsonValue::Null)
        {
            for t in tv
                .as_array()
                .ok_or_else(|| LspError::Protocol("invalid leanTags".into()))?
            {
                let code = t
                    .as_u64()
                    .and_then(|v| u32::try_from(v).ok())
                    .ok_or_else(|| LspError::Protocol("invalid leanTags code".into()))?;
                lean_tags.push(code);
            }
        }
        diagnostics.push(RawLspDiagnostic {
            range,
            full_range,
            severity,
            message,
            is_silent,
            lean_tags,
        });
    }
    Ok(PublishDiagnosticsNotification {
        uri,
        version,
        diagnostics,
    })
}

pub fn parse_file_progress(params: &JsonValue) -> Result<FileProgressNotification, LspError> {
    let td = params
        .get("textDocument")
        .ok_or_else(|| LspError::Protocol("fileProgress missing textDocument".into()))?;
    let uri = td
        .get("uri")
        .and_then(JsonValue::as_str)
        .ok_or_else(|| LspError::Protocol("fileProgress missing uri".into()))?
        .to_owned();
    let version = opt_i64(td, "version", "fileProgress")?;
    let arr = params
        .get("processing")
        .and_then(JsonValue::as_array)
        .ok_or_else(|| LspError::Protocol("fileProgress missing processing".into()))?;
    let mut processing = Vec::with_capacity(arr.len());
    for item in arr {
        let range = parse_lsp_range(
            item.get("range")
                .ok_or_else(|| LspError::Protocol("fileProgress missing range".into()))?,
        )?;
        let kind = match opt_u32(item, "kind", "fileProgress")? {
            None | Some(1) => FileProgressKind::Processing,
            Some(2) => FileProgressKind::FatalError,
            Some(other) => {
                return Err(LspError::Protocol(format!(
                    "unknown fileProgress kind {other}"
                )));
            }
        };
        processing.push(FileProgressRange { range, kind });
    }
    Ok(FileProgressNotification {
        uri,
        version,
        processing,
    })
}

/// Recursively collects `(name, range)` pairs from a `textDocument/documentSymbol`
/// JSON result array (including nested `children`), bounded by `max_depth`
/// (clamped to [`crate::json::MAX_JSON_DEPTH`]) and [`MAX_DOCUMENT_SYMBOLS`].
pub fn parse_document_symbol_spans(
    result: &JsonValue,
    max_depth: usize,
) -> Result<Vec<(String, LspRange)>, LspError> {
    let clamped_depth = max_depth.min(crate::json::MAX_JSON_DEPTH);
    if matches!(result, JsonValue::Null) {
        return Ok(Vec::new());
    }
    let arr = result.as_array().ok_or_else(|| {
        LspError::Protocol("documentSymbol result must be an array or null".into())
    })?;
    let mut out = Vec::new();
    collect_document_symbols(arr, 1, clamped_depth, &mut out)?;
    Ok(out)
}

fn collect_document_symbols(
    items: &[JsonValue],
    depth: usize,
    max_depth: usize,
    out: &mut Vec<(String, LspRange)>,
) -> Result<(), LspError> {
    if depth > max_depth {
        return Err(LspError::Protocol(format!(
            "documentSymbol nesting depth exceeds limit {max_depth}"
        )));
    }
    for item in items {
        if out.len() >= MAX_DOCUMENT_SYMBOLS {
            return Err(LspError::Protocol(format!(
                "documentSymbol count exceeds limit {MAX_DOCUMENT_SYMBOLS}"
            )));
        }
        let name = item
            .get("name")
            .and_then(JsonValue::as_str)
            .ok_or_else(|| LspError::Protocol("documentSymbol missing name".into()))?
            .to_owned();
        let range = parse_lsp_range(
            item.get("range")
                .ok_or_else(|| LspError::Protocol("documentSymbol missing range".into()))?,
        )?;
        out.push((name, range));
        if let Some(children) = item.get("children")
            && !matches!(children, JsonValue::Null)
        {
            let child_arr = children.as_array().ok_or_else(|| {
                LspError::Protocol("documentSymbol children must be an array".into())
            })?;
            collect_document_symbols(child_arr, depth + 1, max_depth, out)?;
        }
    }
    Ok(())
}
