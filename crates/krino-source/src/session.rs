//! Interactive Lean language-server session orchestration, bounded blob and
//! notification transport, and `krino-job` integration.
//!
//! All data produced by `krino-source-worker` and `lean --server` is untrusted
//! elaboration output: files are read via `read_regular_file_bounded` without
//! following symlinks, verified by byte length and SHA-256 digest, and bounded
//! by frozen limits. Host execution runs in `ExecutionMode::HostSimulated` and
//! never emits proof-checking verdicts.

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fmt;
use std::fs;
use std::io::Write;
#[cfg(unix)]
use std::os::unix::fs::DirBuilderExt;
use std::path::{Path, PathBuf};

use krino_job::{
    BoundedReadError, ElabRequest, ElabRequestId, ElabRequestOutcome, ElabResponse,
    ElabResponseKind, ElabSessionConfig, ElabSessionError, ElabSessionNotice, ElabTransport,
    HostElabTransport, InteractiveElabSession, JobBackend, JobClock, JobId, JobLayer,
    MAX_ELAB_IN_FLIGHT_REQUESTS, SessionCloseReason, SessionId, TerminalState, Versions,
    read_regular_file_bounded,
};

use crate::json::{
    JsonError, JsonValue, MAX_LSP_FRAME_BYTES, parse_json_bytes, truncate_for_error,
    truncate_for_error_with_limit,
};
use crate::lsp::{
    FileProgressNotification, LspError, PublishDiagnosticsNotification,
    build_did_change_full_notification, build_did_open_notification, json_obj, parse_file_progress,
    parse_publish_diagnostics,
};
use crate::problem::{AssembledModule, ProblemError, ProblemSnapshot, assemble_problem};
use crate::sha256::{format_hex, sha256_bytes};
use crate::text::MAX_PROBLEM_BYTES;

/// Default per-request cancellation grace window (`2 s`).
pub const DEFAULT_REQUEST_CANCEL_GRACE_NS: u64 = 2_000_000_000;

/// Default cumulative session-wide hung-request restart cap (`3`).
pub const DEFAULT_MAX_RESTARTS: u32 = 3;

/// Maximum live files permitted inside one `blobs-inc-<job_id>/` directory.
pub const MAX_BLOB_FILES: usize = 128;

/// Maximum combined bytes permitted inside one `blobs-inc-<job_id>/` directory (`16 MiB`).
pub const MAX_BLOB_TOTAL_BYTES: u64 = 16 * 1024 * 1024;

/// Frozen upper bound on a single async notification file (`256 KiB`).
pub const MAX_NOTIFICATION_FILE_BYTES: usize = 256 * 1024;

const TRANSPORT_ERROR_PREVIEW_BYTES: usize = 256;

/// Maximum raw UTF-8 assembled virtual-module blob size (`MAX_PROBLEM_BYTES`
/// plus bounded header and unit-separator assembly overhead, `4.25 MiB`).
pub const MAX_ASSEMBLED_TEXT_BYTES: usize = MAX_PROBLEM_BYTES + 256 * 1024;

/// Monotonic source-version marker written atomically before `advance_versions`.
pub const LATEST_SOURCE_VERSION_FILE: &str = "latest-source-version.txt";

/// Typed errors returned by session orchestration and blob/protocol helpers.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SourceSessionError {
    Problem(ProblemError),
    Session(ElabSessionError),
    CgroupRequired(String),
    BlobLimitExceeded(String),
    InvalidRequestVersion {
        op: &'static str,
        requested: i64,
        current: u64,
    },
    Protocol(String),
    Io(String),
}

impl fmt::Display for SourceSessionError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Problem(err) => write!(f, "problem error: {err}"),
            Self::Session(err) => write!(f, "elab session error: {err}"),
            Self::CgroupRequired(msg) => write!(f, "cgroup v2 user scope required: {msg}"),
            Self::BlobLimitExceeded(msg) => write!(f, "blob directory limit exceeded: {msg}"),
            Self::InvalidRequestVersion {
                op,
                requested,
                current,
            } => write!(
                f,
                "invalid LSP version {requested} for '{op}' (current source version is {current})"
            ),
            Self::Protocol(msg) => write!(f, "worker protocol error: {msg}"),
            Self::Io(msg) => write!(f, "session I/O error: {msg}"),
        }
    }
}

impl std::error::Error for SourceSessionError {}
impl From<ProblemError> for SourceSessionError {
    fn from(err: ProblemError) -> Self {
        Self::Problem(err)
    }
}
impl From<ElabSessionError> for SourceSessionError {
    fn from(err: ElabSessionError) -> Self {
        Self::Session(err)
    }
}

/// Single-line descriptor carried over `ElabTransport` referencing a bounded,
/// digest-verified JSON file inside `blobs-inc-<job_id>/`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BlobDescriptor {
    pub kind: String,
    pub filename: String,
    pub byte_len: usize,
    pub sha256_hex: String,
}

impl BlobDescriptor {
    pub fn encode(&self) -> String {
        format!(
            "v1:{}:{}:{}:{}",
            self.kind, self.filename, self.byte_len, self.sha256_hex
        )
    }

    pub fn decode(raw: &str) -> Result<Self, SourceSessionError> {
        let mut parts = raw.split(':');
        let (ver, kind, filename, len_s, sha) = (
            parts.next().unwrap_or(""),
            parts.next().unwrap_or(""),
            parts.next().unwrap_or(""),
            parts.next().unwrap_or(""),
            parts.next().unwrap_or(""),
        );
        let safe_raw = truncate_for_error(raw);
        if ver != "v1"
            || parts.next().is_some()
            || !matches!(kind, "req" | "src" | "resp")
            || !is_safe_flat_name(filename)
        {
            return Err(SourceSessionError::Protocol(format!(
                "malformed blob descriptor '{safe_raw}'"
            )));
        }
        let byte_len: usize = len_s.parse().map_err(|_| {
            SourceSessionError::Protocol(format!("invalid byte_len in '{safe_raw}'"))
        })?;
        if sha.len() != 64 || !sha.bytes().all(|b| b.is_ascii_hexdigit()) {
            return Err(SourceSessionError::Protocol(format!(
                "invalid sha256 in '{safe_raw}'"
            )));
        }
        Ok(Self {
            kind: kind.to_owned(),
            filename: filename.to_owned(),
            byte_len,
            sha256_hex: sha.to_ascii_lowercase(),
        })
    }
}

fn is_safe_flat_name(name: &str) -> bool {
    !name.is_empty()
        && name.len() <= 128
        && !name.starts_with('.')
        && name
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'-' | b'_' | b'.'))
}

pub fn write_file_atomic(dir: &Path, name: &str, bytes: &[u8]) -> Result<(), SourceSessionError> {
    if !is_safe_flat_name(name) {
        return Err(SourceSessionError::Protocol(format!(
            "unsafe filename '{}'",
            truncate_for_error(name)
        )));
    }
    let tmp = dir.join(format!("{name}.tmp"));
    let final_path = dir.join(name);
    let _ = fs::remove_file(&tmp);
    let mut f = fs::OpenOptions::new()
        .write(true)
        .create_new(true)
        .open(&tmp)
        .map_err(|e| SourceSessionError::Io(format!("create '{}': {e}", tmp.display())))?;
    if let Err(e) = f.write_all(bytes).and_then(|()| f.flush()) {
        drop(f);
        let _ = fs::remove_file(&tmp);
        return Err(SourceSessionError::Io(format!(
            "write '{}': {e}",
            tmp.display()
        )));
    }
    drop(f);
    fs::rename(&tmp, &final_path).map_err(|e| {
        let _ = fs::remove_file(&tmp);
        SourceSessionError::Io(format!("rename '{}': {e}", final_path.display()))
    })
}

/// Writes a bounded response JSON blob and returns its verified [`BlobDescriptor`].
pub fn write_response_blob(
    dir: &Path,
    req_id: u64,
    body: &JsonValue,
) -> Result<BlobDescriptor, SourceSessionError> {
    let raw = body.to_json_string();
    let bytes = raw.as_bytes();
    if bytes.len() > MAX_LSP_FRAME_BYTES {
        return Err(SourceSessionError::BlobLimitExceeded(format!(
            "response blob size {} exceeds MAX_LSP_FRAME_BYTES",
            bytes.len()
        )));
    }
    let filename = format!("resp-blob-{req_id}.json");
    write_file_atomic(dir, &filename, bytes)?;
    Ok(BlobDescriptor {
        kind: "resp".to_owned(),
        filename,
        byte_len: bytes.len(),
        sha256_hex: format_hex(&sha256_bytes(bytes)),
    })
}

/// Reads and SHA-256-verifies raw bytes of a bounded blob from `dir` without
/// following symlinks.
pub fn read_verified_raw_bytes(
    dir: &Path,
    desc: &BlobDescriptor,
    max_bytes: usize,
) -> Result<Vec<u8>, SourceSessionError> {
    let safe_name = truncate_for_error(&desc.filename);
    if desc.byte_len > max_bytes {
        return Err(SourceSessionError::BlobLimitExceeded(format!(
            "blob '{safe_name}' length {} exceeds {max_bytes}",
            desc.byte_len
        )));
    }
    let bytes = match read_regular_file_bounded(&dir.join(&desc.filename), max_bytes) {
        Ok(Some(b)) => b,
        Ok(None) => {
            return Err(SourceSessionError::Protocol(format!(
                "missing blob '{safe_name}'"
            )));
        }
        Err(BoundedReadError::TooLarge { max_bytes }) => {
            return Err(SourceSessionError::BlobLimitExceeded(format!(
                "blob '{safe_name}' exceeds limit {max_bytes}"
            )));
        }
        Err(err) => {
            return Err(SourceSessionError::Protocol(format!(
                "rejected blob '{safe_name}': {err}"
            )));
        }
    };
    if bytes.len() != desc.byte_len {
        return Err(SourceSessionError::Protocol(format!(
            "blob '{safe_name}' length mismatch: expected {}, got {}",
            desc.byte_len,
            bytes.len()
        )));
    }
    let actual_hex = format_hex(&sha256_bytes(&bytes));
    if actual_hex != desc.sha256_hex {
        return Err(SourceSessionError::Protocol(format!(
            "blob '{safe_name}' sha256 mismatch: expected {}, got {actual_hex}",
            desc.sha256_hex
        )));
    }
    Ok(bytes)
}

/// Reads and SHA-256-verifies a bounded JSON blob from `dir` without following symlinks.
pub fn read_verified_blob(
    dir: &Path,
    desc: &BlobDescriptor,
    max_bytes: usize,
) -> Result<JsonValue, SourceSessionError> {
    let bytes = read_verified_raw_bytes(dir, desc, max_bytes)?;
    parse_json_bytes(&bytes).map_err(|e: JsonError| SourceSessionError::Protocol(e.to_string()))
}

/// Manages one private `0o700` sibling `blobs-inc-<job_id>/` directory per worker
/// incarnation, enforcing [`MAX_BLOB_FILES`] and [`MAX_BLOB_TOTAL_BYTES`].
#[derive(Debug)]
pub struct BlobIncarnationDir {
    root: PathBuf,
    active: Option<(JobId, PathBuf)>,
    cleanup_errors: Vec<(JobId, String)>,
}

impl BlobIncarnationDir {
    pub fn new(session_root: PathBuf) -> Self {
        Self {
            root: session_root,
            active: None,
            cleanup_errors: Vec::new(),
        }
    }

    pub fn dir_for(session_root: &Path, job: JobId) -> PathBuf {
        session_root.join(format!("blobs-inc-{}", job.get()))
    }

    pub fn active_dir(&self) -> Option<&Path> {
        self.active.as_ref().map(|(_, p)| p.as_path())
    }

    pub fn cleanup_errors(&self) -> &[(JobId, String)] {
        &self.cleanup_errors
    }

    pub fn prepare(&mut self, job: JobId) -> Result<PathBuf, SourceSessionError> {
        let dir = Self::dir_for(&self.root, job);
        let mut builder = fs::DirBuilder::new();
        #[cfg(unix)]
        builder.mode(0o700);
        match builder.create(&dir) {
            Ok(()) => {}
            Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => {
                return Err(SourceSessionError::Protocol(format!(
                    "blobs dir '{}' already exists",
                    dir.display()
                )));
            }
            Err(e) => {
                return Err(SourceSessionError::Io(format!(
                    "create '{}': {e}",
                    dir.display()
                )));
            }
        }
        self.active = Some((job, dir.clone()));
        Ok(dir)
    }

    pub fn finish(&mut self, job: JobId) {
        let dir = Self::dir_for(&self.root, job);
        if let Err(err) = fs::remove_dir_all(&dir)
            && err.kind() != std::io::ErrorKind::NotFound
        {
            self.cleanup_errors
                .push((job, format!("remove '{}': {err}", dir.display())));
        }
        if self.active.as_ref().is_some_and(|(j, _)| *j == job) {
            self.active = None;
        }
    }

    pub fn measure_usage(&self) -> Result<(usize, u64), SourceSessionError> {
        let dir = self
            .active_dir()
            .ok_or_else(|| SourceSessionError::Protocol("no active blobs dir".into()))?;
        let (mut count, mut total) = (0usize, 0u64);
        for entry in fs::read_dir(dir).map_err(|e| SourceSessionError::Io(e.to_string()))? {
            let entry = entry.map_err(|e| SourceSessionError::Io(e.to_string()))?;
            let meta = match fs::symlink_metadata(entry.path()) {
                Ok(m) => m,
                Err(e) if e.kind() == std::io::ErrorKind::NotFound => continue,
                Err(e) => return Err(SourceSessionError::Io(e.to_string())),
            };
            count += 1;
            total = total.saturating_add(meta.len());
        }
        Ok((count, total))
    }

    fn check_blob_capacity(&self, next_bytes: usize) -> Result<&Path, SourceSessionError> {
        let dir = self
            .active_dir()
            .ok_or_else(|| SourceSessionError::Protocol("no active blobs dir".into()))?;
        let (files, total_bytes) = self.measure_usage()?;
        if files + 1 > MAX_BLOB_FILES {
            return Err(SourceSessionError::BlobLimitExceeded(format!(
                "blob file count {} exceeds MAX_BLOB_FILES ({MAX_BLOB_FILES})",
                files + 1
            )));
        }
        let new_total = total_bytes.saturating_add(next_bytes as u64);
        if new_total > MAX_BLOB_TOTAL_BYTES {
            return Err(SourceSessionError::BlobLimitExceeded(format!(
                "blob total bytes {new_total} exceeds MAX_BLOB_TOTAL_BYTES ({MAX_BLOB_TOTAL_BYTES})"
            )));
        }
        Ok(dir)
    }

    pub fn write_latest_source_version(&self, version: u64) -> Result<(), SourceSessionError> {
        let dir = self
            .active_dir()
            .ok_or_else(|| SourceSessionError::Protocol("no active blobs dir".into()))?;
        write_file_atomic(
            dir,
            LATEST_SOURCE_VERSION_FILE,
            format!("{version}\n").as_bytes(),
        )
    }

    /// Writes a raw UTF-8 assembled source blob (`src-blob-<seq>.txt`) outside
    /// JSON string limits so full problems up to [`MAX_ASSEMBLED_TEXT_BYTES`]
    /// transfer cleanly with length and SHA-256 verification.
    pub fn write_source_blob_named(
        &self,
        seq: u64,
        source_utf8: &str,
    ) -> Result<BlobDescriptor, SourceSessionError> {
        let bytes = source_utf8.as_bytes();
        if bytes.len() > MAX_ASSEMBLED_TEXT_BYTES {
            return Err(SourceSessionError::BlobLimitExceeded(format!(
                "source blob size {} exceeds MAX_ASSEMBLED_TEXT_BYTES ({MAX_ASSEMBLED_TEXT_BYTES})",
                bytes.len()
            )));
        }
        let dir = self.check_blob_capacity(bytes.len())?;
        let filename = format!("src-blob-{seq}.txt");
        write_file_atomic(dir, &filename, bytes)?;
        Ok(BlobDescriptor {
            kind: "src".to_owned(),
            filename,
            byte_len: bytes.len(),
            sha256_hex: format_hex(&sha256_bytes(bytes)),
        })
    }

    pub fn write_request_blob_named(
        &self,
        seq: u64,
        payload_json: &JsonValue,
    ) -> Result<BlobDescriptor, SourceSessionError> {
        let raw = payload_json.to_json_string();
        let bytes = raw.as_bytes();
        if bytes.len() > MAX_LSP_FRAME_BYTES {
            return Err(SourceSessionError::BlobLimitExceeded(format!(
                "request blob size {} exceeds MAX_LSP_FRAME_BYTES",
                bytes.len()
            )));
        }
        let dir = self.check_blob_capacity(bytes.len())?;
        let filename = format!("req-blob-{seq}.json");
        write_file_atomic(dir, &filename, bytes)?;
        Ok(BlobDescriptor {
            kind: "req".to_owned(),
            filename,
            byte_len: bytes.len(),
            sha256_hex: format_hex(&sha256_bytes(bytes)),
        })
    }

    pub fn remove_blob_file(&self, filename: &str) {
        if let Some(dir) = self.active_dir()
            && is_safe_flat_name(filename)
        {
            let _ = fs::remove_file(dir.join(filename));
        }
    }

    /// Drains ready notification files into `sink` one at a time so notifications
    /// already decoded before a corrupt or rejected file are preserved.
    pub fn poll_notifications_into(
        &self,
        sink: &mut VecDeque<ServerNotification>,
    ) -> Result<(), SourceSessionError> {
        let Some(dir) = self.active_dir() else {
            return Ok(());
        };
        let mut files = Vec::new();
        let mut scanned = 0usize;
        for entry in fs::read_dir(dir).map_err(|e| SourceSessionError::Io(e.to_string()))? {
            scanned += 1;
            if scanned > MAX_BLOB_FILES * 2 {
                return Err(SourceSessionError::BlobLimitExceeded(
                    "notification scan ceiling exceeded".into(),
                ));
            }
            let entry = entry.map_err(|e| SourceSessionError::Io(e.to_string()))?;
            let name = entry.file_name().to_string_lossy().into_owned();
            if name.starts_with("notif-") && name.ends_with(".json") {
                files.push((name, entry.path()));
            }
        }
        files.sort_by(|a, b| a.0.cmp(&b.0));

        for (name, path) in files {
            let safe_name = truncate_for_error(&name);
            let read_res = read_regular_file_bounded(&path, MAX_NOTIFICATION_FILE_BYTES);
            let _ = fs::remove_file(&path);
            match read_res {
                Ok(None) => {}
                Err(BoundedReadError::TooLarge { max_bytes }) => {
                    sink.push_back(ServerNotification::Overflowed {
                        method: safe_name,
                        version: None,
                        bytes: max_bytes.saturating_add(1),
                    });
                }
                Err(err) => {
                    return Err(SourceSessionError::Protocol(format!(
                        "notification '{safe_name}' rejected: {err}"
                    )));
                }
                Ok(Some(bytes)) => {
                    let val = parse_json_bytes(&bytes)
                        .map_err(|e| SourceSessionError::Protocol(e.to_string()))?;
                    if val.get("overflow").and_then(JsonValue::as_bool) == Some(true) {
                        let raw_method = val
                            .get("method")
                            .and_then(JsonValue::as_str)
                            .unwrap_or("unknown");
                        let method = match raw_method {
                            "textDocument/publishDiagnostics"
                            | "$/lean/fileProgress"
                            | "lsp_frame_limit" => raw_method.to_owned(),
                            other => truncate_for_error(other),
                        };
                        let version = val.get("version").and_then(JsonValue::as_i64);
                        let sz = val
                            .get("bytes")
                            .and_then(JsonValue::as_u64)
                            .and_then(|v| usize::try_from(v).ok())
                            .unwrap_or(0);
                        sink.push_back(ServerNotification::Overflowed {
                            method,
                            version,
                            bytes: sz,
                        });
                        continue;
                    }
                    let method =
                        val.get("method")
                            .and_then(JsonValue::as_str)
                            .ok_or_else(|| {
                                SourceSessionError::Protocol("notification missing method".into())
                            })?;
                    let params = val.get("params").ok_or_else(|| {
                        SourceSessionError::Protocol("notification missing params".into())
                    })?;
                    match method {
                        "textDocument/publishDiagnostics" => {
                            sink.push_back(ServerNotification::Diagnostics(
                                parse_publish_diagnostics(params).map_err(|e: LspError| {
                                    SourceSessionError::Protocol(e.to_string())
                                })?,
                            ))
                        }
                        "$/lean/fileProgress" => sink.push_back(ServerNotification::Progress(
                            parse_file_progress(params).map_err(|e: LspError| {
                                SourceSessionError::Protocol(e.to_string())
                            })?,
                        )),
                        other => {
                            return Err(SourceSessionError::Protocol(format!(
                                "unknown notification '{}'",
                                truncate_for_error(other)
                            )));
                        }
                    }
                }
            }
        }
        Ok(())
    }

    pub fn poll_notifications(&self) -> Result<Vec<ServerNotification>, SourceSessionError> {
        let mut sink = VecDeque::new();
        self.poll_notifications_into(&mut sink)?;
        Ok(sink.into_iter().collect())
    }
}

impl Drop for BlobIncarnationDir {
    fn drop(&mut self) {
        if let Some((job, _)) = self.active.take() {
            self.finish(job);
        }
    }
}

/// Async notification delivered out-of-band by `krino-source-worker`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ServerNotification {
    Diagnostics(PublishDiagnosticsNotification),
    Progress(FileProgressNotification),
    Overflowed {
        method: String,
        version: Option<i64>,
        bytes: usize,
    },
}

#[derive(Clone, Debug)]
pub struct EditSubmission {
    pub request_id: ElabRequestId,
    pub source_version: u64,
    pub assembled: AssembledModule,
}

fn json_escaped_str_len(s: &str) -> usize {
    let mut len = 2usize;
    for ch in s.chars() {
        len = len.saturating_add(match ch {
            '"' | '\\' | '\x08' | '\x0c' | '\n' | '\r' | '\t' => 2,
            c if (c as u32) < 0x20 => 6,
            c => c.len_utf8(),
        });
    }
    len
}

/// Computes the maximum serialized JSON byte length of a `didOpen` or
/// `didChange` notification carrying `text` without allocating the full frame.
pub fn estimated_sync_lsp_frame_len(uri: &str, lsp_version: u64, text: &str) -> usize {
    let ver = i64::try_from(lsp_version).unwrap_or(i64::MAX);
    let open_empty = build_did_open_notification(uri, ver, "")
        .to_json_string()
        .len();
    let change_empty = build_did_change_full_notification(uri, ver, "")
        .to_json_string()
        .len();
    let envelope = open_empty.max(change_empty);
    envelope.saturating_add(json_escaped_str_len(text).saturating_sub(2))
}

#[derive(Clone, Debug, PartialEq)]
pub struct SettledSourceResponse {
    pub request_id: ElabRequestId,
    pub outcome: ElabRequestOutcome,
    /// Verified worker response JSON body. Always `Some(_)` when `outcome` is
    /// [`ElabRequestOutcome::Completed`], even if the worker exited immediately
    /// after delivering the response. Note that `Completed` carries Lean's
    /// JSON-RPC reply verbatim, so callers must inspect [`Self::server_rpc_error`]
    /// (for example when `lean --worker` crashes while `lean --server` survives).
    pub body: Option<JsonValue>,
}

impl SettledSourceResponse {
    /// Returns the non-null JSON-RPC `error` payload carried inside `body`, if any.
    pub fn server_rpc_error(&self) -> Option<&JsonValue> {
        self.body
            .as_ref()
            .and_then(|b| b.get("error"))
            .filter(|v| !matches!(v, JsonValue::Null))
    }

    /// Returns `true` only when `outcome` is `Completed` and `body["error"]` is `null`.
    pub fn is_completed_ok(&self) -> bool {
        matches!(self.outcome, ElabRequestOutcome::Completed { .. })
            && self
                .body
                .as_ref()
                .and_then(|b| b.get("error"))
                .is_some_and(|v| matches!(v, JsonValue::Null))
    }
}

/// Transport pairing [`HostElabTransport`] (`inc-<job>/`) with
/// [`BlobIncarnationDir`] (`blobs-inc-<job>/`) so incarnation lifecycle,
/// response blob verification, and per-request cleanup stay in lockstep.
#[derive(Debug)]
pub struct SourceElabTransport {
    inner: HostElabTransport,
    blobs: BlobIncarnationDir,
    latest_source_version: u64,
    in_flight_ids: BTreeSet<ElabRequestId>,
    pending_req_blobs: BTreeMap<ElabRequestId, Vec<String>>,
    verified_resp_bodies: BTreeMap<ElabRequestId, JsonValue>,
    buffered_notifications: VecDeque<ServerNotification>,
    sticky_notification_error: Option<SourceSessionError>,
}

impl SourceElabTransport {
    pub fn new(label: &str) -> Result<Self, SourceSessionError> {
        let inner =
            HostElabTransport::new(label).map_err(|e| SourceSessionError::Io(e.to_string()))?;
        let blobs = BlobIncarnationDir::new(inner.root().to_path_buf());
        Ok(Self {
            inner,
            blobs,
            latest_source_version: 0,
            in_flight_ids: BTreeSet::new(),
            pending_req_blobs: BTreeMap::new(),
            verified_resp_bodies: BTreeMap::new(),
            buffered_notifications: VecDeque::new(),
            sticky_notification_error: None,
        })
    }

    pub fn drain_buffered_notifications(&mut self) -> Vec<ServerNotification> {
        self.buffered_notifications.drain(..).collect()
    }

    /// Polls ready notifications into the internal queue and latches any
    /// protocol or limit error so subsequent polls keep reporting it.
    pub fn poll_notifications_latched(&mut self) -> Result<(), SourceSessionError> {
        if let Some(err) = &self.sticky_notification_error {
            return Err(err.clone());
        }
        if let Err(err) = self
            .blobs
            .poll_notifications_into(&mut self.buffered_notifications)
        {
            self.sticky_notification_error = Some(err.clone());
            return Err(err);
        }
        Ok(())
    }

    pub fn sticky_notification_error(&self) -> Option<&SourceSessionError> {
        self.sticky_notification_error.as_ref()
    }

    pub fn verified_resp_body_count(&self) -> usize {
        self.verified_resp_bodies.len()
    }

    pub fn root(&self) -> &Path {
        self.inner.root()
    }

    pub fn blobs(&self) -> &BlobIncarnationDir {
        &self.blobs
    }

    pub fn cleanup_all(&mut self) -> Vec<String> {
        let mut errs: Vec<String> = self
            .blobs
            .cleanup_errors()
            .iter()
            .map(|(job, msg)| format!("incarnation {job}: {msg}"))
            .collect();
        for (job, msg) in self.inner.incarnation_cleanup_errors() {
            errs.push(format!("incarnation {job} session dir: {msg}"));
        }
        if let Err(err) = self.inner.cleanup() {
            errs.push(format!("transport root cleanup: {err}"));
        }
        errs
    }
}

impl ElabTransport for SourceElabTransport {
    fn begin_incarnation(&mut self, job: JobId) -> Result<(), String> {
        self.inner.begin_incarnation(job)?;
        if let Err(err) = self.blobs.prepare(job) {
            self.inner.finish_incarnation(job);
            return Err(err.to_string());
        }
        if let Err(err) = self
            .blobs
            .write_latest_source_version(self.latest_source_version)
        {
            self.blobs.finish(job);
            self.inner.finish_incarnation(job);
            return Err(err.to_string());
        }
        Ok(())
    }

    fn finish_incarnation(&mut self, job: JobId) {
        if self.sticky_notification_error.is_none()
            && let Err(err) = self
                .blobs
                .poll_notifications_into(&mut self.buffered_notifications)
        {
            self.sticky_notification_error = Some(err);
        }
        self.in_flight_ids.clear();
        self.pending_req_blobs.clear();
        self.blobs.finish(job);
        self.inner.finish_incarnation(job);
    }

    fn send_request(&mut self, req: &ElabRequest) -> Result<(), String> {
        self.inner.send_request(req)?;
        self.in_flight_ids.insert(req.id);
        Ok(())
    }

    fn send_cancel(&mut self, id: ElabRequestId) -> Result<(), String> {
        self.inner.send_cancel(id)
    }

    fn send_graceful_shutdown(&mut self) -> Result<(), String> {
        self.inner.send_graceful_shutdown()
    }

    fn cleanup_request_files(&mut self, id: ElabRequestId) {
        self.inner.cleanup_request_files(id);
        self.in_flight_ids.remove(&id);
        if let Some(fnames) = self.pending_req_blobs.remove(&id) {
            for fname in fnames {
                self.blobs.remove_blob_file(&fname);
            }
        }
        self.blobs
            .remove_blob_file(&format!("resp-blob-{}.json", id.get()));
    }

    fn poll_responses(&mut self) -> Result<Vec<ElabResponse>, String> {
        let mut responses = self
            .inner
            .poll_responses()
            .map_err(|e| truncate_for_error_with_limit(&e, TRANSPORT_ERROR_PREVIEW_BYTES))?;
        for resp in &mut responses {
            match &mut resp.kind {
                ElabResponseKind::ProtocolError(msg) => {
                    *msg = truncate_for_error_with_limit(msg, TRANSPORT_ERROR_PREVIEW_BYTES);
                }
                ElabResponseKind::Ok { payload, .. } => {
                    if !self.in_flight_ids.contains(&resp.id) {
                        resp.kind = ElabResponseKind::ProtocolError(format!(
                            "unexpected response id {}",
                            resp.id
                        ));
                        continue;
                    }
                    match BlobDescriptor::decode(payload) {
                        Ok(desc) => {
                            if desc.kind != "resp" {
                                resp.kind = ElabResponseKind::ProtocolError(format!(
                                    "response blob has unexpected kind '{}'",
                                    truncate_for_error(&desc.kind)
                                ));
                                continue;
                            }
                            let expected_name = format!("resp-blob-{}.json", resp.id.get());
                            if desc.filename != expected_name {
                                resp.kind = ElabResponseKind::ProtocolError(format!(
                                    "response blob filename '{}' does not match expected '{expected_name}'",
                                    truncate_for_error(&desc.filename)
                                ));
                                continue;
                            }
                            let Some(dir) = self.blobs.active_dir() else {
                                resp.kind =
                                    ElabResponseKind::ProtocolError("no active blobs dir".into());
                                continue;
                            };
                            let verified = read_verified_blob(dir, &desc, MAX_LSP_FRAME_BYTES);
                            self.blobs.remove_blob_file(&desc.filename);
                            match verified {
                                Ok(val) => {
                                    self.verified_resp_bodies.insert(resp.id, val);
                                }
                                Err(err) => {
                                    resp.kind = ElabResponseKind::ProtocolError(err.to_string());
                                }
                            }
                        }
                        Err(err) => {
                            resp.kind = ElabResponseKind::ProtocolError(err.to_string());
                        }
                    }
                }
                ElabResponseKind::Cancelled => {}
            }
        }
        Ok(responses)
    }
}

/// Interactive source elaboration controller over a caller-owned [`JobLayer`].
///
/// Does not expose a bare version-advance entry point: [`Self::apply_source_edit`]
/// validates the JSON-escaped LSP frame size, writes the source and request
/// blobs, atomically updates `latest-source-version.txt`, advances versions,
/// and submits the request.
pub struct SourceElabSession {
    elab: InteractiveElabSession<SourceElabTransport>,
    document_uri: String,
    source_version: u64,
    next_blob_seq: u64,
    tracked_requests: Vec<ElabRequestId>,
    notifications: VecDeque<ServerNotification>,
    settled: VecDeque<SettledSourceResponse>,
    user_closed: bool,
}

impl SourceElabSession {
    pub fn open<B: JobBackend, C: JobClock>(
        layer: &mut JobLayer<B, C>,
        user_session: SessionId,
        document_uri: String,
        config: ElabSessionConfig,
        transport: SourceElabTransport,
    ) -> Result<Self, SourceSessionError> {
        let elab = InteractiveElabSession::open(
            layer,
            user_session,
            Versions::new(0, 1, 1),
            config,
            transport,
        )?;
        Ok(Self {
            elab,
            document_uri,
            source_version: 0,
            next_blob_seq: 1,
            tracked_requests: Vec::new(),
            notifications: VecDeque::new(),
            settled: VecDeque::new(),
            user_closed: false,
        })
    }

    /// Pre-checks the JSON-escaped LSP frame size, writes the raw UTF-8 source
    /// blob and request JSON descriptor, atomically writes
    /// `latest-source-version.txt`, advances `source` version, and submits a
    /// `sync` request. Failures before `advance_versions` succeeds roll back
    /// written files and the version marker; if `submit_request` fails after
    /// `advance_versions` succeeded, only the written blobs are removed while
    /// the advanced version remains aligned with `InteractiveElabSession`.
    pub fn apply_source_edit<B: JobBackend, C: JobClock>(
        &mut self,
        layer: &mut JobLayer<B, C>,
        problem: &ProblemSnapshot,
    ) -> Result<EditSubmission, SourceSessionError> {
        if !self.user_closed
            && let Some(err) = self.elab.transport().sticky_notification_error()
        {
            return Err(err.clone());
        }
        if let Some(reason) = self.elab.close_reason() {
            return Err(SourceSessionError::Session(ElabSessionError::Closed(
                reason,
            )));
        }
        if self.elab.in_flight_count() >= MAX_ELAB_IN_FLIGHT_REQUESTS {
            return Err(SourceSessionError::Session(
                ElabSessionError::InFlightLimitReached {
                    limit: MAX_ELAB_IN_FLIGHT_REQUESTS,
                },
            ));
        }
        let assembled = assemble_problem(problem)?;
        let prev_version = self.source_version;
        let new_version = prev_version + 1;
        let frame_len =
            estimated_sync_lsp_frame_len(&self.document_uri, new_version, assembled.text());
        if frame_len > MAX_LSP_FRAME_BYTES {
            return Err(SourceSessionError::BlobLimitExceeded(format!(
                "JSON-escaped LSP frame size {frame_len} exceeds MAX_LSP_FRAME_BYTES ({MAX_LSP_FRAME_BYTES})"
            )));
        }
        let blob_seq = self.next_blob_seq;

        let src_desc = self
            .elab
            .transport()
            .blobs
            .write_source_blob_named(blob_seq, assembled.text())?;
        let body = json_obj(vec![
            ("op", JsonValue::String("sync".to_owned())),
            ("lsp_version", JsonValue::uint(new_version)),
            ("uri", JsonValue::String(self.document_uri.clone())),
            ("text_blob", JsonValue::String(src_desc.encode())),
        ]);
        let req_desc = match self
            .elab
            .transport()
            .blobs
            .write_request_blob_named(blob_seq, &body)
        {
            Ok(desc) => desc,
            Err(err) => {
                self.elab
                    .transport()
                    .blobs
                    .remove_blob_file(&src_desc.filename);
                return Err(err);
            }
        };
        if let Err(err) = self
            .elab
            .transport()
            .blobs
            .write_latest_source_version(new_version)
        {
            self.elab
                .transport()
                .blobs
                .remove_blob_file(&req_desc.filename);
            self.elab
                .transport()
                .blobs
                .remove_blob_file(&src_desc.filename);
            return Err(err);
        }
        self.elab.transport_mut().latest_source_version = new_version;

        let mut vers = self.elab.versions();
        vers.source = new_version;
        if let Err(err) = self.elab.advance_versions(layer, vers) {
            self.elab.transport_mut().latest_source_version = prev_version;
            let _ = self
                .elab
                .transport()
                .blobs
                .write_latest_source_version(prev_version);
            self.elab
                .transport()
                .blobs
                .remove_blob_file(&req_desc.filename);
            self.elab
                .transport()
                .blobs
                .remove_blob_file(&src_desc.filename);
            return Err(err.into());
        }
        self.source_version = new_version;
        let req_id = match self.elab.submit_request(layer, req_desc.encode()) {
            Ok(id) => id,
            Err(err) => {
                self.elab
                    .transport()
                    .blobs
                    .remove_blob_file(&req_desc.filename);
                self.elab
                    .transport()
                    .blobs
                    .remove_blob_file(&src_desc.filename);
                return Err(err.into());
            }
        };
        self.elab
            .transport_mut()
            .pending_req_blobs
            .insert(req_id, vec![req_desc.filename, src_desc.filename]);
        self.tracked_requests.push(req_id);
        self.next_blob_seq += 1;
        Ok(EditSubmission {
            request_id: req_id,
            source_version: new_version,
            assembled,
        })
    }

    /// Submits a read-only `textDocument/waitForDiagnostics` request for a
    /// specific `lsp_version` in `1..=current` without modifying or advancing
    /// the source version.
    pub fn request_wait_diagnostics<B: JobBackend, C: JobClock>(
        &mut self,
        layer: &mut JobLayer<B, C>,
        lsp_version: i64,
    ) -> Result<ElabRequestId, SourceSessionError> {
        let current_i64 = i64::try_from(self.source_version).map_err(|_| {
            SourceSessionError::Protocol("source version exceeds i64::MAX".to_owned())
        })?;
        if self.source_version == 0 || lsp_version < 1 || lsp_version > current_i64 {
            return Err(SourceSessionError::InvalidRequestVersion {
                op: "wait_diagnostics",
                requested: lsp_version,
                current: self.source_version,
            });
        }
        self.submit_readonly_op(layer, "wait_diagnostics", lsp_version)
    }

    /// Submits a read-only `textDocument/documentSymbol` request tagged with
    /// `lsp_version` (which must equal the session's current `source_version`
    /// because LSP `documentSymbol` carries no document version on the wire).
    pub fn request_document_symbols<B: JobBackend, C: JobClock>(
        &mut self,
        layer: &mut JobLayer<B, C>,
        lsp_version: i64,
    ) -> Result<ElabRequestId, SourceSessionError> {
        let current_i64 = i64::try_from(self.source_version).map_err(|_| {
            SourceSessionError::Protocol("source version exceeds i64::MAX".to_owned())
        })?;
        if self.source_version == 0 || lsp_version != current_i64 {
            return Err(SourceSessionError::InvalidRequestVersion {
                op: "document_symbols",
                requested: lsp_version,
                current: self.source_version,
            });
        }
        self.submit_readonly_op(layer, "document_symbols", lsp_version)
    }

    fn submit_readonly_op<B: JobBackend, C: JobClock>(
        &mut self,
        layer: &mut JobLayer<B, C>,
        op: &str,
        lsp_version: i64,
    ) -> Result<ElabRequestId, SourceSessionError> {
        if !self.user_closed
            && let Some(err) = self.elab.transport().sticky_notification_error()
        {
            return Err(err.clone());
        }
        if let Some(reason) = self.elab.close_reason() {
            return Err(SourceSessionError::Session(ElabSessionError::Closed(
                reason,
            )));
        }
        if self.elab.in_flight_count() >= MAX_ELAB_IN_FLIGHT_REQUESTS {
            return Err(SourceSessionError::Session(
                ElabSessionError::InFlightLimitReached {
                    limit: MAX_ELAB_IN_FLIGHT_REQUESTS,
                },
            ));
        }
        let blob_seq = self.next_blob_seq;
        let body = json_obj(vec![
            ("op", JsonValue::String(op.to_owned())),
            ("lsp_version", JsonValue::int(lsp_version)),
            ("uri", JsonValue::String(self.document_uri.clone())),
        ]);
        let desc = self
            .elab
            .transport()
            .blobs
            .write_request_blob_named(blob_seq, &body)?;
        let req_id = match self.elab.submit_request(layer, desc.encode()) {
            Ok(id) => id,
            Err(err) => {
                self.elab.transport().blobs.remove_blob_file(&desc.filename);
                return Err(err.into());
            }
        };
        self.elab
            .transport_mut()
            .pending_req_blobs
            .insert(req_id, vec![desc.filename]);
        self.tracked_requests.push(req_id);
        self.next_blob_seq += 1;
        Ok(req_id)
    }

    /// Explicitly cancels an active request on behalf of the user WITHOUT
    /// advancing `latest-source-version.txt`.
    pub fn cancel_request<B: JobBackend, C: JobClock>(
        &mut self,
        layer: &mut JobLayer<B, C>,
        id: ElabRequestId,
    ) -> Result<(), SourceSessionError> {
        if !self.user_closed
            && let Some(err) = self.elab.transport().sticky_notification_error()
        {
            return Err(err.clone());
        }
        self.elab.cancel_request(layer, id)?;
        Ok(())
    }

    /// Polls responses, deadlines, and bounded async notifications from the active worker.
    ///
    /// Once a notification protocol or limit error occurs (including during
    /// `finish_incarnation`), already-decoded notifications remain queued for
    /// [`Self::drain_notifications`]. Subsequent `poll` calls continue driving
    /// the underlying [`JobLayer`] (so budgets, cancel deadlines, and pending
    /// settlements still progress), returning a session-layer error first if
    /// `InteractiveElabSession::poll` fails and otherwise returning the latched
    /// notification error until [`Self::close`] is called.
    pub fn poll<B: JobBackend, C: JobClock>(
        &mut self,
        layer: &mut JobLayer<B, C>,
    ) -> Result<(), SourceSessionError> {
        let pre_err = if self.user_closed {
            None
        } else {
            let err = self.elab.transport_mut().poll_notifications_latched().err();
            let drained = self.elab.transport_mut().drain_buffered_notifications();
            self.notifications.extend(drained);
            err
        };

        let _ = layer.poll_backend();
        layer.tick_clock();
        let elab_res = self.elab.poll(layer);

        let post_err = if self.user_closed {
            None
        } else {
            self.elab.transport_mut().poll_notifications_latched().err()
        };
        let buffered = self.elab.transport_mut().drain_buffered_notifications();
        self.notifications.extend(buffered);

        let mut remaining = Vec::with_capacity(self.tracked_requests.len());
        for req_id in self.tracked_requests.drain(..) {
            if let Some(outcome) = self.elab.take_request_outcome(req_id) {
                let raw_body = self
                    .elab
                    .transport_mut()
                    .verified_resp_bodies
                    .remove(&req_id);
                let body = matches!(outcome, ElabRequestOutcome::Completed { .. })
                    .then_some(raw_body)
                    .flatten();
                self.settled.push_back(SettledSourceResponse {
                    request_id: req_id,
                    outcome,
                    body,
                });
            } else {
                remaining.push(req_id);
            }
        }
        self.tracked_requests = remaining;
        elab_res?;
        if let Some(err) = pre_err.or(post_err) {
            return Err(err);
        }
        Ok(())
    }

    pub fn close<B: JobBackend, C: JobClock>(&mut self, layer: &mut JobLayer<B, C>) {
        self.user_closed = true;
        self.elab.close(layer);
    }

    pub fn close_reason(&self) -> Option<SessionCloseReason> {
        self.elab.close_reason()
    }

    pub fn cleanup_errors(&self) -> &[(JobId, String)] {
        self.elab.transport().blobs.cleanup_errors()
    }

    pub fn transport(&self) -> &SourceElabTransport {
        self.elab.transport()
    }

    pub fn drain_notifications(&mut self) -> Vec<ServerNotification> {
        self.notifications.drain(..).collect()
    }

    pub fn drain_settled(&mut self) -> Vec<SettledSourceResponse> {
        self.settled.drain(..).collect()
    }

    pub fn drain_notices(&mut self) -> Vec<ElabSessionNotice> {
        self.elab.drain_notices()
    }

    pub fn active_worker_job(&self) -> Option<JobId> {
        self.elab.current_worker_job()
    }

    pub fn is_closed(&self) -> bool {
        self.elab.is_closed()
    }

    pub fn terminated_workers(&self) -> &[(JobId, TerminalState)] {
        self.elab.terminated_workers()
    }

    pub fn blob_usage(&self) -> Result<(usize, u64), SourceSessionError> {
        self.elab.transport().blobs.measure_usage()
    }

    pub fn cleanup_transport(&mut self) -> Vec<String> {
        self.elab.transport_mut().cleanup_all()
    }
}

/// Linux host wiring for launching `krino-source-worker` under mandatory
/// `CgroupPolicy::RequireSystemdUserScope` and `QuotaBackend`.
#[cfg(target_os = "linux")]
pub mod host_session {
    use std::path::{Path, PathBuf};
    use std::time::{Duration, Instant};

    use krino_job::{
        BackendJobRequest, CgroupPolicy, HostBackend, HostBackendConfig, HostCommandSpec,
        HostElabTransport, HostJobRecord, JobBudget, JobClock, JobId, JobLayer, OutputLimits,
        QuotaBackend, QuotaConfig, SnapshotDigest, StreamLimit, WorkerBudgetEnv,
    };

    use super::*;

    /// Launch configuration for `krino-source-worker` and its `lean --server`.
    #[derive(Clone, Debug)]
    pub struct HostSourceSessionConfig {
        pub lean_bin: PathBuf,
        pub worker_bin: PathBuf,
        pub working_dir: PathBuf,
        pub document_uri: String,
        pub root_uri: String,
        pub worker_budget: JobBudget,
        pub request_cancel_grace_ns: u64,
        pub max_restarts: u32,
        pub max_live_jobs: usize,
        pub extra_lean_args: Vec<String>,
        pub block_lake: bool,
    }

    impl HostSourceSessionConfig {
        pub fn new(
            lean_bin: PathBuf,
            worker_bin: PathBuf,
            working_dir: PathBuf,
            document_uri: String,
            worker_budget: JobBudget,
        ) -> Self {
            Self {
                lean_bin,
                worker_bin,
                working_dir,
                document_uri,
                root_uri: "file:///".to_owned(),
                worker_budget,
                request_cancel_grace_ns: DEFAULT_REQUEST_CANCEL_GRACE_NS,
                max_restarts: DEFAULT_MAX_RESTARTS,
                max_live_jobs: 2,
                extra_lean_args: vec!["-Dserver.reportDelayMs=0".to_owned()],
                block_lake: true,
            }
        }
    }

    /// Builds a [`HostCommandSpec`] for one `krino-source-worker` incarnation.
    pub fn build_source_worker_command(
        session_root: &Path,
        cfg: &HostSourceSessionConfig,
        req: &BackendJobRequest,
    ) -> HostCommandSpec {
        let inc_dir = HostElabTransport::incarnation_dir(session_root, req.id);
        let blobs_dir = BlobIncarnationDir::dir_for(session_root, req.id);
        let lake_blocked = session_root.join("no-lake-sentinel-missing");
        let mut args = vec![
            "--session-dir".to_owned(),
            inc_dir.to_string_lossy().into_owned(),
            "--blobs-dir".to_owned(),
            blobs_dir.to_string_lossy().into_owned(),
            "--lean-bin".to_owned(),
            cfg.lean_bin.to_string_lossy().into_owned(),
            "--root-uri".to_owned(),
            cfg.root_uri.clone(),
        ];
        if cfg.block_lake {
            args.push("--lake-blocked-path".to_owned());
            args.push(lake_blocked.to_string_lossy().into_owned());
        } else {
            args.push("--allow-lake-for-tests".to_owned());
        }
        if let Ok(env) = WorkerBudgetEnv::from_budget(&req.budget)
            && let Some(hb) = env.max_heartbeats
        {
            args.push("--lean-arg".to_owned());
            args.push(format!("-DmaxHeartbeats={hb}"));
        }
        for ea in &cfg.extra_lean_args {
            args.push("--lean-arg".to_owned());
            args.push(ea.clone());
        }
        let mut extra_env = Vec::new();
        if let Some(sysroot) = cfg.lean_bin.parent().and_then(Path::parent) {
            extra_env.push((
                "LEAN_SYSROOT".to_owned(),
                sysroot.to_string_lossy().into_owned(),
            ));
        }
        HostCommandSpec::new(cfg.worker_bin.clone())
            .with_args(args)
            .with_extra_env(extra_env)
            .with_working_dir(cfg.working_dir.clone())
            .with_forward_budget_args(false)
            .with_parse_sideband_report(false)
    }

    /// Summary returned by [`HostSourceElabSession::close`].
    #[derive(Clone, Debug)]
    pub struct HostCloseReport {
        pub job_records: Vec<HostJobRecord>,
        pub cleanup_errors: Vec<String>,
    }

    /// Standalone Linux interactive session owning its [`JobLayer`] and
    /// mandatory `CgroupPolicy::RequireSystemdUserScope` [`HostBackend`].
    pub struct HostSourceElabSession<C: JobClock> {
        layer: JobLayer<QuotaBackend<HostBackend>, C>,
        session: SourceElabSession,
    }

    impl<C: JobClock> HostSourceElabSession<C> {
        pub fn start(cfg: HostSourceSessionConfig, clock: C) -> Result<Self, SourceSessionError> {
            let transport = SourceElabTransport::new("krino-source")?;
            let root = transport.root().to_path_buf();
            let cfg_clone = cfg.clone();
            let limits =
                OutputLimits::new(StreamLimit::new(64 * 1024), 256, 4096, 64, 4096, 50_000_000);
            let host_cfg = HostBackendConfig::new(CgroupPolicy::RequireSystemdUserScope, limits);
            let backend = HostBackend::new(clock.fork(), host_cfg, move |req| {
                build_source_worker_command(&root, &cfg_clone, req)
            })
            .map_err(|e| SourceSessionError::CgroupRequired(e.to_string()))?;
            let quota = QuotaBackend::new(
                backend,
                QuotaConfig::new(cfg.max_live_jobs)
                    .map_err(|e| SourceSessionError::Protocol(e.to_string()))?,
            );
            let mut layer = JobLayer::new(quota, clock);
            let user_session = layer
                .open_session()
                .map_err(|e| SourceSessionError::Session(e.into()))?;
            let elab_cfg = ElabSessionConfig::new(
                cfg.worker_budget,
                cfg.request_cancel_grace_ns,
                cfg.max_restarts,
                SnapshotDigest::zero(),
            );
            let session = SourceElabSession::open(
                &mut layer,
                user_session,
                cfg.document_uri,
                elab_cfg,
                transport,
            )?;
            Ok(Self { layer, session })
        }

        pub fn apply_source_edit(
            &mut self,
            problem: &ProblemSnapshot,
        ) -> Result<EditSubmission, SourceSessionError> {
            self.session.apply_source_edit(&mut self.layer, problem)
        }

        pub fn request_wait_diagnostics(
            &mut self,
            lsp_version: i64,
        ) -> Result<ElabRequestId, SourceSessionError> {
            self.session
                .request_wait_diagnostics(&mut self.layer, lsp_version)
        }

        pub fn request_document_symbols(
            &mut self,
            lsp_version: i64,
        ) -> Result<ElabRequestId, SourceSessionError> {
            self.session
                .request_document_symbols(&mut self.layer, lsp_version)
        }

        pub fn cancel_request(&mut self, id: ElabRequestId) -> Result<(), SourceSessionError> {
            self.session.cancel_request(&mut self.layer, id)
        }

        pub fn poll(&mut self) -> Result<(), SourceSessionError> {
            self.session.poll(&mut self.layer)
        }

        pub fn drain_notifications(&mut self) -> Vec<ServerNotification> {
            self.session.drain_notifications()
        }

        pub fn drain_settled(&mut self) -> Vec<SettledSourceResponse> {
            self.session.drain_settled()
        }

        pub fn drain_notices(&mut self) -> Vec<ElabSessionNotice> {
            self.session.drain_notices()
        }

        pub fn active_worker_job(&self) -> Option<JobId> {
            self.session.active_worker_job()
        }

        pub fn terminated_workers(&self) -> &[(JobId, TerminalState)] {
            self.session.terminated_workers()
        }

        pub fn host_record(&self, job: JobId) -> Option<&HostJobRecord> {
            self.layer.backend().inner().record(job)
        }

        pub fn close_reason(&self) -> Option<SessionCloseReason> {
            self.session.close_reason()
        }

        pub fn blob_usage(&self) -> Result<(usize, u64), SourceSessionError> {
            self.session.blob_usage()
        }

        pub fn close(mut self) -> HostCloseReport {
            self.session.close(&mut self.layer);
            let deadline = Instant::now() + Duration::from_secs(5);
            while !self.session.is_closed() && Instant::now() < deadline {
                let _ = self.session.poll(&mut self.layer);
                if !self.session.is_closed() {
                    let _ = self.layer.wait_one_event();
                }
            }
            let _ = self.layer.shutdown();
            let _ = self.session.poll(&mut self.layer);
            let jobs: Vec<JobId> = self
                .session
                .terminated_workers()
                .iter()
                .map(|(j, _)| *j)
                .collect();
            let mut job_records = Vec::new();
            for j in jobs {
                if let Some(rec) = self.layer.backend().inner().record(j) {
                    job_records.push(rec.clone());
                }
            }
            let cleanup_errors = self.session.cleanup_transport();
            HostCloseReport {
                job_records,
                cleanup_errors,
            }
        }
    }
}
