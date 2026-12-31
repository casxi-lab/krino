//! Host filesystem transport for [`crate::InteractiveElabSession`].
//!
//! Uses a private `0o700` session root directory with one `inc-<job_id>/`
//! subdirectory per worker incarnation, `create_new(true)` atomic
//! `<name>.tmp` -> `<name>` request writes, bounded directory scans and
//! non-blocking regular-file response reads via [`read_regular_file_bounded`],
//! and strict deletion of consumed response files.

#![forbid(unsafe_code)]

use std::fs;
#[cfg(unix)]
use std::io::Read;
use std::io::{self, Write};
#[cfg(unix)]
use std::os::unix::fs::DirBuilderExt;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use crate::host::scratch::read_regular_file_bounded;
use crate::session::{
    ElabRequest, ElabRequestId, ElabResponse, ElabResponseKind, ElabTransport,
    MAX_ELAB_IN_FLIGHT_REQUESTS, MAX_ELAB_REQUEST_PAYLOAD_BYTES,
};
use crate::types::JobId;

static SESSION_ROOT_SEQ: AtomicU64 = AtomicU64::new(1);

/// Maximum size in bytes allowed for a single interactive elaboration response file.
pub const MAX_ELAB_RESPONSE_BYTES: u64 = 64 * 1024;

/// Maximum number of directory entries scanned during a single incarnation poll.
///
/// Sized above `MAX_ELAB_IN_FLIGHT_REQUESTS * 3 + 2` (up to 64 `req-*.txt`,
/// 64 `cancel-*.txt`, and 64 `resp-*.txt` files plus `shutdown.txt` and
/// transient `.tmp` staging files) so compliant sessions never trip the bound.
pub const MAX_ELAB_SCAN_ENTRIES: usize = 256;

/// Maximum number of response files accepted during a single incarnation poll.
///
/// Paired with [`MAX_ELAB_IN_FLIGHT_REQUESTS`] so a full burst of 64 settled
/// requests drains in a single poll.
pub const MAX_ELAB_RESPONSES_PER_POLL: usize = 64;

// Keep host poll and directory-scan ceilings strictly aligned with the session in-flight cap.
const _: () = assert!(MAX_ELAB_IN_FLIGHT_REQUESTS <= MAX_ELAB_RESPONSES_PER_POLL);
const _: () = assert!(MAX_ELAB_IN_FLIGHT_REQUESTS * 3 + 2 <= MAX_ELAB_SCAN_ENTRIES);

const MAX_ELAB_RESPONSE_USIZE: usize = 64 * 1024;

fn create_private_dir(path: &Path) -> io::Result<()> {
    let mut builder = fs::DirBuilder::new();
    #[cfg(unix)]
    builder.mode(0o700);
    builder.create(path)
}

fn create_private_dir_if_missing(path: &Path) -> io::Result<()> {
    match create_private_dir(path) {
        Ok(()) => Ok(()),
        Err(err) if err.kind() == io::ErrorKind::AlreadyExists => {
            let meta = fs::symlink_metadata(path)?;
            if meta.file_type().is_symlink() || !meta.is_dir() {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidInput,
                    "incarnation path exists and is not a regular directory",
                ));
            }
            Ok(())
        }
        Err(err) => Err(err),
    }
}

fn write_atomic(dir: &Path, final_name: &str, content: &[u8]) -> Result<(), String> {
    let tmp_path = dir.join(format!("{final_name}.tmp"));
    let final_path = dir.join(final_name);
    let mut file = fs::OpenOptions::new()
        .write(true)
        .create_new(true)
        .open(&tmp_path)
        .map_err(|e| format!("failed creating '{}': {e}", tmp_path.display()))?;
    if let Err(e) = file.write_all(content).and_then(|()| file.flush()) {
        drop(file);
        let _ = fs::remove_file(&tmp_path);
        return Err(format!("failed writing '{}': {e}", tmp_path.display()));
    }
    drop(file);
    fs::rename(&tmp_path, &final_path).map_err(|e| {
        let _ = fs::remove_file(&tmp_path);
        format!("failed renaming to '{}': {e}", final_path.display())
    })
}

fn parse_u64_strict(s: &str) -> Option<u64> {
    if !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit()) {
        s.parse().ok()
    } else {
        None
    }
}

fn parse_u32_strict(s: &str) -> Option<u32> {
    if !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit()) {
        s.parse().ok()
    } else {
        None
    }
}

fn parse_id_from_filename(name: &str) -> Option<ElabRequestId> {
    name.strip_prefix("resp-")
        .and_then(|s| s.strip_suffix(".txt"))
        .and_then(parse_u64_strict)
        .and_then(ElabRequestId::new)
}

fn set_once<T>(slot: &mut Option<T>, field: &str, value: T) -> Result<(), String> {
    if slot.is_some() {
        return Err(format!("duplicate '{field}' field in response"));
    }
    *slot = Some(value);
    Ok(())
}

fn parse_response_bytes(bytes: &[u8]) -> Result<ElabResponse, String> {
    if bytes.is_empty() || !bytes.ends_with(b"\n") {
        return Err("unterminated response file without trailing newline".to_owned());
    }
    if bytes.contains(&0) || bytes.contains(&b'\r') {
        return Err("response contains forbidden NUL or CR byte".to_owned());
    }
    let text = std::str::from_utf8(bytes).map_err(|_| "response is not valid UTF-8".to_owned())?;
    let mut id: Option<ElabRequestId> = None;
    let mut source: Option<u64> = None;
    let mut status: Option<&str> = None;
    let mut pid: Option<u32> = None;
    let mut seq: Option<u64> = None;
    let mut payload: Option<String> = None;

    for raw_line in text.split('\n') {
        if raw_line.is_empty() {
            continue;
        }
        let Some((key, value)) = raw_line.split_once('=') else {
            return Err(format!("malformed response line '{raw_line}'"));
        };
        match key {
            "id" => {
                let parsed = parse_u64_strict(value)
                    .and_then(ElabRequestId::new)
                    .ok_or_else(|| format!("invalid response id '{value}'"))?;
                set_once(&mut id, "id", parsed)?;
            }
            "source" => {
                let parsed = parse_u64_strict(value)
                    .ok_or_else(|| format!("invalid response source '{value}'"))?;
                set_once(&mut source, "source", parsed)?;
            }
            "status" => {
                if value != "ok" && value != "cancelled" {
                    return Err(format!("unknown response status '{value}'"));
                }
                set_once(&mut status, "status", value)?;
            }
            "pid" => {
                let parsed = parse_u32_strict(value)
                    .ok_or_else(|| format!("invalid response pid '{value}'"))?;
                set_once(&mut pid, "pid", parsed)?;
            }
            "seq" => {
                let parsed = parse_u64_strict(value)
                    .ok_or_else(|| format!("invalid response seq '{value}'"))?;
                set_once(&mut seq, "seq", parsed)?;
            }
            "payload" => {
                set_once(&mut payload, "payload", value.to_owned())?;
            }
            other => return Err(format!("unknown response field '{other}'")),
        }
    }

    let id = id.ok_or_else(|| "response missing 'id' field".to_owned())?;
    let source_version = source.ok_or_else(|| "response missing 'source' field".to_owned())?;
    let status = status.ok_or_else(|| "response missing 'status' field".to_owned())?;
    let kind = match status {
        "ok" => ElabResponseKind::Ok {
            payload: payload.unwrap_or_default(),
            worker_pid: pid,
            incremental_seq: seq.unwrap_or(0),
        },
        "cancelled" => ElabResponseKind::Cancelled,
        _ => unreachable!(),
    };
    Ok(ElabResponse {
        id,
        source_version,
        kind,
    })
}

/// Host filesystem [`ElabTransport`] backed by a private `0o700` session root.
#[derive(Debug)]
pub struct HostElabTransport {
    root: PathBuf,
    active_job: Option<JobId>,
    active_dir: Option<PathBuf>,
    incarnation_cleanup_errors: Vec<(JobId, String)>,
    cleaned: bool,
}

impl HostElabTransport {
    /// Creates a new `0o700` session root directory under the system temp directory.
    pub fn new(label: &str) -> io::Result<Self> {
        Self::new_in(&std::env::temp_dir(), label)
    }

    /// Creates a new `0o700` session root directory directly under `parent`.
    pub fn new_in(parent: &Path, label: &str) -> io::Result<Self> {
        let safe_label: String = label
            .chars()
            .filter(|c| c.is_ascii_alphanumeric() || *c == '-' || *c == '_')
            .take(32)
            .collect();
        let tag = if safe_label.is_empty() {
            "elab"
        } else {
            &safe_label
        };
        let seq = SESSION_ROOT_SEQ.fetch_add(1, Ordering::Relaxed);
        let mut suffix = format!("{}-{seq}", std::process::id());
        #[cfg(unix)]
        if let Ok(mut f) = fs::File::open("/dev/urandom") {
            let mut b = [0u8; 6];
            if f.read_exact(&mut b).is_ok() {
                suffix.push('-');
                for byte in b {
                    suffix.push_str(&format!("{byte:02x}"));
                }
            }
        }
        let root = parent.join(format!("krino-elab-session-{tag}-{suffix}"));
        create_private_dir(&root)?;
        Ok(Self {
            root,
            active_job: None,
            active_dir: None,
            incarnation_cleanup_errors: Vec::new(),
            cleaned: false,
        })
    }

    /// Computes the deterministic per-incarnation directory path for `job`
    /// under `root` so a host backend command resolver can pass `--session-dir`.
    pub fn incarnation_dir(root: &Path, job: JobId) -> PathBuf {
        root.join(format!("inc-{}", job.get()))
    }

    /// Returns the private `0o700` session root path.
    pub fn root(&self) -> &Path {
        &self.root
    }

    /// Returns the active incarnation directory path, if any.
    pub fn active_dir(&self) -> Option<&Path> {
        self.active_dir.as_deref()
    }

    /// Returns errors observed while removing finished incarnation directories.
    pub fn incarnation_cleanup_errors(&self) -> &[(JobId, String)] {
        &self.incarnation_cleanup_errors
    }

    /// Explicitly removes the session root directory and marks it cleaned.
    pub fn cleanup(&mut self) -> io::Result<()> {
        if self.cleaned {
            return Ok(());
        }
        if let Err(err) = fs::remove_dir_all(&self.root)
            && err.kind() != io::ErrorKind::NotFound
        {
            return Err(err);
        }
        self.active_job = None;
        self.active_dir = None;
        self.cleaned = true;
        Ok(())
    }

    fn require_active_dir(&self) -> Result<&Path, String> {
        self.active_dir
            .as_deref()
            .ok_or_else(|| "no active elaboration incarnation directory".to_owned())
    }
}

impl Drop for HostElabTransport {
    fn drop(&mut self) {
        if !self.cleaned {
            let _ = fs::remove_dir_all(&self.root);
            self.cleaned = true;
        }
    }
}

impl ElabTransport for HostElabTransport {
    fn begin_incarnation(&mut self, job: JobId) -> Result<(), String> {
        let dir = Self::incarnation_dir(&self.root, job);
        create_private_dir_if_missing(&dir)
            .map_err(|e| format!("failed preparing incarnation dir '{}': {e}", dir.display()))?;
        self.active_job = Some(job);
        self.active_dir = Some(dir);
        Ok(())
    }

    fn finish_incarnation(&mut self, job: JobId) {
        let dir = Self::incarnation_dir(&self.root, job);
        if let Err(err) = fs::remove_dir_all(&dir)
            && err.kind() != io::ErrorKind::NotFound
        {
            self.incarnation_cleanup_errors
                .push((job, format!("failed removing '{}': {err}", dir.display())));
        }
        if self.active_job == Some(job) {
            self.active_job = None;
            self.active_dir = None;
        }
    }

    fn send_request(&mut self, req: &ElabRequest) -> Result<(), String> {
        if req.payload.contains(['\n', '\r', '\0']) {
            return Err(
                "request payload must not contain newline, carriage return, or NUL".to_owned(),
            );
        }
        if req.payload.len() > MAX_ELAB_REQUEST_PAYLOAD_BYTES {
            return Err(format!(
                "request payload size {} exceeds maximum {} bytes",
                req.payload.len(),
                MAX_ELAB_REQUEST_PAYLOAD_BYTES
            ));
        }
        let dir = self.require_active_dir()?;
        let body = format!(
            "id={}\nsource={}\npayload={}\n",
            req.id.get(),
            req.source_version,
            req.payload
        );
        write_atomic(dir, &format!("req-{}.txt", req.id.get()), body.as_bytes())
    }

    fn send_cancel(&mut self, id: ElabRequestId) -> Result<(), String> {
        let dir = self.require_active_dir()?;
        let body = format!("id={}\n", id.get());
        write_atomic(dir, &format!("cancel-{}.txt", id.get()), body.as_bytes())
    }

    fn send_graceful_shutdown(&mut self) -> Result<(), String> {
        let dir = self.require_active_dir()?;
        write_atomic(dir, "shutdown.txt", b"shutdown\n")
    }

    fn cleanup_request_files(&mut self, id: ElabRequestId) {
        if let Some(dir) = &self.active_dir {
            let _ = fs::remove_file(dir.join(format!("req-{}.txt", id.get())));
            let _ = fs::remove_file(dir.join(format!("cancel-{}.txt", id.get())));
        }
    }

    fn poll_responses(&mut self) -> Result<Vec<ElabResponse>, String> {
        let Some(dir) = self.active_dir.clone() else {
            return Ok(Vec::new());
        };
        let entries = fs::read_dir(&dir)
            .map_err(|err| format!("failed reading incarnation dir '{}': {err}", dir.display()))?;
        let mut scanned = 0usize;
        let mut files: Vec<(String, PathBuf)> = Vec::new();
        for entry in entries {
            scanned += 1;
            if scanned > MAX_ELAB_SCAN_ENTRIES {
                return Err(format!(
                    "incarnation directory '{}' exceeded scan entry limit ({MAX_ELAB_SCAN_ENTRIES})",
                    dir.display()
                ));
            }
            let entry = entry.map_err(|e| format!("dir entry error: {e}"))?;
            let name = entry.file_name().to_string_lossy().into_owned();
            if name.starts_with("resp-") && name.ends_with(".txt") {
                files.push((name, entry.path()));
                if files.len() > MAX_ELAB_RESPONSES_PER_POLL {
                    return Err(format!(
                        "incarnation directory '{}' exceeded response count limit ({MAX_ELAB_RESPONSES_PER_POLL})",
                        dir.display()
                    ));
                }
            }
        }
        files.sort_by(|a, b| a.0.cmp(&b.0));

        let mut responses = Vec::with_capacity(files.len());
        for (name, path) in files {
            let parsed_file_id = parse_id_from_filename(&name);
            let fallback_id =
                parsed_file_id.unwrap_or_else(|| ElabRequestId::new(1).expect("1 is non-zero"));
            let read_res = read_regular_file_bounded(&path, MAX_ELAB_RESPONSE_USIZE);
            if let Err(err) = fs::remove_file(&path)
                && err.kind() != io::ErrorKind::NotFound
            {
                return Err(format!("failed removing consumed response '{name}': {err}"));
            }
            match read_res {
                Ok(None) => {}
                Err(err) => {
                    responses.push(ElabResponse {
                        id: fallback_id,
                        source_version: 0,
                        kind: ElabResponseKind::ProtocolError(format!(
                            "response file '{name}' rejected: {err}"
                        )),
                    });
                }
                Ok(Some(bytes)) => match parse_response_bytes(&bytes) {
                    Ok(resp) => match parsed_file_id {
                        Some(file_id) if file_id == resp.id => responses.push(resp),
                        _ => {
                            responses.push(ElabResponse {
                                id: fallback_id,
                                source_version: 0,
                                kind: ElabResponseKind::ProtocolError(
                                    "response filename id does not match body id".to_owned(),
                                ),
                            });
                        }
                    },
                    Err(err) => {
                        responses.push(ElabResponse {
                            id: fallback_id,
                            source_version: 0,
                            kind: ElabResponseKind::ProtocolError(format!(
                                "malformed response file '{name}': {err}"
                            )),
                        });
                    }
                },
            }
        }
        Ok(responses)
    }
}
