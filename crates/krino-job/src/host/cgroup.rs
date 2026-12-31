//! Unprivileged Linux cgroup v2 scope discovery, verification, memory
//! accounting, and atomic `cgroup.kill` teardown.

#![cfg(target_os = "linux")]
#![forbid(unsafe_code)]

use std::error::Error;
use std::fmt;
use std::fs;
use std::io;
use std::os::unix::fs::MetadataExt;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

use crate::host::sys;
use crate::port::BudgetError;
use crate::types::JobId;

const CGROUP_ROOT: &str = "/sys/fs/cgroup";

/// Shell wrapper executed inside `systemd-run --user --scope` that publishes
/// the worker PID and cgroup path atomically, waits for exit, detects POSIX
/// signal termination (`129..=192`), and records `memory.events` `oom_kill`
/// before the scope closes.
pub const SCOPE_WRAPPER_SCRIPT: &str = "\
cg=$(sed -n 's/^0:://p' /proc/self/cgroup)\n\
sf=\"$1\"; shift\n\
(echo 500 > /proc/self/oom_score_adj 2>/dev/null || true; exec \"$@\") &\n\
wpid=$!\n\
printf 'pid=%s\\ncgroup=%s\\n' \"$wpid\" \"$cg\" > \"$sf.start.tmp\" && mv \"$sf.start.tmp\" \"$sf.start\"\n\
wait \"$wpid\"\n\
rc=$?\n\
sig=\"\"\n\
if [ \"$rc\" -gt 128 ] && [ \"$rc\" -le 192 ]; then sig=$(kill -l \"$rc\" 2>/dev/null || true); fi\n\
oom=$(awk '$1==\"oom_kill\"{print $2}' \"/sys/fs/cgroup$cg/memory.events\" 2>/dev/null || echo 0)\n\
printf 'rc=%s\\nsig=%s\\noom_kill=%s\\n' \"$rc\" \"$sig\" \"$oom\" > \"$sf.done.tmp\" && mv \"$sf.done.tmp\" \"$sf.done\"\n\
exit \"$rc\"\n";

/// Policy selecting unprivileged `systemd-run --user --scope` cgroup v2
/// enforcement versus process-group fallback mode.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum CgroupPolicy {
    RequireSystemdUserScope,
    AutoWithFallback,
    ForceFallbackNoCgroup,
}

/// Error returned by the Linux host backend and cgroup controller.
#[derive(Debug)]
pub enum HostError {
    Budget(BudgetError),
    SystemdUnavailable(String),
    MemoryDelegationMissing(String),
    UnverifiedScopePath(String),
    Io(io::Error),
}

impl fmt::Display for HostError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Budget(err) => write!(f, "{err}"),
            Self::SystemdUnavailable(d) => write!(f, "systemd --user unavailable: {d}"),
            Self::MemoryDelegationMissing(d) => {
                write!(f, "cgroup v2 memory delegation missing: {d}")
            }
            Self::UnverifiedScopePath(d) => write!(f, "unverified cgroup scope path: {d}"),
            Self::Io(err) => write!(f, "host I/O error: {err}"),
        }
    }
}

impl Error for HostError {
    fn source(&self) -> Option<&(dyn Error + 'static)> {
        match self {
            Self::Budget(err) => Some(err),
            Self::Io(err) => Some(err),
            _ => None,
        }
    }
}

impl From<BudgetError> for HostError {
    fn from(err: BudgetError) -> Self {
        Self::Budget(err)
    }
}

impl From<io::Error> for HostError {
    fn from(err: io::Error) -> Self {
        Self::Io(err)
    }
}

fn unverified(msg: impl Into<String>) -> HostError {
    HostError::UnverifiedScopePath(msg.into())
}

fn invalid_data(msg: impl Into<String>) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, msg.into())
}

/// Probes whether unprivileged `systemd-run --user --scope` provides delegated
/// cgroup v2 memory control and writable `cgroup.kill`.
pub fn probe_systemd_user_memory_delegation() -> Result<(), String> {
    let output = Command::new("systemd-run")
        .args([
            "--user",
            "--scope",
            "--quiet",
            "-p",
            "Delegate=yes",
            "-p",
            "MemoryMax=67108864",
            "-p",
            "MemorySwapMax=0",
            "--",
            "/bin/sh",
            "-c",
            r#"cg=$(sed -n "s/^0:://p" /proc/self/cgroup); grep -qw memory "/sys/fs/cgroup$cg/cgroup.controllers" && test -w "/sys/fs/cgroup$cg/cgroup.kill""#,
        ])
        .stdin(Stdio::null())
        .output()
        .map_err(|err| format!("failed to invoke systemd-run --user: {err}"))?;
    if output.status.success() {
        return Ok(());
    }
    let detail = String::from_utf8_lossy(&output.stderr);
    let detail = detail.trim();
    Err(if detail.is_empty() {
        format!("systemd-run --user probe exited with {}", output.status)
    } else {
        format!(
            "systemd-run --user probe exited with {}: {detail}",
            output.status
        )
    })
}

/// Reads the unified cgroup v2 path (`0::...`) of the current process.
pub fn read_self_cgroup_path() -> io::Result<String> {
    fs::read_to_string("/proc/self/cgroup")?
        .lines()
        .find_map(|l| l.strip_prefix("0::").map(str::trim))
        .filter(|p| !p.is_empty())
        .map(str::to_owned)
        .ok_or_else(|| io::Error::new(io::ErrorKind::NotFound, "missing 0:: cgroup v2 entry"))
}

/// Formats the unique transient systemd user scope unit name for a job.
pub fn scope_unit_name(owner_pid: u32, job_id: JobId, seq: u64) -> String {
    format!("krino-job-{owner_pid}-{}-{seq}.scope", job_id.get())
}

/// Validates a reported cgroup path lexically against `unit_name` and `self_cg`.
pub fn verify_scope_path_lexical(
    unit_name: &str,
    reported_cg: &str,
    self_cg: &str,
) -> Result<(), HostError> {
    if unit_name.is_empty() || unit_name.contains('/') || unit_name.contains("..") {
        return Err(unverified(format!("invalid unit name '{unit_name}'")));
    }
    if !reported_cg.starts_with('/') || reported_cg.contains("..") || reported_cg.contains('\0') {
        return Err(unverified(format!("malformed cgroup path '{reported_cg}'")));
    }
    if !reported_cg.ends_with(&format!("/{unit_name}")) {
        return Err(unverified(format!(
            "cgroup '{reported_cg}' lacks '/{unit_name}' suffix"
        )));
    }
    if reported_cg == self_cg {
        return Err(unverified(format!(
            "cgroup '{reported_cg}' equals coordinator cgroup"
        )));
    }
    Ok(())
}

/// Validates `reported_cg` against `unit_name`, `self_cg`, UID ownership,
/// `cgroup.procs` / `cgroup.kill`, and optional `memory` controller delegation.
pub fn verify_scope_path(
    unit_name: &str,
    reported_cg: &str,
    self_cg: &str,
    require_memory: bool,
) -> Result<PathBuf, HostError> {
    verify_scope_path_lexical(unit_name, reported_cg, self_cg)?;
    let scope_dir = PathBuf::from(CGROUP_ROOT).join(reported_cg.trim_start_matches('/'));
    if scope_dir.file_name().and_then(|n| n.to_str()) != Some(unit_name) {
        return Err(unverified("scope directory basename mismatch"));
    }
    let meta = fs::symlink_metadata(&scope_dir)
        .map_err(|e| unverified(format!("scope dir inaccessible: {e}")))?;
    if !meta.is_dir() || meta.uid() != sys::current_uid() {
        return Err(unverified("scope dir ownership or type mismatch"));
    }
    for name in ["cgroup.procs", "cgroup.kill"] {
        let m = fs::symlink_metadata(scope_dir.join(name))
            .map_err(|e| unverified(format!("missing {name}: {e}")))?;
        if !m.is_file() {
            return Err(unverified(format!("{name} is not a regular file")));
        }
    }
    if require_memory {
        let ctrls = fs::read_to_string(scope_dir.join("cgroup.controllers"))
            .map_err(|e| unverified(format!("cannot read cgroup.controllers: {e}")))?;
        if !ctrls.split_whitespace().any(|c| c == "memory") {
            return Err(unverified("memory controller missing in scope"));
        }
    }
    Ok(scope_dir)
}

/// Verified handle to a job-owned Linux cgroup v2 scope directory.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerifiedScope {
    unit_name: String,
    scope_dir: PathBuf,
}

impl VerifiedScope {
    /// Verifies `reported_cg` and constructs a [`VerifiedScope`].
    pub fn verify(
        unit_name: String,
        reported_cg: &str,
        self_cg: &str,
        require_memory: bool,
    ) -> Result<Self, HostError> {
        let scope_dir = verify_scope_path(&unit_name, reported_cg, self_cg, require_memory)?;
        Ok(Self {
            unit_name,
            scope_dir,
        })
    }

    pub fn unit_name(&self) -> &str {
        &self.unit_name
    }

    pub fn scope_dir(&self) -> &Path {
        &self.scope_dir
    }

    /// Reads current memory usage in bytes from `memory.current`.
    pub fn read_memory_current(&self) -> io::Result<u64> {
        fs::read_to_string(self.scope_dir.join("memory.current"))?
            .trim()
            .parse::<u64>()
            .map_err(|e| invalid_data(e.to_string()))
    }

    /// Reads the `oom_kill` count from `memory.events`.
    pub fn read_oom_kill_count(&self) -> io::Result<u64> {
        let raw = fs::read_to_string(self.scope_dir.join("memory.events"))?;
        for line in raw.lines() {
            let mut parts = line.split_whitespace();
            if parts.next() == Some("oom_kill")
                && let Some(val) = parts.next()
            {
                return val.parse::<u64>().map_err(|e| invalid_data(e.to_string()));
            }
        }
        Ok(0)
    }

    /// Reads all process IDs currently listed in `cgroup.procs`.
    pub fn read_pids(&self) -> io::Result<Vec<u32>> {
        match fs::read_to_string(self.scope_dir.join("cgroup.procs")) {
            Ok(raw) => Ok(raw
                .lines()
                .filter_map(|l| l.trim().parse::<u32>().ok())
                .collect()),
            Err(e) if e.kind() == io::ErrorKind::NotFound => Ok(Vec::new()),
            Err(e) => Err(e),
        }
    }

    /// Returns `true` if `pid` appears in `cgroup.procs`.
    pub fn contains_pid(&self, pid: u32) -> io::Result<bool> {
        Ok(self.read_pids()?.contains(&pid))
    }

    /// Returns `true` when `cgroup.procs` is empty or reaped (`ENOENT`).
    pub fn is_procs_empty(&self) -> io::Result<bool> {
        match fs::read_to_string(self.scope_dir.join("cgroup.procs")) {
            Ok(raw) => Ok(raw.lines().all(|l| l.trim().is_empty())),
            Err(e) if e.kind() == io::ErrorKind::NotFound => Ok(true),
            Err(e) => Err(e),
        }
    }

    /// Re-verifies basename and UID ownership, then writes `"1"` to `cgroup.kill`.
    pub fn kill_scope(&self) -> Result<(), HostError> {
        if self.scope_dir.file_name().and_then(|n| n.to_str()) != Some(self.unit_name.as_str()) {
            return Err(unverified("refusing cgroup.kill: basename mismatch"));
        }
        match fs::symlink_metadata(&self.scope_dir) {
            Ok(m) if m.is_dir() && m.uid() == sys::current_uid() => {}
            Ok(_) => return Err(unverified("refusing cgroup.kill: ownership/type mismatch")),
            Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(()),
            Err(e) => return Err(HostError::Io(e)),
        }
        match fs::write(self.scope_dir.join("cgroup.kill"), b"1") {
            Ok(()) => Ok(()),
            Err(e) if e.kind() == io::ErrorKind::NotFound => Ok(()),
            Err(e) => Err(HostError::Io(e)),
        }
    }
}

/// Startup metadata written atomically to `<prefix>.start`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StartInfo {
    pub worker_pid: u32,
    pub cgroup_path: String,
}

/// Completion metadata written atomically to `<prefix>.done`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DoneInfo {
    pub exit_code: i32,
    pub killed_by_signal: bool,
    pub oom_kill: u64,
}

fn read_optional_file(path: &Path) -> io::Result<Option<String>> {
    match fs::read_to_string(path) {
        Ok(content) => Ok(Some(content)),
        Err(e) if e.kind() == io::ErrorKind::NotFound => Ok(None),
        Err(e) => Err(e),
    }
}

/// Reads `<prefix>.start`, returning `Ok(None)` if not yet written.
pub fn read_start_file(path: &Path) -> io::Result<Option<StartInfo>> {
    let Some(raw) = read_optional_file(path)? else {
        return Ok(None);
    };
    let (mut worker_pid, mut cgroup_path) = (None, None);
    for line in raw.lines() {
        if let Some(v) = line.strip_prefix("pid=") {
            worker_pid = v.trim().parse::<u32>().ok();
        } else if let Some(v) = line.strip_prefix("cgroup=") {
            cgroup_path = Some(v.trim().to_owned());
        }
    }
    match (worker_pid, cgroup_path) {
        (Some(worker_pid), Some(cgroup_path)) if !cgroup_path.is_empty() => Ok(Some(StartInfo {
            worker_pid,
            cgroup_path,
        })),
        _ => Err(invalid_data("malformed start file")),
    }
}

/// Reads `<prefix>.done`, returning `Ok(None)` if not yet written.
pub fn read_done_file(path: &Path) -> io::Result<Option<DoneInfo>> {
    let Some(raw) = read_optional_file(path)? else {
        return Ok(None);
    };
    let (mut exit_code, mut killed_by_signal, mut oom_kill) = (None, false, 0u64);
    for line in raw.lines() {
        if let Some(v) = line.strip_prefix("rc=") {
            exit_code = v.trim().parse::<i32>().ok();
        } else if let Some(v) = line.strip_prefix("sig=") {
            killed_by_signal = !v.trim().is_empty();
        } else if let Some(v) = line.strip_prefix("oom_kill=") {
            oom_kill = v.trim().parse::<u64>().unwrap_or(0);
        }
    }
    exit_code
        .map(|exit_code| {
            Some(DoneInfo {
                exit_code,
                killed_by_signal,
                oom_kill,
            })
        })
        .ok_or_else(|| invalid_data("malformed done file"))
}
