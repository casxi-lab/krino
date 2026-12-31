//! Unprivileged Linux cgroup v2 scope discovery, verification, memory
//! accounting, and atomic `cgroup.kill` teardown.

#![cfg(target_os = "linux")]
#![forbid(unsafe_code)]

use std::os::unix::fs::MetadataExt;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::{error::Error, fmt, fs, io};

use crate::host::sys;
use crate::port::BudgetError;
use crate::types::JobId;

const CGROUP_ROOT: &str = "/sys/fs/cgroup";

/// Shell wrapper executed via `/bin/sh -c` argv inside `systemd-run --user --scope`
/// (bypassing systemd `$` value expansion). Publishes worker PID and cgroup path
/// atomically, waits for exit, detects POSIX signal exit codes (`129..=192`), and
/// records `memory.events` `oom_kill` before the scope closes.
pub const SCOPE_WRAPPER_SCRIPT: &str = "\
cg=$(sed -n 's/^0:://p' /proc/self/cgroup)\n\
sf=\"$1\"; shift\n\
KRINO_START_FILE=\"$sf.start\"\n\
export KRINO_START_FILE\n\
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

/// Shell wrapper for strict clean-environment check workers inside
/// `systemd-run --user --scope`. Strips the entire inherited environment
/// (including systemd bus variables) via `/usr/bin/env -i` before exec'ing
/// the check worker with only explicit whitelisted `KEY=VALUE` pairs.
pub const CLEAN_CHECK_WRAPPER_SCRIPT: &str = "\
cg=$(sed -n 's/^0:://p' /proc/self/cgroup)\n\
sf=\"$1\"; shift\n\
(echo 500 > /proc/self/oom_score_adj 2>/dev/null || true; exec /usr/bin/env -i -- \"$@\") &\n\
wpid=$!\n\
printf 'pid=%s\\ncgroup=%s\\n' \"$wpid\" \"$cg\" > \"$sf.start.tmp\" && mv \"$sf.start.tmp\" \"$sf.start\"\n\
wait \"$wpid\"\n\
rc=$?\n\
sig=\"\"\n\
if [ \"$rc\" -gt 128 ] && [ \"$rc\" -le 192 ]; then sig=$(kill -l \"$rc\" 2>/dev/null || true); fi\n\
oom=$(awk '$1==\"oom_kill\"{print $2}' \"/sys/fs/cgroup$cg/memory.events\" 2>/dev/null || echo 0)\n\
printf 'rc=%s\\nsig=%s\\noom_kill=%s\\n' \"$rc\" \"$sig\" \"$oom\" > \"$sf.done.tmp\" && mv \"$sf.done.tmp\" \"$sf.done\"\n\
exit \"$rc\"\n";

/// Shell check script run inside the unprivileged scope probe (or against an
/// explicit `KRINO_PROBE_CGROUP_DIR` directory in unit tests) to verify
/// delegated `memory`, writable `cgroup.kill`, numeric `memory.max`, and
/// zero `memory.swap.max`.
pub(crate) const PROBE_CHECK_SCRIPT: &str = r#"d="${KRINO_PROBE_CGROUP_DIR:-}"; if [ -z "$d" ]; then cg=$(sed -n "s/^0:://p" /proc/self/cgroup); d="/sys/fs/cgroup$cg"; fi; grep -qw memory "$d/cgroup.controllers" && test -w "$d/cgroup.kill" && grep -Eq '^[0-9]+$' "$d/memory.max" && [ -r "$d/memory.swap.max" ] && [ "$(cat "$d/memory.swap.max")" = "0" ]"#;

/// Policy selecting cgroup v2 enforcement versus process-group fallback.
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
    MemoryCeilingMismatch(String),
    Io(io::Error),
}

impl fmt::Display for HostError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Budget(e) => write!(f, "{e}"),
            Self::SystemdUnavailable(d) => write!(f, "systemd --user unavailable: {d}"),
            Self::MemoryDelegationMissing(d) => {
                write!(f, "cgroup v2 memory delegation missing: {d}")
            }
            Self::UnverifiedScopePath(d) => write!(f, "unverified cgroup scope path: {d}"),
            Self::MemoryCeilingMismatch(d) => write!(f, "cgroup memory ceiling mismatch: {d}"),
            Self::Io(e) => write!(f, "host I/O error: {e}"),
        }
    }
}

impl Error for HostError {
    fn source(&self) -> Option<&(dyn Error + 'static)> {
        match self {
            Self::Budget(e) => Some(e),
            Self::Io(e) => Some(e),
            _ => None,
        }
    }
}

impl From<BudgetError> for HostError {
    fn from(e: BudgetError) -> Self {
        Self::Budget(e)
    }
}

impl From<io::Error> for HostError {
    fn from(e: io::Error) -> Self {
        Self::Io(e)
    }
}

fn unverified(msg: impl Into<String>) -> HostError {
    HostError::UnverifiedScopePath(msg.into())
}

fn ceiling_mismatch(msg: impl Into<String>) -> HostError {
    HostError::MemoryCeilingMismatch(msg.into())
}

fn invalid_data(msg: impl Into<String>) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, msg.into())
}

fn read_cg_text(dir: &Path, name: &str) -> Result<String, HostError> {
    fs::read_to_string(dir.join(name)).map_err(|e| unverified(format!("{name}: {e}")))
}

fn read_ceiling_text(dir: &Path, name: &str) -> Result<String, HostError> {
    fs::read_to_string(dir.join(name)).map_err(|e| ceiling_mismatch(format!("{name}: {e}")))
}

/// Probes unprivileged `systemd-run --user --scope` memory delegation and `cgroup.kill`.
pub fn probe_systemd_user_memory_delegation() -> Result<(), HostError> {
    let a = [
        "--user",
        "--scope",
        "--quiet",
        "-p",
        "Delegate=yes",
        "-p",
        "MemoryMax=67108864",
    ];
    let b = [
        "-p",
        "MemorySwapMax=0",
        "--",
        "/bin/sh",
        "-c",
        PROBE_CHECK_SCRIPT,
    ];
    let out = Command::new("systemd-run")
        .args(a)
        .args(b)
        .env_remove("KRINO_PROBE_CGROUP_DIR")
        .env_remove("LD_PRELOAD")
        .env_remove("LD_LIBRARY_PATH")
        .stdin(Stdio::null())
        .output()
        .map_err(|e| HostError::SystemdUnavailable(format!("systemd-run --user failed: {e}")))?;
    if out.status.success() {
        return Ok(());
    }
    let d = String::from_utf8_lossy(&out.stderr);
    let d = d.trim();
    let msg = if d.is_empty() {
        format!("systemd-run --user probe exited with {}", out.status)
    } else {
        format!("systemd-run --user probe exited with {}: {d}", out.status)
    };
    Err(HostError::MemoryDelegationMissing(msg))
}

fn read_cgroup_file(path: &str) -> io::Result<String> {
    fs::read_to_string(path)?
        .lines()
        .find_map(|l| l.strip_prefix("0::").map(str::trim))
        .filter(|p| !p.is_empty())
        .map(str::to_owned)
        .ok_or_else(|| io::Error::new(io::ErrorKind::NotFound, "missing 0:: cgroup v2 entry"))
}

pub fn read_self_cgroup_path() -> io::Result<String> {
    read_cgroup_file("/proc/self/cgroup")
}

pub fn read_pid_cgroup_path(pid: u32) -> io::Result<String> {
    read_cgroup_file(&format!("/proc/{pid}/cgroup"))
}

pub fn scope_unit_name(owner_pid: u32, job_id: JobId, seq: u64) -> String {
    format!("krino-job-{owner_pid}-{}-{seq}.scope", job_id.get())
}

pub fn verify_scope_path_lexical(unit: &str, cg: &str, self_cg: &str) -> Result<(), HostError> {
    if unit.is_empty() || unit.contains('/') || unit.contains("..") {
        return Err(unverified(format!("invalid unit name '{unit}'")));
    }
    if !cg.starts_with('/') || cg.contains("..") || cg.contains('\0') {
        return Err(unverified(format!("malformed cgroup path '{cg}'")));
    }
    if !cg.ends_with(&format!("/{unit}")) {
        return Err(unverified(format!("cgroup '{cg}' lacks '/{unit}'")));
    }
    if cg == self_cg {
        return Err(unverified(format!("cgroup '{cg}' equals self cgroup")));
    }
    Ok(())
}

/// Validates `reported_cg` against `unit_name`, `self_cg`, UID ownership,
/// `cgroup.procs` / `cgroup.kill`, optional `memory` delegation, and optional
/// `memory.max` / `memory.swap.max` ceilings.
pub fn verify_scope_path(
    unit_name: &str,
    reported_cg: &str,
    self_cg: &str,
    require_memory: bool,
    expected_hard_memory: Option<u64>,
) -> Result<PathBuf, HostError> {
    verify_scope_path_under(
        Path::new(CGROUP_ROOT),
        unit_name,
        reported_cg,
        self_cg,
        require_memory,
        expected_hard_memory,
    )
}

pub(crate) fn verify_scope_path_under(
    cgroup_root: &Path,
    unit_name: &str,
    reported_cg: &str,
    self_cg: &str,
    require_memory: bool,
    expected_hard_memory: Option<u64>,
) -> Result<PathBuf, HostError> {
    verify_scope_path_lexical(unit_name, reported_cg, self_cg)?;
    let dir = cgroup_root.join(reported_cg.trim_start_matches('/'));
    if dir.file_name().and_then(|n| n.to_str()) != Some(unit_name) {
        return Err(unverified("scope directory basename mismatch"));
    }
    let meta = fs::symlink_metadata(&dir).map_err(|e| unverified(format!("scope dir: {e}")))?;
    if !meta.is_dir() || meta.uid() != sys::current_uid() {
        return Err(unverified("scope dir ownership or type mismatch"));
    }
    for name in ["cgroup.procs", "cgroup.kill"] {
        let m = fs::symlink_metadata(dir.join(name))
            .map_err(|e| unverified(format!("missing {name}: {e}")))?;
        if !m.is_file() {
            return Err(unverified(format!("{name} is not a regular file")));
        }
    }
    if require_memory || expected_hard_memory.is_some() {
        let ctrls = read_cg_text(&dir, "cgroup.controllers")?;
        if !ctrls.split_whitespace().any(|c| c == "memory") {
            return Err(unverified("memory controller missing in scope"));
        }
    }
    if let Some(hard) = expected_hard_memory {
        let max_s = read_ceiling_text(&dir, "memory.max")?;
        let max_b = max_s
            .trim()
            .parse::<u64>()
            .map_err(|_| ceiling_mismatch(format!("non-numeric memory.max '{}'", max_s.trim())))?;
        if max_b > hard.saturating_add(65_536) {
            return Err(ceiling_mismatch(format!("memory.max {max_b} > {hard}")));
        }
        let swap_s = read_ceiling_text(&dir, "memory.swap.max")?;
        if swap_s.trim() != "0" {
            return Err(ceiling_mismatch(format!(
                "memory.swap.max '{}' != 0",
                swap_s.trim()
            )));
        }
    }
    Ok(dir)
}

/// Verified handle to a job-owned Linux cgroup v2 scope directory.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerifiedScope {
    unit_name: String,
    scope_dir: PathBuf,
}

impl VerifiedScope {
    pub fn verify(
        unit_name: String,
        reported_cg: &str,
        self_cg: &str,
        require_memory: bool,
        expected_hard: Option<u64>,
    ) -> Result<Self, HostError> {
        Self::verify_under(
            Path::new(CGROUP_ROOT),
            unit_name,
            reported_cg,
            self_cg,
            require_memory,
            expected_hard,
        )
    }

    pub(crate) fn verify_under(
        cgroup_root: &Path,
        unit_name: String,
        reported_cg: &str,
        self_cg: &str,
        require_memory: bool,
        expected_hard: Option<u64>,
    ) -> Result<Self, HostError> {
        let dir = verify_scope_path_under(
            cgroup_root,
            &unit_name,
            reported_cg,
            self_cg,
            require_memory,
            expected_hard,
        )?;
        Ok(Self {
            unit_name,
            scope_dir: dir,
        })
    }

    #[cfg(test)]
    pub(crate) fn for_test(unit_name: String, scope_dir: PathBuf) -> Self {
        Self {
            unit_name,
            scope_dir,
        }
    }

    pub fn unit_name(&self) -> &str {
        &self.unit_name
    }

    pub fn scope_dir(&self) -> &Path {
        &self.scope_dir
    }

    pub fn read_memory_current(&self) -> io::Result<u64> {
        fs::read_to_string(self.scope_dir.join("memory.current"))?
            .trim()
            .parse::<u64>()
            .map_err(|e| invalid_data(e.to_string()))
    }

    pub fn read_oom_kill_count(&self) -> io::Result<u64> {
        let raw = fs::read_to_string(self.scope_dir.join("memory.events"))?;
        match raw
            .lines()
            .find_map(|l| l.strip_prefix("oom_kill ").map(str::trim))
        {
            Some(v) => v.parse::<u64>().map_err(|e| invalid_data(e.to_string())),
            None => Ok(0),
        }
    }

    pub fn read_pids(&self) -> io::Result<Vec<u32>> {
        Ok(
            read_cgroup_optional_file(&self.scope_dir.join("cgroup.procs"))?
                .map(|r| r.lines().filter_map(|l| l.trim().parse().ok()).collect())
                .unwrap_or_default(),
        )
    }

    pub fn contains_pid(&self, pid: u32) -> io::Result<bool> {
        Ok(self.read_pids()?.contains(&pid))
    }

    /// Returns `true` when `cgroup.procs` is empty and `cgroup.events` reports `populated 0`.
    pub fn is_procs_empty(&self) -> io::Result<bool> {
        let Some(procs) = read_cgroup_optional_file(&self.scope_dir.join("cgroup.procs"))? else {
            return Ok(true);
        };
        if procs.lines().any(|l| !l.trim().is_empty()) {
            return Ok(false);
        }
        Ok(
            read_cgroup_optional_file(&self.scope_dir.join("cgroup.events"))?
                .and_then(|r| {
                    r.lines()
                        .find_map(|l| l.strip_prefix("populated ").map(str::to_owned))
                })
                .is_none_or(|v| v.trim() == "0"),
        )
    }

    /// Re-verifies basename and UID ownership, then writes `"1"` to `cgroup.kill`.
    pub fn kill_scope(&self) -> Result<(), HostError> {
        if self.scope_dir.file_name().and_then(|n| n.to_str()) != Some(self.unit_name.as_str()) {
            return Err(unverified("refusing cgroup.kill: basename mismatch"));
        }
        match fs::symlink_metadata(&self.scope_dir) {
            Ok(m) if m.is_dir() && m.uid() == sys::current_uid() => {}
            Ok(_) => return Err(unverified("refusing cgroup.kill: ownership/type mismatch")),
            Err(e) if is_cgroup_gone(&e) => return Ok(()),
            Err(e) => return Err(HostError::Io(e)),
        }
        match fs::write(self.scope_dir.join("cgroup.kill"), b"1") {
            Ok(()) => Ok(()),
            Err(e) if is_cgroup_gone(&e) => Ok(()),
            Err(e) => Err(HostError::Io(e)),
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StartInfo {
    pub worker_pid: u32,
    pub cgroup_path: String,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DoneInfo {
    pub exit_code: i32,
    pub killed_by_signal: bool,
    pub oom_kill: u64,
}

fn is_cgroup_gone(e: &io::Error) -> bool {
    e.kind() == io::ErrorKind::NotFound || e.raw_os_error() == Some(libc::ENODEV)
}

fn read_cgroup_optional_file(path: &Path) -> io::Result<Option<String>> {
    match fs::read_to_string(path) {
        Ok(content) => Ok(Some(content)),
        Err(e) if is_cgroup_gone(&e) => Ok(None),
        Err(e) => Err(e),
    }
}

fn read_optional_file(path: &Path) -> io::Result<Option<String>> {
    match fs::read_to_string(path) {
        Ok(content) => Ok(Some(content)),
        Err(e) if e.kind() == io::ErrorKind::NotFound => Ok(None),
        Err(e) => Err(e),
    }
}

pub fn read_start_file(path: &Path) -> io::Result<Option<StartInfo>> {
    let Some(raw) = read_optional_file(path)? else {
        return Ok(None);
    };
    let pid = raw
        .lines()
        .find_map(|l| l.strip_prefix("pid="))
        .and_then(|v| v.trim().parse().ok());
    let cg = raw
        .lines()
        .find_map(|l| l.strip_prefix("cgroup="))
        .map(|v| v.trim().to_owned());
    match (pid, cg) {
        (Some(worker_pid), Some(cgroup_path)) if !cgroup_path.is_empty() => Ok(Some(StartInfo {
            worker_pid,
            cgroup_path,
        })),
        _ => Err(invalid_data("malformed start file")),
    }
}

pub fn read_done_file(path: &Path) -> io::Result<Option<DoneInfo>> {
    let Some(raw) = read_optional_file(path)? else {
        return Ok(None);
    };
    let rc = raw
        .lines()
        .find_map(|l| l.strip_prefix("rc="))
        .and_then(|v| v.trim().parse().ok());
    let sig = raw
        .lines()
        .find_map(|l| l.strip_prefix("sig="))
        .is_some_and(|v| !v.trim().is_empty());
    let oom = raw
        .lines()
        .find_map(|l| l.strip_prefix("oom_kill="))
        .and_then(|v| v.trim().parse().ok())
        .unwrap_or(0);
    let exit_code = rc.ok_or_else(|| invalid_data("malformed done file"))?;
    Ok(Some(DoneInfo {
        exit_code,
        killed_by_signal: sig,
        oom_kill: oom,
    }))
}
