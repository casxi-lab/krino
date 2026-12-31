//! Narrow Linux system-call wrappers for the host job backend.
//!
//! This is the only module in `krino-job` permitted to use `unsafe`. Every
//! public item exposes a safe interface with explicit input validation.

#![cfg(target_os = "linux")]

use std::fs;
use std::io;
use std::os::fd::{AsFd, AsRawFd, BorrowedFd, FromRawFd, OwnedFd, RawFd};
use std::os::unix::process::CommandExt;
use std::process::Command;

/// POSIX `SIGTERM` signal number for cooperative stop requests.
pub const SIGNAL_TERM: i32 = libc::SIGTERM;

/// POSIX `SIGKILL` signal number for forced termination.
pub const SIGNAL_KILL: i32 = libc::SIGKILL;

fn invalid(msg: &'static str) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidInput, msg)
}

fn check_zero(rc: libc::c_int) -> io::Result<()> {
    if rc == 0 {
        Ok(())
    } else {
        Err(io::Error::last_os_error())
    }
}

fn to_pid_t(id: u32) -> io::Result<libc::pid_t> {
    libc::pid_t::try_from(id).map_err(|_| invalid("process id out of range"))
}

fn validate_owned_pgid(pgid: u32) -> io::Result<libc::pid_t> {
    if pgid <= 1 || pgid == std::process::id() {
        return Err(invalid("refusing to target invalid or self pgid"));
    }
    to_pid_t(pgid)
}

/// Enables `PR_SET_CHILD_SUBREAPER` so orphaned descendants reparent here.
pub fn enable_child_subreaper() -> io::Result<()> {
    const ONE: libc::c_ulong = 1;
    const ZERO: libc::c_ulong = 0;
    // SAFETY: `PR_SET_CHILD_SUBREAPER` accepts integer arguments only.
    #[allow(unsafe_code)]
    let rc = unsafe { libc::prctl(libc::PR_SET_CHILD_SUBREAPER, ONE, ZERO, ZERO, ZERO) };
    check_zero(rc)
}

/// Owned Linux `pidfd` guarding against PID reuse when signaling or polling.
#[derive(Debug)]
pub struct PidFd {
    fd: OwnedFd,
}

impl PidFd {
    /// Opens a `pidfd` for `pid`, rejecting `0` and the current process PID.
    pub fn open(pid: u32) -> io::Result<Self> {
        if pid == 0 || pid == std::process::id() {
            return Err(invalid("refusing pidfd for pid 0 or self"));
        }
        let raw_pid = to_pid_t(pid)?;
        const FLAGS: libc::c_uint = 0;
        // SAFETY: `SYS_pidfd_open` takes a validated positive PID and flags 0.
        #[allow(unsafe_code)]
        let raw_fd = unsafe { libc::syscall(libc::SYS_pidfd_open, raw_pid, FLAGS) };
        if raw_fd < 0 {
            return Err(io::Error::last_os_error());
        }
        let fd_i32 = RawFd::try_from(raw_fd)
            .map_err(|_| io::Error::new(io::ErrorKind::InvalidData, "pidfd out of range"))?;
        // SAFETY: `fd_i32` was just returned non-negative by `pidfd_open`.
        #[allow(unsafe_code)]
        let owned = unsafe { OwnedFd::from_raw_fd(fd_i32) };
        Ok(Self { fd: owned })
    }

    /// Sends `sig` to the process referenced by this `pidfd`.
    pub fn send_signal(&self, sig: i32) -> io::Result<()> {
        const FLAGS: libc::c_uint = 0;
        // SAFETY: `self.fd` is a valid open `pidfd`; null `siginfo_t` requests kernel default.
        #[allow(unsafe_code)]
        let rc = unsafe {
            libc::syscall(
                libc::SYS_pidfd_send_signal,
                self.fd.as_raw_fd(),
                sig,
                std::ptr::null::<libc::siginfo_t>(),
                FLAGS,
            )
        };
        if rc == 0 {
            Ok(())
        } else {
            Err(io::Error::last_os_error())
        }
    }

    /// Returns a borrowed descriptor for readiness polling.
    pub fn as_fd(&self) -> BorrowedFd<'_> {
        self.fd.as_fd()
    }
}

/// Sets `O_NONBLOCK` on an open borrowed file descriptor.
pub fn set_nonblocking(fd: BorrowedFd<'_>) -> io::Result<()> {
    let raw = fd.as_raw_fd();
    // SAFETY: `F_GETFL` reads descriptor flags without pointer access.
    #[allow(unsafe_code)]
    let flags = unsafe { libc::fcntl(raw, libc::F_GETFL) };
    if flags < 0 {
        return Err(io::Error::last_os_error());
    }
    // SAFETY: `F_SETFL` writes updated flags with `O_NONBLOCK`.
    #[allow(unsafe_code)]
    let rc = unsafe { libc::fcntl(raw, libc::F_SETFL, flags | libc::O_NONBLOCK) };
    if rc < 0 {
        Err(io::Error::last_os_error())
    } else {
        Ok(())
    }
}

/// Configures `cmd` to place the child in a fresh process group (`PGID == PID`).
pub fn configure_child_new_pgrp(cmd: &mut Command) {
    // SAFETY: `pre_exec` runs between `fork` and `exec` and invokes only
    // async-signal-safe `libc::setpgid(0, 0)` without allocation or locks.
    #[allow(unsafe_code)]
    unsafe {
        cmd.pre_exec(|| check_zero(libc::setpgid(0, 0)));
    }
}

/// Sends `sig` to a worker-owned process group, rejecting PGIDs `<= 1` or self.
pub fn signal_owned_pgrp(pgid: u32, sig: i32) -> io::Result<()> {
    let raw_pgid = validate_owned_pgid(pgid)?;
    // SAFETY: `raw_pgid` is validated `> 1` and distinct from self; `killpg` uses no pointers.
    #[allow(unsafe_code)]
    let rc = unsafe { libc::killpg(raw_pgid, sig) };
    check_zero(rc)
}

/// Returns `Ok(true)` when process group `pgid` has no live or zombie members
/// (`killpg(pgid, 0)` reports `ESRCH`), rejecting PGIDs `<= 1` or self.
pub fn is_pgrp_empty(pgid: u32) -> io::Result<bool> {
    let raw_pgid = validate_owned_pgid(pgid)?;
    // SAFETY: `raw_pgid` is validated `> 1` and distinct from self; signal 0 probes existence only.
    #[allow(unsafe_code)]
    let rc = unsafe { libc::killpg(raw_pgid, 0) };
    if rc == 0 {
        return Ok(false);
    }
    let err = io::Error::last_os_error();
    if is_esrch(&err) {
        Ok(true)
    } else if err.raw_os_error() == Some(libc::EPERM) {
        Ok(false)
    } else {
        Err(err)
    }
}

/// Non-blockingly reaps exited descendants belonging strictly to `pgid`
/// (`waitpid(-pgid, ..., WNOHANG)`). Call only after the group leader is reaped.
pub fn reap_owned_pgrp(pgid: u32) -> io::Result<usize> {
    let raw_pgid = validate_owned_pgid(pgid)?;
    let target = -raw_pgid;
    let mut reaped = 0usize;
    let mut status: libc::c_int = 0;
    loop {
        // SAFETY: `target < -1` targets strictly process group `pgid`; `&mut status` is valid stack storage.
        #[allow(unsafe_code)]
        let waited = unsafe { libc::waitpid(target, &mut status, libc::WNOHANG) };
        if waited > 0 {
            reaped = reaped.saturating_add(1);
            continue;
        }
        if waited == 0 {
            return Ok(reaped);
        }
        let err = io::Error::last_os_error();
        if err.kind() == io::ErrorKind::Interrupted {
            continue;
        }
        return if is_echild(&err) {
            Ok(reaped)
        } else {
            Err(err)
        };
    }
}

/// Returns `true` when `err` corresponds to Linux `ESRCH`.
pub fn is_esrch(err: &io::Error) -> bool {
    err.raw_os_error() == Some(libc::ESRCH)
}

/// Returns `true` when `err` corresponds to Linux `ECHILD`.
pub fn is_echild(err: &io::Error) -> bool {
    err.raw_os_error() == Some(libc::ECHILD)
}

/// Decoded termination status from `waitpid`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum WaitExit {
    Exited(i32),
    Signaled(i32),
}

fn decode_wait_status(status: libc::c_int) -> Option<WaitExit> {
    if libc::WIFEXITED(status) {
        Some(WaitExit::Exited(libc::WEXITSTATUS(status)))
    } else if libc::WIFSIGNALED(status) {
        Some(WaitExit::Signaled(libc::WTERMSIG(status)))
    } else {
        None
    }
}

/// Non-blockingly checks whether child `pid` has exited without reaping it
/// (`WNOWAIT`), keeping its PID/PGID pinned until explicit reap.
pub fn peek_child_exited(pid: u32) -> io::Result<bool> {
    if pid == 0 {
        return Err(invalid("pid must be non-zero"));
    }
    let _ = to_pid_t(pid)?;
    loop {
        // SAFETY: `siginfo_t` is a C POD union struct where zero initialization is valid.
        #[allow(unsafe_code)]
        let mut info: libc::siginfo_t = unsafe { std::mem::zeroed() };
        // SAFETY: `P_PID` with validated positive `pid` and writable `&mut info` peeks exit status.
        #[allow(unsafe_code)]
        let rc = unsafe {
            libc::waitid(
                libc::P_PID,
                pid,
                &mut info,
                libc::WEXITED | libc::WNOHANG | libc::WNOWAIT,
            )
        };
        if rc == 0 {
            // SAFETY: `waitid` succeeded; `si_pid` is initialized (`0` if child has not exited).
            #[allow(unsafe_code)]
            let si_pid = unsafe { info.si_pid() };
            return Ok(si_pid != 0);
        }
        let err = io::Error::last_os_error();
        if err.kind() != io::ErrorKind::Interrupted {
            return Err(err);
        }
    }
}

/// Non-blockingly attempts to reap child process `pid`.
pub fn try_wait_pid(pid: u32) -> io::Result<Option<WaitExit>> {
    if pid == 0 {
        return Err(invalid("pid must be non-zero"));
    }
    let raw_pid = to_pid_t(pid)?;
    let mut status: libc::c_int = 0;
    loop {
        // SAFETY: `raw_pid` is positive and `&mut status` is valid stack storage.
        #[allow(unsafe_code)]
        let waited = unsafe { libc::waitpid(raw_pid, &mut status, libc::WNOHANG) };
        if waited == 0 {
            return Ok(None);
        }
        if waited > 0 {
            return Ok(decode_wait_status(status));
        }
        let err = io::Error::last_os_error();
        if err.kind() != io::ErrorKind::Interrupted {
            return Err(err);
        }
    }
}

/// Non-blockingly reaps a known adopted child `pid` only after confirming via
/// `/proc/<pid>/status` that `PPid == std::process::id()`. Never signals.
pub fn reap_adopted_child_if_owned(pid: u32) -> io::Result<bool> {
    if pid == 0 || pid == std::process::id() {
        return Err(invalid("refusing to reap pid 0 or self"));
    }
    let status = match fs::read_to_string(format!("/proc/{pid}/status")) {
        Ok(content) => content,
        Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(false),
        Err(e) => return Err(e),
    };
    let ppid = status
        .lines()
        .find_map(|line| line.strip_prefix("PPid:"))
        .and_then(|val| val.trim().parse::<u32>().ok());
    if ppid != Some(std::process::id()) {
        return Ok(false);
    }
    match try_wait_pid(pid) {
        Ok(Some(_)) => Ok(true),
        Ok(None) => Ok(false),
        Err(e) if is_echild(&e) => Ok(false),
        Err(e) => Err(e),
    }
}

/// Safe descriptor readiness entry passed to [`poll_fds`].
#[derive(Clone, Copy, Debug)]
pub struct PollEntry<'a> {
    pub fd: BorrowedFd<'a>,
    pub readable: bool,
    pub hangup: bool,
    pub error: bool,
}

impl<'a> PollEntry<'a> {
    /// Creates an entry watching `fd`.
    pub const fn new(fd: BorrowedFd<'a>) -> Self {
        Self {
            fd,
            readable: false,
            hangup: false,
            error: false,
        }
    }
}

/// Polls `entries` for readiness up to `timeout_ms` milliseconds.
pub fn poll_fds(entries: &mut [PollEntry<'_>], timeout_ms: i32) -> io::Result<usize> {
    if entries.is_empty() {
        return Ok(0);
    }
    let mut raw: Vec<libc::pollfd> = entries
        .iter()
        .map(|e| libc::pollfd {
            fd: e.fd.as_raw_fd(),
            events: libc::POLLIN,
            revents: 0,
        })
        .collect();
    let nfds = libc::nfds_t::try_from(raw.len()).map_err(|_| invalid("too many poll fds"))?;
    // SAFETY: `raw` holds `nfds` initialized `libc::pollfd` entries for the call duration.
    #[allow(unsafe_code)]
    let rc = unsafe { libc::poll(raw.as_mut_ptr(), nfds, timeout_ms) };
    if rc < 0 {
        let err = io::Error::last_os_error();
        return if err.kind() == io::ErrorKind::Interrupted {
            Ok(0)
        } else {
            Err(err)
        };
    }
    for (entry, pollfd) in entries.iter_mut().zip(raw.iter()) {
        let rev = pollfd.revents;
        entry.readable = (rev & libc::POLLIN) != 0;
        entry.hangup = (rev & libc::POLLHUP) != 0;
        entry.error = (rev & (libc::POLLERR | libc::POLLNVAL)) != 0;
    }
    usize::try_from(rc).map_err(|_| io::Error::new(io::ErrorKind::InvalidData, "negative poll rc"))
}

/// Returns the effective UID of the current process.
pub fn current_uid() -> u32 {
    // SAFETY: `geteuid` takes no pointers and always succeeds on Linux.
    #[allow(unsafe_code)]
    let uid = unsafe { libc::geteuid() };
    uid
}
