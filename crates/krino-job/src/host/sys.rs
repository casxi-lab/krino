//! Narrow Linux system-call wrappers for the host job backend.
//!
//! This is the only module in `krino-job` permitted to use `unsafe`. Every
//! public item exposes a safe interface with explicit input validation.

#![cfg(target_os = "linux")]

use std::io;
use std::os::fd::{AsRawFd, FromRawFd, OwnedFd, RawFd};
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

    /// Returns the raw file descriptor for readiness polling.
    pub fn as_raw_fd(&self) -> RawFd {
        self.fd.as_raw_fd()
    }
}

/// Sets `O_NONBLOCK` on an open file descriptor.
pub fn set_nonblocking(fd: RawFd) -> io::Result<()> {
    // SAFETY: `F_GETFL` reads descriptor flags without pointer access.
    #[allow(unsafe_code)]
    let flags = unsafe { libc::fcntl(fd, libc::F_GETFL) };
    if flags < 0 {
        return Err(io::Error::last_os_error());
    }
    // SAFETY: `F_SETFL` writes updated flags with `O_NONBLOCK`.
    #[allow(unsafe_code)]
    let rc = unsafe { libc::fcntl(fd, libc::F_SETFL, flags | libc::O_NONBLOCK) };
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
        cmd.pre_exec(|| {
            // SAFETY: `setpgid(0, 0)` is async-signal-safe and affects only the child.
            let rc = unsafe { libc::setpgid(0, 0) };
            check_zero(rc)
        });
    }
}

/// Sends `sig` to a worker-owned process group, rejecting PGIDs `<= 1` or self.
pub fn signal_owned_pgrp(pgid: u32, sig: i32) -> io::Result<()> {
    if pgid <= 1 || pgid == std::process::id() {
        return Err(invalid("refusing to signal invalid or self pgid"));
    }
    let raw_pgid = to_pid_t(pgid)?;
    // SAFETY: `raw_pgid` is validated `> 1` and distinct from self; `killpg` uses no pointers.
    #[allow(unsafe_code)]
    let rc = unsafe { libc::killpg(raw_pgid, sig) };
    check_zero(rc)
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

/// Non-blockingly reaps any exited child or adopted descendant (`ECHILD` -> `Ok(None)`).
pub fn try_wait_any_adopted() -> io::Result<Option<(u32, WaitExit)>> {
    let mut status: libc::c_int = 0;
    loop {
        // SAFETY: `-1` waits for any child and writes into valid stack storage `&mut status`.
        #[allow(unsafe_code)]
        let waited = unsafe { libc::waitpid(-1, &mut status, libc::WNOHANG) };
        if waited == 0 {
            return Ok(None);
        }
        if waited > 0 {
            let pid = u32::try_from(waited)
                .map_err(|_| io::Error::new(io::ErrorKind::InvalidData, "negative pid"))?;
            if let Some(exit) = decode_wait_status(status) {
                return Ok(Some((pid, exit)));
            }
            continue;
        }
        let err = io::Error::last_os_error();
        if err.kind() == io::ErrorKind::Interrupted {
            continue;
        }
        return if is_echild(&err) { Ok(None) } else { Err(err) };
    }
}

/// Safe descriptor readiness entry passed to [`poll_fds`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PollEntry {
    pub fd: RawFd,
    pub readable: bool,
    pub hangup: bool,
    pub error: bool,
}

impl PollEntry {
    /// Creates an entry watching `fd`.
    pub const fn new(fd: RawFd) -> Self {
        Self {
            fd,
            readable: false,
            hangup: false,
            error: false,
        }
    }
}

/// Polls `entries` for readiness up to `timeout_ms` milliseconds.
pub fn poll_fds(entries: &mut [PollEntry], timeout_ms: i32) -> io::Result<usize> {
    if entries.is_empty() {
        return Ok(0);
    }
    let mut raw: Vec<libc::pollfd> = entries
        .iter()
        .map(|e| libc::pollfd {
            fd: e.fd,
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
