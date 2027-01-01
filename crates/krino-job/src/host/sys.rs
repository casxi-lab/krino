//! Narrow Linux system-call wrappers for the host job backend.
//!
//! This is the only module in `krino-job` permitted to use `unsafe`.

#![cfg(target_os = "linux")]

use std::os::fd::{AsFd, AsRawFd, BorrowedFd, FromRawFd, OwnedFd, RawFd};
use std::{fs, io};

pub const SIGNAL_TERM: i32 = libc::SIGTERM;
pub const SIGNAL_KILL: i32 = libc::SIGKILL;
pub const O_NOFOLLOW_FLAG: i32 = libc::O_NOFOLLOW;
pub const O_NONBLOCK_FLAG: i32 = libc::O_NONBLOCK;
pub const ELOOP_ERRNO: i32 = libc::ELOOP;

fn invalid(msg: &'static str) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidInput, msg)
}

fn check_zero(rc: libc::c_int) -> io::Result<()> {
    (rc == 0).then_some(()).ok_or_else(io::Error::last_os_error)
}

fn to_pid_t(id: u32) -> io::Result<libc::pid_t> {
    libc::pid_t::try_from(id).map_err(|_| invalid("process id out of range"))
}

fn current_pgrp() -> libc::pid_t {
    // SAFETY: `getpgrp` takes no pointers and always succeeds on Linux.
    #[allow(unsafe_code)]
    unsafe {
        libc::getpgrp()
    }
}

fn validate_owned_pgid(pgid: u32) -> io::Result<libc::pid_t> {
    let raw = to_pid_t(pgid)?;
    if pgid <= 1 || pgid == std::process::id() || raw == current_pgrp() {
        return Err(invalid("refusing to target invalid or self pgid"));
    }
    Ok(raw)
}

pub fn enable_child_subreaper() -> io::Result<()> {
    // SAFETY: `PR_SET_CHILD_SUBREAPER` accepts integer arguments only.
    #[allow(unsafe_code)]
    let rc = unsafe { libc::prctl(libc::PR_SET_CHILD_SUBREAPER, 1 as libc::c_ulong, 0, 0, 0) };
    check_zero(rc)
}

/// Owned Linux `pidfd` guarding against PID reuse when signaling or polling.
#[derive(Debug)]
pub struct PidFd {
    fd: OwnedFd,
}

impl PidFd {
    pub fn open(pid: u32) -> io::Result<Self> {
        if pid == 0 || pid == std::process::id() {
            return Err(invalid("refusing pidfd for pid 0 or self"));
        }
        let raw_pid = to_pid_t(pid)?;
        // SAFETY: `SYS_pidfd_open` takes a validated positive PID and flags 0.
        #[allow(unsafe_code)]
        let raw_fd = unsafe { libc::syscall(libc::SYS_pidfd_open, raw_pid, 0 as libc::c_uint) };
        if raw_fd < 0 {
            return Err(io::Error::last_os_error());
        }
        let fd_i32 = RawFd::try_from(raw_fd)
            .map_err(|_| io::Error::new(io::ErrorKind::InvalidData, "pidfd out of range"))?;
        // SAFETY: `fd_i32` was just returned non-negative by `pidfd_open`.
        #[allow(unsafe_code)]
        let fd = unsafe { OwnedFd::from_raw_fd(fd_i32) };
        Ok(Self { fd })
    }

    pub fn send_signal(&self, sig: i32) -> io::Result<()> {
        let null_si = std::ptr::null::<libc::siginfo_t>();
        // SAFETY: `self.fd` is a valid open `pidfd`; null `siginfo_t` requests kernel default.
        #[allow(unsafe_code)]
        let rc = unsafe {
            libc::syscall(
                libc::SYS_pidfd_send_signal,
                self.fd.as_raw_fd(),
                sig,
                null_si,
                0 as libc::c_uint,
            )
        };
        (rc == 0).then_some(()).ok_or_else(io::Error::last_os_error)
    }

    pub fn as_fd(&self) -> BorrowedFd<'_> {
        self.fd.as_fd()
    }
}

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
    (rc >= 0).then_some(()).ok_or_else(io::Error::last_os_error)
}

pub fn signal_owned_pgrp(pgid: u32, sig: i32) -> io::Result<()> {
    let raw = validate_owned_pgid(pgid)?;
    // SAFETY: `raw` is validated `> 1` and distinct from self/current pgrp; `killpg` uses no pointers.
    #[allow(unsafe_code)]
    let rc = unsafe { libc::killpg(raw, sig) };
    check_zero(rc)
}

pub fn is_pgrp_empty(pgid: u32) -> io::Result<bool> {
    let raw = validate_owned_pgid(pgid)?;
    // SAFETY: `raw` is validated `> 1` and distinct from self/current pgrp; signal 0 probes existence.
    #[allow(unsafe_code)]
    if unsafe { libc::killpg(raw, 0) } == 0 {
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

pub fn reap_owned_pgrp(pgid: u32) -> io::Result<usize> {
    let target = -validate_owned_pgid(pgid)?;
    let (mut reaped, mut status) = (0usize, 0 as libc::c_int);
    loop {
        // SAFETY: `target < -1` targets strictly `pgid`; `&mut status` is valid stack storage.
        #[allow(unsafe_code)]
        let w = unsafe { libc::waitpid(target, &mut status, libc::WNOHANG) };
        if w > 0 {
            reaped = reaped.saturating_add(1);
        } else if w == 0 {
            return Ok(reaped);
        } else {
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
}

pub fn is_esrch(err: &io::Error) -> bool {
    err.raw_os_error() == Some(libc::ESRCH)
}

pub fn is_echild(err: &io::Error) -> bool {
    err.raw_os_error() == Some(libc::ECHILD)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum WaitExit {
    Exited(i32),
    Signaled { signal: i32, core_dumped: bool },
}

fn decode_wait_status(status: libc::c_int) -> Option<WaitExit> {
    if libc::WIFEXITED(status) {
        Some(WaitExit::Exited(libc::WEXITSTATUS(status)))
    } else if libc::WIFSIGNALED(status) {
        Some(WaitExit::Signaled {
            signal: libc::WTERMSIG(status),
            core_dumped: libc::WCOREDUMP(status),
        })
    } else {
        None
    }
}

pub fn peek_child_exited(pid: u32) -> io::Result<bool> {
    if pid == 0 {
        return Err(invalid("pid must be non-zero"));
    }
    let _ = to_pid_t(pid)?;
    let opts = libc::WEXITED | libc::WNOHANG | libc::WNOWAIT;
    loop {
        // SAFETY: `siginfo_t` is a C POD union struct where zero initialization is valid.
        #[allow(unsafe_code)]
        let mut info: libc::siginfo_t = unsafe { std::mem::zeroed() };
        // SAFETY: `P_PID` with validated positive `pid` and writable `&mut info` peeks exit status.
        #[allow(unsafe_code)]
        let rc = unsafe { libc::waitid(libc::P_PID, pid, &mut info, opts) };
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

pub fn try_wait_pid(pid: u32) -> io::Result<Option<WaitExit>> {
    if pid == 0 {
        return Err(invalid("pid must be non-zero"));
    }
    let raw = to_pid_t(pid)?;
    let mut status: libc::c_int = 0;
    loop {
        // SAFETY: `raw` is positive and `&mut status` is valid stack storage.
        #[allow(unsafe_code)]
        let w = unsafe { libc::waitpid(raw, &mut status, libc::WNOHANG) };
        if w == 0 {
            return Ok(None);
        }
        if w > 0 {
            return Ok(decode_wait_status(status));
        }
        let err = io::Error::last_os_error();
        if err.kind() != io::ErrorKind::Interrupted {
            return Err(err);
        }
    }
}

fn read_proc_opt(path: String) -> io::Result<Option<String>> {
    match fs::read_to_string(path) {
        Ok(c) => Ok(Some(c)),
        Err(e) if e.kind() == io::ErrorKind::NotFound => Ok(None),
        Err(e) => Err(e),
    }
}

fn is_ppid_self(pid: u32) -> io::Result<bool> {
    Ok(read_proc_opt(format!("/proc/{pid}/status"))?.and_then(|s| {
        s.lines()
            .find_map(|l| l.strip_prefix("PPid:"))
            .and_then(|v| v.trim().parse::<u32>().ok())
    }) == Some(std::process::id()))
}

fn reap_verified_child(pid: u32) -> io::Result<bool> {
    match try_wait_pid(pid) {
        Ok(Some(_)) => Ok(true),
        Ok(None) => Ok(false),
        Err(e) if is_echild(&e) => Ok(false),
        Err(e) => Err(e),
    }
}

pub fn reap_adopted_child_if_owned(pid: u32) -> io::Result<bool> {
    if pid == 0 || pid == std::process::id() {
        return Err(invalid("refusing to reap pid 0 or self"));
    }
    if is_ppid_self(pid)? {
        reap_verified_child(pid)
    } else {
        Ok(false)
    }
}

/// Non-blockingly reaps adopted child `pid` only if `PPid == std::process::id()`
/// AND `/proc/<pid>/cgroup` belongs to `unit`. Returns `Ok(true)` if the child
/// is still owned in `unit` and not yet reaped (caller may retry briefly).
pub fn reap_adopted_child_in_unit(pid: u32, unit: &str) -> io::Result<bool> {
    if pid == 0 || pid == std::process::id() || unit.is_empty() {
        return Err(invalid("refusing to reap invalid pid or empty unit"));
    }
    if !is_ppid_self(pid)? {
        return Ok(false);
    }
    let Some(cg) = read_proc_opt(format!("/proc/{pid}/cgroup"))? else {
        return Ok(false);
    };
    let (suf, nest) = (format!("/{unit}"), format!("/{unit}/"));
    let in_unit = cg
        .lines()
        .find_map(|l| l.strip_prefix("0::").map(str::trim))
        .is_some_and(|p| {
            let base = p.strip_suffix(" (deleted)").unwrap_or(p);
            base.ends_with(&suf) || base.contains(&nest)
        });
    if !in_unit || reap_verified_child(pid)? {
        return Ok(false);
    }
    is_ppid_self(pid)
}

#[derive(Clone, Copy, Debug)]
pub struct PollEntry<'a> {
    pub fd: BorrowedFd<'a>,
    pub readable: bool,
    pub hangup: bool,
    pub error: bool,
}

impl<'a> PollEntry<'a> {
    pub const fn new(fd: BorrowedFd<'a>) -> Self {
        Self {
            fd,
            readable: false,
            hangup: false,
            error: false,
        }
    }
}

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
    for (entry, p) in entries.iter_mut().zip(&raw) {
        entry.readable = (p.revents & libc::POLLIN) != 0;
        entry.hangup = (p.revents & libc::POLLHUP) != 0;
        entry.error = (p.revents & (libc::POLLERR | libc::POLLNVAL)) != 0;
    }
    usize::try_from(rc).map_err(|_| io::Error::new(io::ErrorKind::InvalidData, "negative poll rc"))
}

pub fn current_uid() -> u32 {
    // SAFETY: `geteuid` takes no pointers and always succeeds on Linux.
    #[allow(unsafe_code)]
    unsafe {
        libc::geteuid()
    }
}

/// Computes the desired `RLIMIT_CORE` byte ceiling and optional caveat for
/// spawned workers.
///
/// Per Linux `core(5)`, `RLIMIT_CORE = 0` is ignored when
/// `/proc/sys/kernel/core_pattern` pipes core dumps to a program (`|...`),
/// whereas Linux kernel `fs/coredump.c` aborts piped core dumps on the
/// `limit == 1` sentinel. When `core_pattern` starts with `|` and the parent
/// process hard `RLIMIT_CORE` is at least 1 byte, returns `(1, None)`; when
/// `core_pattern` is piped while parent hard `RLIMIT_CORE == 0`, returns
/// `(0, Some(caveat))`. If `/proc/sys/kernel/core_pattern` cannot be read or
/// starts with `@` (socket target), returns `(0, Some(caveat))`. Otherwise
/// returns `(0, None)`.
pub fn desired_no_core_rlimit() -> (u64, Option<&'static str>) {
    const READ_ERR_CAVEAT: &str =
        "unable to read /proc/sys/kernel/core_pattern; core-dump suppression cannot be verified";
    const SOCKET_CAVEAT: &str =
        "core_pattern uses '@' socket target; RLIMIT_CORE=0 suppression is not guaranteed";
    const PIPED_ZERO_CAVEAT: &str = "piped core_pattern with parent hard RLIMIT_CORE=0 cannot raise limit to 1; \
         Linux still invokes the piped core handler, so no-core-file is not guaranteed";
    let Ok(pattern) = fs::read_to_string("/proc/sys/kernel/core_pattern") else {
        return (0, Some(READ_ERR_CAVEAT));
    };
    if pattern.starts_with('@') {
        return (0, Some(SOCKET_CAVEAT));
    }
    if !pattern.starts_with('|') {
        return (0, None);
    }
    // SAFETY: `libc::rlimit` is a plain C POD struct valid when zeroed.
    #[allow(unsafe_code)]
    let mut lim: libc::rlimit = unsafe { std::mem::zeroed() };
    // SAFETY: `RLIMIT_CORE` is valid and `&mut lim` points to writable stack storage.
    #[allow(unsafe_code)]
    let rc = unsafe { libc::getrlimit(libc::RLIMIT_CORE, &mut lim) };
    if rc == 0 && lim.rlim_max >= 1 {
        (1, None)
    } else {
        (0, Some(PIPED_ZERO_CAVEAT))
    }
}

/// Installs an async-signal-safe `pre_exec` hook setting both soft and hard
/// `RLIMIT_CORE` to `limit_bytes` via `setrlimit(2)`.
pub fn configure_no_core_dump(cmd: &mut std::process::Command, limit_bytes: u64) {
    use std::os::unix::process::CommandExt;
    let rlim = libc::rlimit {
        rlim_cur: limit_bytes,
        rlim_max: limit_bytes,
    };
    // SAFETY: `setrlimit` is async-signal-safe and accesses only stack POD data.
    #[allow(unsafe_code)]
    unsafe {
        cmd.pre_exec(move || {
            let rc = libc::setrlimit(libc::RLIMIT_CORE, &rlim);
            if rc == 0 {
                Ok(())
            } else {
                Err(io::Error::last_os_error())
            }
        });
    }
}
