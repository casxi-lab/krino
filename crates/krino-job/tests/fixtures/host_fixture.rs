//! Controlled Linux host worker fixture binary used by `krino-job` integration
//! tests to exercise cooperative stops, forced kills, output floods, sibling
//! streams, soft/hard memory limits, OOM kills, `setsid` escapes, background
//! descendant sweeping, and worker budget environment propagation.

#![forbid(unsafe_code)]

use std::env;
use std::fs;
use std::hint::black_box;
use std::io::{self, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode, Stdio};
use std::thread;
use std::time::{Duration, Instant};

const SAFETY_MAX_RUN: Duration = Duration::from_secs(60);

struct Cli {
    mode: String,
    stderr_too: bool,
    silent: bool,
    bytes: usize,
    pid_file: Option<PathBuf>,
    stop_file: Option<PathBuf>,
    out_file: Option<PathBuf>,
    step_ms: u64,
    exit_code: u8,
    forwarded: Vec<String>,
}

fn parse_cli() -> Result<Cli, String> {
    let mut args = env::args().skip(1);
    let mut mode: Option<String> = None;
    let mut stderr_too = false;
    let mut silent = false;
    let mut bytes: usize = 0;
    let mut pid_file: Option<PathBuf> = None;
    let mut stop_file: Option<PathBuf> = None;
    let mut out_file: Option<PathBuf> = None;
    let mut step_ms: u64 = 40;
    let mut exit_code: u8 = 0;
    let mut forwarded = Vec::new();

    while let Some(arg) = args.next() {
        match arg.as_str() {
            "--mode" => {
                mode = Some(
                    args.next()
                        .ok_or_else(|| "missing value for --mode".to_owned())?,
                );
            }
            "--stderr-too" => stderr_too = true,
            "--silent" => silent = true,
            "--bytes" => {
                let val = args
                    .next()
                    .ok_or_else(|| "missing value for --bytes".to_owned())?;
                bytes = val
                    .parse::<usize>()
                    .map_err(|_| format!("invalid --bytes '{val}'"))?;
            }
            "--pid-file" => {
                let path = args
                    .next()
                    .ok_or_else(|| "missing value for --pid-file".to_owned())?;
                pid_file = Some(PathBuf::from(path));
            }
            "--stop-file" => {
                let path = args
                    .next()
                    .ok_or_else(|| "missing value for --stop-file".to_owned())?;
                stop_file = Some(PathBuf::from(path));
            }
            "--out-file" => {
                let path = args
                    .next()
                    .ok_or_else(|| "missing value for --out-file".to_owned())?;
                out_file = Some(PathBuf::from(path));
            }
            "--step-ms" => {
                let val = args
                    .next()
                    .ok_or_else(|| "missing value for --step-ms".to_owned())?;
                step_ms = val
                    .parse::<u64>()
                    .map_err(|_| format!("invalid --step-ms '{val}'"))?;
            }
            "--exit-code" => {
                let val = args
                    .next()
                    .ok_or_else(|| "missing value for --exit-code".to_owned())?;
                exit_code = val
                    .parse::<u8>()
                    .map_err(|_| format!("invalid --exit-code '{val}'"))?;
            }
            other => forwarded.push(other.to_owned()),
        }
    }

    let mode = mode.ok_or_else(|| "missing required --mode argument".to_owned())?;
    Ok(Cli {
        mode,
        stderr_too,
        silent,
        bytes,
        pid_file,
        stop_file,
        out_file,
        step_ms,
        exit_code,
        forwarded,
    })
}

fn run_ok(cli: &Cli) -> ExitCode {
    if let Some(path) = &cli.pid_file {
        let _ = write_pid_atomically(path);
    }
    let threads = env::var("LEAN_NUM_THREADS").unwrap_or_default();
    let payload = format!(
        "LEAN_NUM_THREADS={threads}\nARGS={}\n",
        cli.forwarded.join(" ")
    );
    let _ = io::stdout().write_all(payload.as_bytes());
    let _ = io::stdout().flush();
    if let Some(path) = &cli.out_file {
        let _ = fs::write(path, payload.as_bytes());
    }
    ExitCode::from(cli.exit_code)
}

fn run_emit_bytes(
    target_bytes: usize,
    out_file: Option<&Path>,
    pid_file: Option<&Path>,
) -> ExitCode {
    if let Some(path) = pid_file {
        let _ = write_pid_atomically(path);
    }
    let mut out = io::stdout().lock();
    let mut written = 0usize;
    let mut idx = 0usize;
    while written < target_bytes {
        let line = format!("line-{idx:05}-abcdefghijklmnopqrstuvwxyz\n");
        let take = (target_bytes - written).min(line.len());
        if out.write_all(&line.as_bytes()[..take]).is_err() {
            break;
        }
        written += take;
        idx += 1;
    }
    let _ = out.flush();
    if let Some(path) = out_file {
        let _ = fs::write(path, b"done\n");
    }
    ExitCode::SUCCESS
}

fn run_spin(stop_file: Option<&Path>, silent: bool) -> ExitCode {
    if !silent {
        let _ = writeln!(io::stdout(), "ready");
        let _ = io::stdout().flush();
    }
    run_spin_until(stop_file)
}

fn run_spin_until(stop_file: Option<&Path>) -> ExitCode {
    let deadline = Instant::now() + SAFETY_MAX_RUN;
    while Instant::now() < deadline {
        if stop_file.is_some_and(Path::exists) {
            break;
        }
        thread::sleep(Duration::from_millis(20));
    }
    ExitCode::SUCCESS
}

fn run_flood(stderr_too: bool) -> ExitCode {
    let deadline = Instant::now() + SAFETY_MAX_RUN;
    let mut out_block = [b'x'; 4096];
    out_block[4095] = b'\n';
    let mut err_block = [b'e'; 4096];
    err_block[4095] = b'\n';

    let mut stdout = io::stdout().lock();
    let mut stderr = io::stderr().lock();
    while Instant::now() < deadline {
        if stdout.write_all(&out_block).is_err() {
            break;
        }
        if stderr_too && stderr.write_all(&err_block).is_err() {
            break;
        }
    }
    ExitCode::SUCCESS
}

fn run_silent_stdout_stderr() -> ExitCode {
    {
        let mut stderr = io::stderr().lock();
        for idx in 0..4 {
            if writeln!(stderr, "stderr-line-{idx}").is_err() {
                break;
            }
        }
        let _ = stderr.flush();
    }
    run_spin_until(None)
}

fn touch_pages(buf: &mut [u8], seed: u8) {
    let mut offset = 0usize;
    while offset < buf.len() {
        buf[offset] = seed.wrapping_add((offset / 4096) as u8);
        offset += 4096;
    }
}

fn run_slow_mem(step_ms: u64) -> ExitCode {
    const CHUNK_BYTES: usize = 2 * 1024 * 1024;
    const MAX_CHUNKS: usize = 48; // 96 MiB
    let mut retained: Vec<Vec<u8>> = Vec::with_capacity(MAX_CHUNKS);
    for idx in 0..MAX_CHUNKS {
        let mut chunk = vec![0u8; CHUNK_BYTES];
        touch_pages(&mut chunk, idx as u8);
        black_box(&chunk);
        retained.push(chunk);
        thread::sleep(Duration::from_millis(step_ms.max(1)));
    }
    black_box(&retained);
    run_spin_until(None)
}

fn run_sudden_oom() -> ExitCode {
    const CHUNK_BYTES: usize = 1024 * 1024;
    const MAX_CHUNKS: usize = 256; // 256 MiB
    let mut retained: Vec<Vec<u8>> = Vec::with_capacity(MAX_CHUNKS);
    for idx in 0..MAX_CHUNKS {
        let mut chunk = vec![1u8; CHUNK_BYTES];
        touch_pages(&mut chunk, idx as u8);
        black_box(&chunk);
        retained.push(chunk);
    }
    black_box(&retained);
    run_spin_until(None)
}

fn write_pid_atomically(path: &Path) -> io::Result<()> {
    let mut tmp = path.as_os_str().to_os_string();
    tmp.push(".tmp");
    let tmp_path = PathBuf::from(tmp);
    fs::write(&tmp_path, format!("{}\n", std::process::id()))?;
    fs::rename(&tmp_path, path)
}

fn wait_for_pid_file(path: &Path) -> bool {
    let wait_deadline = Instant::now() + Duration::from_secs(5);
    while Instant::now() < wait_deadline {
        if fs::read_to_string(path)
            .ok()
            .and_then(|raw| raw.trim().parse::<u32>().ok())
            .is_some()
        {
            return true;
        }
        thread::sleep(Duration::from_millis(10));
    }
    false
}

fn run_hold_pipe(pid_file: Option<&Path>, stop_file: Option<&Path>) -> ExitCode {
    let Some(path) = pid_file else {
        let _ = writeln!(io::stderr(), "hold-pipe requires --pid-file");
        return ExitCode::from(2);
    };
    if let Err(err) = write_pid_atomically(path) {
        let _ = writeln!(io::stderr(), "failed to write pid file: {err}");
        return ExitCode::from(2);
    }
    run_spin_until(stop_file)
}

fn run_setsid_escape(pid_file: Option<&Path>, stop_file: Option<&Path>) -> ExitCode {
    let Some(path) = pid_file else {
        let _ = writeln!(io::stderr(), "setsid-escape requires --pid-file");
        return ExitCode::from(2);
    };
    let Ok(self_exe) = env::current_exe() else {
        let _ = writeln!(io::stderr(), "cannot locate current executable");
        return ExitCode::from(2);
    };
    let mut cmd = Command::new("setsid");
    cmd.arg(&self_exe)
        .args(["--mode", "hold-pipe", "--pid-file"])
        .arg(path);
    if let Some(stop) = stop_file {
        cmd.arg("--stop-file").arg(stop);
    }
    cmd.stdin(Stdio::null())
        .stdout(Stdio::inherit())
        .stderr(Stdio::inherit());
    if let Err(err) = cmd.spawn() {
        let _ = writeln!(io::stderr(), "failed to spawn setsid child: {err}");
        return ExitCode::from(2);
    }

    if wait_for_pid_file(path) {
        let _ = writeln!(io::stdout(), "ready");
        let _ = io::stdout().flush();
        return run_spin_until(None);
    }
    let _ = writeln!(io::stderr(), "timed out waiting for setsid pid file");
    ExitCode::from(3)
}

fn run_bg_closed_stdio(pid_file: Option<&Path>) -> ExitCode {
    let Some(path) = pid_file else {
        let _ = writeln!(io::stderr(), "bg-closed-stdio requires --pid-file");
        return ExitCode::from(2);
    };
    let Ok(self_exe) = env::current_exe() else {
        let _ = writeln!(io::stderr(), "cannot locate current executable");
        return ExitCode::from(2);
    };
    let spawned = Command::new(&self_exe)
        .args(["--mode", "hold-pipe", "--pid-file"])
        .arg(path)
        .stdin(Stdio::null())
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .spawn();
    if let Err(err) = spawned {
        let _ = writeln!(io::stderr(), "failed to spawn background child: {err}");
        return ExitCode::from(2);
    }
    if wait_for_pid_file(path) {
        ExitCode::SUCCESS
    } else {
        let _ = writeln!(io::stderr(), "timed out waiting for bg child pid file");
        ExitCode::from(3)
    }
}

fn run_setsid_closed_stdio(pid_file: Option<&Path>, stop_file: Option<&Path>) -> ExitCode {
    let Some(path) = pid_file else {
        let _ = writeln!(io::stderr(), "setsid-closed-stdio requires --pid-file");
        return ExitCode::from(2);
    };
    let Ok(self_exe) = env::current_exe() else {
        let _ = writeln!(io::stderr(), "cannot locate current executable");
        return ExitCode::from(2);
    };
    let mut cmd = Command::new("setsid");
    cmd.arg(&self_exe)
        .args(["--mode", "hold-pipe", "--pid-file"])
        .arg(path);
    if let Some(stop) = stop_file {
        cmd.arg("--stop-file").arg(stop);
    }
    cmd.stdin(Stdio::null())
        .stdout(Stdio::null())
        .stderr(Stdio::null());
    if let Err(err) = cmd.spawn() {
        let _ = writeln!(
            io::stderr(),
            "failed to spawn setsid closed-stdio child: {err}"
        );
        return ExitCode::from(2);
    }
    if wait_for_pid_file(path) {
        let _ = writeln!(io::stdout(), "ready");
        let _ = io::stdout().flush();
        return run_spin_until(None);
    }
    let _ = writeln!(
        io::stderr(),
        "timed out waiting for setsid closed-stdio pid file"
    );
    ExitCode::from(3)
}

fn run_child_oom_parent_lives() -> ExitCode {
    let Ok(self_exe) = env::current_exe() else {
        let _ = writeln!(io::stderr(), "cannot locate current executable");
        return ExitCode::from(2);
    };
    if let Ok(mut child) = Command::new(&self_exe)
        .args(["--mode", "sudden-oom"])
        .stdin(Stdio::null())
        .spawn()
    {
        let _ = child.wait();
    }
    run_spin_until(None)
}

fn run_self_sigkill() -> ExitCode {
    let pid = std::process::id();
    if pid == std::process::id() {
        let _ = Command::new("kill").args(["-9", &pid.to_string()]).status();
    }
    run_spin_until(None)
}

fn run_kill_parent_then_spin(pid_file: Option<&Path>) -> ExitCode {
    let Some(path) = pid_file else {
        let _ = writeln!(io::stderr(), "kill-parent-then-spin requires --pid-file");
        return ExitCode::from(2);
    };
    if let Err(err) = write_pid_atomically(path) {
        let _ = writeln!(io::stderr(), "failed to write pid file: {err}");
        return ExitCode::from(2);
    }
    // Wait until the scope wrapper publishes `.start` (via KRINO_START_FILE).
    if let Some(sf) = env::var_os("KRINO_START_FILE") {
        let start_path = PathBuf::from(sf);
        let dl = Instant::now() + Duration::from_secs(5);
        while !start_path.exists() && Instant::now() < dl {
            thread::sleep(Duration::from_millis(5));
        }
    }
    let ppid = fs::read_to_string("/proc/self/status")
        .ok()
        .and_then(|raw| {
            raw.lines()
                .find_map(|line| line.strip_prefix("PPid:"))
                .map(|val| val.trim().to_owned())
        });
    let Some(ppid) = ppid else {
        let _ = writeln!(io::stderr(), "unable to read parent pid");
        std::process::exit(91);
    };
    let is_wrapper = fs::read(format!("/proc/{ppid}/cmdline")).is_ok_and(|cmdline| {
        cmdline
            .windows(b"krino-scope".len())
            .any(|w| w == b"krino-scope")
    });
    if !is_wrapper {
        let _ = writeln!(
            io::stderr(),
            "refusing to signal parent {ppid}: cmdline lacks krino-scope"
        );
        std::process::exit(91);
    }
    let _ = Command::new("kill").args(["-9", &ppid]).status();
    run_spin_until(None)
}

fn main() -> ExitCode {
    let cli = match parse_cli() {
        Ok(cli) => cli,
        Err(msg) => {
            let _ = writeln!(io::stderr(), "{msg}");
            return ExitCode::from(2);
        }
    };
    match cli.mode.as_str() {
        "ok" => run_ok(&cli),
        "emit-bytes" => run_emit_bytes(cli.bytes, cli.out_file.as_deref(), cli.pid_file.as_deref()),
        "spin" => run_spin(cli.stop_file.as_deref(), cli.silent),
        "flood" => run_flood(cli.stderr_too),
        "silent-stdout-stderr" => run_silent_stdout_stderr(),
        "slow-mem" => run_slow_mem(cli.step_ms),
        "sudden-oom" => run_sudden_oom(),
        "child-oom-parent-lives" => run_child_oom_parent_lives(),
        "self-sigkill" => run_self_sigkill(),
        "setsid-escape" => run_setsid_escape(cli.pid_file.as_deref(), cli.stop_file.as_deref()),
        "setsid-closed-stdio" => {
            run_setsid_closed_stdio(cli.pid_file.as_deref(), cli.stop_file.as_deref())
        }
        "kill-parent-then-spin" => run_kill_parent_then_spin(cli.pid_file.as_deref()),
        "bg-closed-stdio" => run_bg_closed_stdio(cli.pid_file.as_deref()),
        "hold-pipe" => run_hold_pipe(cli.pid_file.as_deref(), cli.stop_file.as_deref()),
        other => {
            let _ = writeln!(io::stderr(), "unknown mode '{other}'");
            ExitCode::from(2)
        }
    }
}
