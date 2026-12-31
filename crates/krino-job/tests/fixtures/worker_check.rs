//! Isolated check-role OS worker fixture for `krino-job` integration tests.
//!
//! Enforces a second-line clean-environment self-check before reading the
//! exported artifact (rejecting `LEAN_PATH`, `LD_PRELOAD`, `LD_LIBRARY_PATH`,
//! plugin/dynlib flags, `.olean` arguments or directory entries, and optionally
//! systemd bus variables), performs a bounded regular-file read of `--export-in`
//! without parsing proof semantics, and emits scripted verdicts strictly via
//! `KRINO_REPORT_FILE`.

#![forbid(unsafe_code)]

use std::env;
use std::fs::{self, File, OpenOptions};
use std::io::{self, Read, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};
use std::thread;
use std::time::Duration;

const MAX_EXPORT_READ_BYTES: u64 = 4 * 1024 * 1024;
const DEFAULT_DIGEST: &str = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa";

struct Cli {
    export_in: Option<PathBuf>,
    script: String,
    report_digest: String,
    assert_no_systemd_env: bool,
    dump_env: bool,
}

fn contains_olean(s: &str) -> bool {
    s.to_ascii_lowercase().contains(".olean")
}

fn scan_dir_for_olean(root: &Path) -> bool {
    let mut stack = vec![(root.to_path_buf(), 0usize)];
    let mut visited = 0usize;
    while let Some((dir, depth)) = stack.pop() {
        let Ok(entries) = fs::read_dir(&dir) else {
            continue;
        };
        for entry in entries.flatten() {
            visited += 1;
            if visited > 1024 {
                break;
            }
            let name = entry.file_name();
            if contains_olean(&name.to_string_lossy()) {
                return true;
            }
            let path = entry.path();
            if let Ok(meta) = fs::symlink_metadata(&path)
                && meta.is_dir()
                && depth < 4
            {
                stack.push((path, depth + 1));
            }
        }
    }
    false
}

fn self_check_clean_env(raw_args: &[String], cli: &Cli) -> Result<(), (u8, String)> {
    for forbidden in ["LEAN_PATH", "LD_PRELOAD", "LD_LIBRARY_PATH"] {
        if env::var_os(forbidden).is_some() {
            return Err((
                71,
                format!("clean check self-check failed: {forbidden} is set"),
            ));
        }
    }
    if cli.assert_no_systemd_env {
        for bus_var in ["XDG_RUNTIME_DIR", "DBUS_SESSION_BUS_ADDRESS", "HOME"] {
            if env::var_os(bus_var).is_some() {
                return Err((
                    72,
                    format!("clean check self-check failed: {bus_var} leaked into check worker"),
                ));
            }
        }
    }
    for arg in raw_args {
        if arg == "--plugin"
            || arg.starts_with("--plugin=")
            || arg == "--load-dynlib"
            || arg.starts_with("--load-dynlib=")
            || contains_olean(arg)
        {
            return Err((
                73,
                format!("clean check self-check failed: forbidden argument '{arg}'"),
            ));
        }
    }

    let mut dirs_to_scan = Vec::new();
    if let Ok(cwd) = env::current_dir() {
        dirs_to_scan.push(cwd);
    }
    if let Some(tmp) = env::var_os("TMPDIR") {
        dirs_to_scan.push(PathBuf::from(tmp));
    }
    if let Some(exp) = &cli.export_in
        && let Some(parent) = exp.parent()
    {
        dirs_to_scan.push(parent.to_path_buf());
    }
    for dir in dirs_to_scan {
        if scan_dir_for_olean(&dir) {
            return Err((
                74,
                format!(
                    "clean check self-check failed: .olean artifact found in '{}'",
                    dir.display()
                ),
            ));
        }
    }
    Ok(())
}

fn parse_cli(raw_args: &[String]) -> Result<Cli, String> {
    let mut i = 0usize;
    let mut export_in: Option<PathBuf> = None;
    let mut script = "accept".to_owned();
    let mut report_digest = DEFAULT_DIGEST.to_owned();
    let mut assert_no_systemd_env = false;
    let mut dump_env = false;

    while i < raw_args.len() {
        match raw_args[i].as_str() {
            "--export-in" => {
                i += 1;
                let val = raw_args
                    .get(i)
                    .ok_or_else(|| "missing --export-in".to_owned())?;
                export_in = Some(PathBuf::from(val));
            }
            "--script" => {
                i += 1;
                script = raw_args
                    .get(i)
                    .ok_or_else(|| "missing --script".to_owned())?
                    .clone();
            }
            "--report-digest" => {
                i += 1;
                report_digest = raw_args
                    .get(i)
                    .ok_or_else(|| "missing --report-digest".to_owned())?
                    .clone();
            }
            "--assert-no-systemd-env" => assert_no_systemd_env = true,
            "--dump-env" => dump_env = true,
            _ => {}
        }
        i += 1;
    }

    Ok(Cli {
        export_in,
        script,
        report_digest,
        assert_no_systemd_env,
        dump_env,
    })
}

fn read_export_bounded(path: &Path) -> Result<usize, String> {
    let meta = fs::symlink_metadata(path)
        .map_err(|e| format!("cannot stat export '{}': {e}", path.display()))?;
    if !meta.is_file() {
        return Err(format!("export '{}' is not a regular file", path.display()));
    }
    let file = File::open(path).map_err(|e| format!("cannot open export: {e}"))?;
    let mut buf = Vec::new();
    file.take(MAX_EXPORT_READ_BYTES + 1)
        .read_to_end(&mut buf)
        .map_err(|e| format!("cannot read export: {e}"))?;
    if (buf.len() as u64) > MAX_EXPORT_READ_BYTES {
        return Err("export exceeds maximum read limit".to_owned());
    }
    Ok(buf.len())
}

fn write_report_bytes(bytes: &[u8]) -> io::Result<()> {
    let Some(path) = env::var_os("KRINO_REPORT_FILE") else {
        return Ok(());
    };
    let mut file = OpenOptions::new()
        .create(true)
        .truncate(true)
        .write(true)
        .open(path)?;
    file.write_all(bytes)?;
    file.flush()
}

fn flip_first_hex_char(hex: &str) -> String {
    let mut chars = hex.chars();
    let first = match chars.next() {
        Some('0') => '1',
        Some(_) => '0',
        None => '0',
    };
    let mut out = String::with_capacity(hex.len());
    out.push(first);
    out.push_str(chars.as_str());
    out
}

fn main() -> ExitCode {
    let raw_args: Vec<String> = env::args().skip(1).collect();
    let cli = match parse_cli(&raw_args) {
        Ok(c) => c,
        Err(msg) => {
            let _ = writeln!(io::stderr(), "{msg}");
            return ExitCode::from(2);
        }
    };

    if let Err((code, msg)) = self_check_clean_env(&raw_args, &cli) {
        let _ = writeln!(io::stderr(), "{msg}");
        return ExitCode::from(code);
    }

    let tmpdir = env::var("TMPDIR").unwrap_or_default();
    let _ = writeln!(io::stdout(), "PID={}\nTMPDIR={tmpdir}", std::process::id());
    if cli.dump_env {
        let mut pairs: Vec<(String, String)> = env::vars().collect();
        pairs.sort();
        for (k, v) in pairs {
            let _ = writeln!(io::stdout(), "ENV:{k}={v}");
        }
    }

    if let Some(exp_path) = &cli.export_in {
        match read_export_bounded(exp_path) {
            Ok(len) => {
                let _ = writeln!(io::stdout(), "EXPORT_BYTES={len}");
            }
            Err(msg) => {
                let _ = writeln!(io::stderr(), "{msg}");
                return ExitCode::from(5);
            }
        }
    }
    let _ = io::stdout().flush();

    match cli.script.as_str() {
        "accept" => {
            let line = format!("final check_accepted digest={}\n", cli.report_digest);
            let _ = write_report_bytes(line.as_bytes());
            ExitCode::SUCCESS
        }
        "reject" => {
            let line = format!("final check_rejected digest={}\n", cli.report_digest);
            let _ = write_report_bytes(line.as_bytes());
            ExitCode::from(1)
        }
        "exit0-reject" => {
            let line = format!("final check_rejected digest={}\n", cli.report_digest);
            let _ = write_report_bytes(line.as_bytes());
            ExitCode::SUCCESS
        }
        "missing-report" => ExitCode::SUCCESS,
        "malformed-report" => {
            let _ = write_report_bytes(b"final unknown_verdict_tag\n");
            ExitCode::SUCCESS
        }
        "oversized-report" => {
            let mut big = vec![b'a'; 20_000];
            big.push(b'\n');
            let _ = write_report_bytes(&big);
            ExitCode::SUCCESS
        }
        "bad-digest" => {
            let wrong = flip_first_hex_char(&cli.report_digest);
            let line = format!("final check_accepted digest={wrong}\n");
            let _ = write_report_bytes(line.as_bytes());
            ExitCode::SUCCESS
        }
        "fifo-report" => {
            if let Some(path) = env::var_os("KRINO_REPORT_FILE") {
                let _ = Command::new("mkfifo").arg(path).status();
            }
            ExitCode::SUCCESS
        }
        "unterminated-line" => {
            let line = format!("final check_accepted digest={}", cli.report_digest);
            let _ = write_report_bytes(line.as_bytes());
            ExitCode::SUCCESS
        }
        "crash" => {
            let pid = std::process::id().to_string();
            let _ = Command::new("kill").args(["-9", &pid]).status();
            thread::sleep(Duration::from_secs(5));
            ExitCode::from(99)
        }
        other => {
            let _ = writeln!(io::stderr(), "unknown check worker script '{other}'");
            ExitCode::from(2)
        }
    }
}
