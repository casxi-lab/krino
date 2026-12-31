//! Isolated check-role OS worker fixture for `krino-job` integration tests.
//!
//! Enforces a second-line clean-environment self-check before reading the
//! exported artifact (rejecting any `LD_*` variable, any `LEAN_*` variable
//! other than exact `LEAN_NUM_THREADS`, plugin/dynlib flags, `.olean`
//! arguments or directory entries, excessive directory nesting depth, and
//! optionally systemd bus variables), performs a bounded regular-file read of
//! `--export-in` to extract its first-line test-only fingerprint marker
//! (`test-digest=<64hex>`, not a cryptographic hash), and emits scripted
//! verdicts strictly via `KRINO_REPORT_FILE`.

#![forbid(unsafe_code)]

use std::env;
use std::fs::{self, File, OpenOptions};
use std::io::{self, Read, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};
use std::thread;
use std::time::Duration;

const MAX_EXPORT_READ_BYTES: u64 = 4 * 1024 * 1024;
const MAX_SCAN_DEPTH: usize = 4;
const MAX_SCAN_ENTRIES: usize = 1024;
const FALLBACK_HEX_DIGEST: &str =
    "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa";

struct Cli {
    export_in: Option<PathBuf>,
    script: String,
    assert_no_systemd_env: bool,
    dump_env: bool,
}

fn contains_olean(s: &str) -> bool {
    s.to_ascii_lowercase().contains(".olean")
}

fn is_forbidden_env_key(key: &str) -> bool {
    let upper = key.to_ascii_uppercase();
    upper.starts_with("LD_") || (upper.starts_with("LEAN_") && key != "LEAN_NUM_THREADS")
}

fn scan_dir_for_olean(root: &Path) -> Result<bool, String> {
    let norm_root: PathBuf = root.components().collect();
    let root_meta = fs::symlink_metadata(&norm_root)
        .map_err(|e| format!("unable to stat directory '{}': {e}", norm_root.display()))?;
    if root_meta.file_type().is_symlink() {
        return Err(format!("directory '{}' is a symlink", norm_root.display()));
    }
    let mut stack = vec![(norm_root, 0usize)];
    let mut visited = 0usize;
    while let Some((dir, depth)) = stack.pop() {
        let entries = fs::read_dir(&dir)
            .map_err(|e| format!("unable to scan directory '{}': {e}", dir.display()))?;
        for entry in entries {
            visited += 1;
            if visited > MAX_SCAN_ENTRIES {
                return Err(format!(
                    "directory '{}' exceeded scan entry limit ({MAX_SCAN_ENTRIES})",
                    root.display()
                ));
            }
            let entry =
                entry.map_err(|e| format!("directory entry error in '{}': {e}", dir.display()))?;
            let name = entry.file_name();
            if contains_olean(&name.to_string_lossy()) {
                return Ok(true);
            }
            let path = entry.path();
            let meta = fs::symlink_metadata(&path)
                .map_err(|e| format!("metadata error for '{}': {e}", path.display()))?;
            if meta.file_type().is_symlink() {
                return Err(format!(
                    "directory '{}' contains symlink '{}'",
                    root.display(),
                    path.display()
                ));
            }
            if meta.is_dir() {
                if depth >= MAX_SCAN_DEPTH {
                    return Err(format!(
                        "directory '{}' exceeded scan depth limit ({MAX_SCAN_DEPTH})",
                        root.display()
                    ));
                }
                stack.push((path, depth + 1));
            }
        }
    }
    Ok(false)
}

fn self_check_clean_env(raw_args: &[String], cli: &Cli) -> Result<(), (u8, String)> {
    for (k, _) in env::vars_os() {
        let key = k.to_string_lossy();
        if is_forbidden_env_key(&key) {
            return Err((
                71,
                format!("clean check self-check failed: forbidden env key '{key}' is set"),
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
        match scan_dir_for_olean(&dir) {
            Ok(false) => {}
            Ok(true) => {
                return Err((
                    74,
                    format!(
                        "clean check self-check failed: .olean artifact found in '{}'",
                        dir.display()
                    ),
                ));
            }
            Err(msg) => {
                return Err((75, format!("clean check self-check failed: {msg}")));
            }
        }
    }
    Ok(())
}

fn parse_cli(raw_args: &[String]) -> Result<Cli, String> {
    let mut i = 0usize;
    let mut export_in: Option<PathBuf> = None;
    let mut script = "accept".to_owned();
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
            "--assert-no-systemd-env" => assert_no_systemd_env = true,
            "--dump-env" => dump_env = true,
            _ => {}
        }
        i += 1;
    }

    Ok(Cli {
        export_in,
        script,
        assert_no_systemd_env,
        dump_env,
    })
}

fn is_valid_hex64(s: &str) -> bool {
    s.len() == 64 && s.bytes().all(|b| b.is_ascii_hexdigit())
}

/// Reads the exported regular file bounded by `MAX_EXPORT_READ_BYTES` and
/// parses its first-line test-only fingerprint marker (`test-digest=<64hex>`).
fn read_export_marker_bounded(path: &Path) -> Result<(usize, String), String> {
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
    let text = std::str::from_utf8(&buf).map_err(|_| "export marker is not valid UTF-8")?;
    let first_line = text
        .lines()
        .next()
        .ok_or_else(|| "export file is empty".to_owned())?;
    let hex = first_line
        .strip_prefix("test-digest=")
        .ok_or_else(|| "export file missing first-line test-digest=<64hex> marker".to_owned())?;
    if !is_valid_hex64(hex) {
        return Err(format!("invalid test-digest marker '{hex}'"));
    }
    Ok((buf.len(), hex.to_owned()))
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
    let cwd = env::current_dir()
        .map(|p| p.to_string_lossy().into_owned())
        .unwrap_or_default();
    let _ = writeln!(
        io::stdout(),
        "PID={}\nTMPDIR={tmpdir}\nCWD={cwd}",
        std::process::id()
    );
    if cli.dump_env {
        let mut pairs: Vec<(String, String)> = env::vars().collect();
        pairs.sort();
        for (k, v) in pairs {
            let _ = writeln!(io::stdout(), "ENV:{k}={v}");
        }
    }

    let parsed_digest = match &cli.export_in {
        Some(exp_path) => match read_export_marker_bounded(exp_path) {
            Ok((len, hex)) => {
                let _ = writeln!(io::stdout(), "EXPORT_BYTES={len}");
                Some(hex)
            }
            Err(msg) => {
                let _ = writeln!(io::stderr(), "{msg}");
                return ExitCode::from(5);
            }
        },
        None => None,
    };
    let _ = io::stdout().flush();

    let need_digest = || {
        parsed_digest
            .as_deref()
            .ok_or_else(|| "script requires --export-in with test-digest marker".to_owned())
    };

    match cli.script.as_str() {
        "accept" => {
            let Ok(digest) = need_digest() else {
                let _ = writeln!(io::stderr(), "missing --export-in for accept");
                return ExitCode::from(6);
            };
            let line = format!("final check_accepted digest={digest}\n");
            let _ = write_report_bytes(line.as_bytes());
            ExitCode::SUCCESS
        }
        "reject" => {
            let Ok(digest) = need_digest() else {
                let _ = writeln!(io::stderr(), "missing --export-in for reject");
                return ExitCode::from(6);
            };
            let line = format!("final check_rejected digest={digest}\n");
            let _ = write_report_bytes(line.as_bytes());
            ExitCode::from(1)
        }
        "exit0-reject" => {
            let Ok(digest) = need_digest() else {
                let _ = writeln!(io::stderr(), "missing --export-in for exit0-reject");
                return ExitCode::from(6);
            };
            let line = format!("final check_rejected digest={digest}\n");
            let _ = write_report_bytes(line.as_bytes());
            ExitCode::SUCCESS
        }
        "final-ok" => {
            let _ = write_report_bytes(b"final ok\n");
            ExitCode::SUCCESS
        }
        "stage-elaboration" => {
            let Ok(digest) = need_digest() else {
                let _ = writeln!(io::stderr(), "missing --export-in for stage-elaboration");
                return ExitCode::from(6);
            };
            let line = format!(
                "stage 1 semantic_error elaboration\nfinal check_accepted digest={digest}\n"
            );
            let _ = write_report_bytes(line.as_bytes());
            ExitCode::SUCCESS
        }
        "missing-report" => ExitCode::SUCCESS,
        "malformed-report" => {
            let _ = write_report_bytes(b"final unknown_verdict_tag\n");
            ExitCode::SUCCESS
        }
        "oversized-report" => {
            let digest = parsed_digest.as_deref().unwrap_or(FALLBACK_HEX_DIGEST);
            let mut big = format!("final check_accepted digest={digest}\n").into_bytes();
            big.resize(big.len() + 20_000, b'\n');
            let _ = write_report_bytes(&big);
            ExitCode::SUCCESS
        }
        "bad-digest" => {
            let Ok(digest) = need_digest() else {
                let _ = writeln!(io::stderr(), "missing --export-in for bad-digest");
                return ExitCode::from(6);
            };
            let wrong = flip_first_hex_char(digest);
            let line = format!("final check_accepted digest={wrong}\n");
            let _ = write_report_bytes(line.as_bytes());
            ExitCode::SUCCESS
        }
        "fifo-report" => {
            if let Some(path) = env::var_os("KRINO_REPORT_FILE") {
                match Command::new("mkfifo").arg(&path).status() {
                    Ok(st) if st.success() => {}
                    Ok(st) => {
                        let _ = writeln!(io::stderr(), "mkfifo failed with status {st}");
                        return ExitCode::from(79);
                    }
                    Err(err) => {
                        let _ = writeln!(io::stderr(), "mkfifo spawn error: {err}");
                        return ExitCode::from(79);
                    }
                }
            }
            ExitCode::SUCCESS
        }
        "unterminated-line" => {
            let Ok(digest) = need_digest() else {
                let _ = writeln!(io::stderr(), "missing --export-in for unterminated-line");
                return ExitCode::from(6);
            };
            let line = format!("final check_accepted digest={digest}");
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
