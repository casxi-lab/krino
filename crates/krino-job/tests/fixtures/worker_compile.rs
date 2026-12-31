//! Isolated compile-role OS worker fixture for `krino-job` integration tests.
//!
//! Writes optional export artifacts to a coordinator-provided handoff path and
//! reports structured stage/final outcomes strictly via `KRINO_REPORT_FILE`.
//! Any digest written is a caller-supplied test fingerprint (no cryptographic
//! hashing is performed).

#![forbid(unsafe_code)]

use std::env;
use std::fs::{self, OpenOptions};
use std::io::{self, Write};
#[cfg(unix)]
use std::os::unix::fs::{PermissionsExt, symlink};
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};
use std::thread;
use std::time::{Duration, Instant};

const SAFETY_MAX_RUN: Duration = Duration::from_secs(60);
const DEFAULT_DIGEST: &str = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa";
const EXPORT_PAYLOAD: &str = "krino-compile-export-payload\n";

struct Cli {
    mode: String,
    export_out: Option<PathBuf>,
    export_rel: Option<String>,
    digest: Option<String>,
    stop_file: Option<PathBuf>,
    bytes: usize,
}

fn parse_cli() -> Result<Cli, String> {
    let mut args = env::args().skip(1);
    let mut mode: Option<String> = None;
    let mut export_out: Option<PathBuf> = None;
    let mut export_rel: Option<String> = None;
    let mut digest: Option<String> = None;
    let mut stop_file: Option<PathBuf> = None;
    let mut bytes: usize = 131_072;

    while let Some(arg) = args.next() {
        match arg.as_str() {
            "--mode" => {
                mode = Some(args.next().ok_or_else(|| "missing --mode".to_owned())?);
            }
            "--export-out" => {
                export_out = Some(PathBuf::from(
                    args.next()
                        .ok_or_else(|| "missing --export-out".to_owned())?,
                ));
            }
            "--export-rel" => {
                export_rel = Some(
                    args.next()
                        .ok_or_else(|| "missing --export-rel".to_owned())?,
                );
            }
            "--digest" => {
                digest = Some(args.next().ok_or_else(|| "missing --digest".to_owned())?);
            }
            "--stop-file" => {
                stop_file = Some(PathBuf::from(
                    args.next()
                        .ok_or_else(|| "missing --stop-file".to_owned())?,
                ));
            }
            "--bytes" => {
                let raw = args.next().ok_or_else(|| "missing --bytes".to_owned())?;
                bytes = raw
                    .parse::<usize>()
                    .map_err(|_| format!("invalid --bytes '{raw}'"))?;
            }
            _ => {}
        }
    }

    Ok(Cli {
        mode: mode.unwrap_or_else(|| "ok".to_owned()),
        export_out,
        export_rel,
        digest,
        stop_file,
        bytes,
    })
}

fn report_path() -> Option<PathBuf> {
    env::var_os("KRINO_REPORT_FILE").map(PathBuf::from)
}

fn append_report_line(line: &str) -> io::Result<()> {
    let Some(path) = report_path() else {
        return Ok(());
    };
    let mut file = OpenOptions::new().create(true).append(true).open(path)?;
    file.write_all(line.as_bytes())?;
    file.flush()
}

fn spin_until(stop_file: Option<&Path>, max_run: Duration) {
    let deadline = Instant::now() + max_run;
    while Instant::now() < deadline {
        if stop_file.is_some_and(Path::exists) {
            break;
        }
        thread::sleep(Duration::from_millis(15));
    }
}

fn build_final_ok_line(
    digest: Option<&str>,
    export_rel: Option<&str>,
    size: Option<u64>,
) -> String {
    let mut line = String::from("final ok");
    if let Some(d) = digest {
        line.push_str(" digest=");
        line.push_str(d);
    }
    if let Some(rel) = export_rel {
        line.push_str(" export=");
        line.push_str(rel);
    }
    if let Some(sz) = size {
        line.push_str(&format!(" size={sz}"));
    }
    line.push('\n');
    line
}

fn main() -> ExitCode {
    let cli = match parse_cli() {
        Ok(c) => c,
        Err(msg) => {
            let _ = writeln!(io::stderr(), "{msg}");
            return ExitCode::from(2);
        }
    };

    let tmpdir = env::var("TMPDIR").unwrap_or_default();
    let _ = writeln!(io::stdout(), "PID={}\nTMPDIR={tmpdir}", std::process::id());
    let _ = io::stdout().flush();

    match cli.mode.as_str() {
        "ok" => {
            let mut size = None;
            let mut reported_digest = cli.digest.clone();
            if let Some(out_path) = &cli.export_out {
                // Test-only marker line carried in the exported file for
                // fixture handoff checks; not a cryptographic hash.
                let tag = cli.digest.as_deref().unwrap_or(DEFAULT_DIGEST);
                let content = format!("test-digest={tag}\n{EXPORT_PAYLOAD}");
                if let Err(err) = fs::write(out_path, content.as_bytes()) {
                    let _ = writeln!(io::stderr(), "failed to write export: {err}");
                    return ExitCode::from(3);
                }
                size = Some(content.len() as u64);
                reported_digest = Some(tag.to_owned());
            }
            let line =
                build_final_ok_line(reported_digest.as_deref(), cli.export_rel.as_deref(), size);
            let _ = append_report_line(&line);
            ExitCode::SUCCESS
        }
        "no-report-exit1" => ExitCode::from(1),
        "stage-check-rejected" => {
            let _ = append_report_line("stage 1 semantic_error check_rejected\nfinal ok\n");
            ExitCode::SUCCESS
        }
        "stage-then-crash" => {
            let _ = append_report_line("stage 1 ok\n");
            let pid = std::process::id().to_string();
            let _ = Command::new("kill").args(["-9", &pid]).status();
            spin_until(None, Duration::from_secs(5));
            ExitCode::from(99)
        }
        "check-accepted-forgery" => {
            let d = cli.digest.as_deref().unwrap_or(DEFAULT_DIGEST);
            let _ = append_report_line(&format!("final check_accepted digest={d}\n"));
            ExitCode::SUCCESS
        }
        "elaboration-error" => {
            let _ = append_report_line("final elaboration_error\n");
            ExitCode::from(1)
        }
        "needs-exec-right" => {
            let _ = append_report_line("final needs_exec_right\n");
            ExitCode::SUCCESS
        }
        "multi-stage-ok" => {
            let _ = append_report_line("stage 1 ok\n");
            thread::sleep(Duration::from_millis(15));
            let _ = append_report_line("stage 2 ok\n");
            thread::sleep(Duration::from_millis(15));
            let _ = append_report_line("final ok\n");
            ExitCode::SUCCESS
        }
        "multi-stage-duplicate" => {
            let _ = append_report_line("stage 1 ok\n");
            thread::sleep(Duration::from_millis(20));
            let _ = append_report_line("stage 1 ok\n");
            let _ = writeln!(io::stdout(), "ready");
            let _ = io::stdout().flush();
            spin_until(cli.stop_file.as_deref(), Duration::from_secs(30));
            ExitCode::SUCCESS
        }
        "multi-stage-out-of-order" => {
            let _ = append_report_line("stage 2 ok\n");
            let _ = writeln!(io::stdout(), "ready");
            let _ = io::stdout().flush();
            spin_until(cli.stop_file.as_deref(), Duration::from_secs(30));
            ExitCode::SUCCESS
        }
        "chmod-scratch" => {
            if !tmpdir.is_empty() {
                let locked = PathBuf::from(&tmpdir).join("locked-subdir");
                let _ = fs::create_dir_all(&locked);
                let _ = fs::write(locked.join("pinned.txt"), b"locked\n");
                #[cfg(unix)]
                let _ = fs::set_permissions(&locked, fs::Permissions::from_mode(0o500));
            }
            let _ = append_report_line("final ok\n");
            ExitCode::SUCCESS
        }
        "slow" => {
            let _ = writeln!(io::stdout(), "ready");
            let _ = io::stdout().flush();
            spin_until(cli.stop_file.as_deref(), SAFETY_MAX_RUN);
            let _ = append_report_line("final ok\n");
            ExitCode::SUCCESS
        }
        "crash" => {
            let pid = std::process::id().to_string();
            let _ = Command::new("kill").args(["-9", &pid]).status();
            spin_until(None, Duration::from_secs(5));
            ExitCode::from(99)
        }
        "missing-export" => {
            let d = cli.digest.as_deref().unwrap_or(DEFAULT_DIGEST);
            let rel = cli.export_rel.as_deref().unwrap_or("missing.export");
            let line = build_final_ok_line(Some(d), Some(rel), Some(24));
            let _ = append_report_line(&line);
            ExitCode::SUCCESS
        }
        "symlink-export" => {
            let Some(out_path) = &cli.export_out else {
                return ExitCode::from(2);
            };
            let Some(parent) = out_path.parent() else {
                return ExitCode::from(2);
            };
            let d = cli.digest.as_deref().unwrap_or(DEFAULT_DIGEST);
            let content = format!("test-digest={d}\n{EXPORT_PAYLOAD}");
            let target = parent.join("symlink-target.bin");
            if fs::write(&target, content.as_bytes()).is_err() {
                return ExitCode::from(3);
            }
            #[cfg(unix)]
            if symlink(&target, out_path).is_err() {
                return ExitCode::from(3);
            }
            let rel = cli.export_rel.as_deref().unwrap_or("sym.export");
            let line = build_final_ok_line(Some(d), Some(rel), Some(content.len() as u64));
            let _ = append_report_line(&line);
            ExitCode::SUCCESS
        }
        "oversized-export" => {
            let Some(out_path) = &cli.export_out else {
                return ExitCode::from(2);
            };
            let payload = vec![b'X'; cli.bytes];
            if fs::write(out_path, &payload).is_err() {
                return ExitCode::from(3);
            }
            let d = cli.digest.as_deref().unwrap_or(DEFAULT_DIGEST);
            let rel = cli.export_rel.as_deref().unwrap_or("big.export");
            let line = build_final_ok_line(Some(d), Some(rel), Some(payload.len() as u64));
            let _ = append_report_line(&line);
            ExitCode::SUCCESS
        }
        other => {
            let _ = writeln!(io::stderr(), "unknown compile worker mode '{other}'");
            ExitCode::from(2)
        }
    }
}
