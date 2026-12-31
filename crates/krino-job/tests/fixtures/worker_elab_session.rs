//! Test-only mock interactive elaboration worker binary for `krino-job`
//! integration tests (not `lean --server`).
//!
//! Communicates with `HostElabTransport` through atomic files
//! inside `--session-dir` to exercise long-lived worker reuse, per-request
//! cancellation, stale-response filtering, hung-request forced kill and
//! restart, graceful shutdown, and fatal worker crashes.

#![forbid(unsafe_code)]

use std::env;
use std::fs::{self, OpenOptions};
use std::io::{self, Write};
#[cfg(unix)]
use std::os::unix::fs::DirBuilderExt;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};
use std::thread;
use std::time::{Duration, Instant};

const SAFETY_MAX_RUN: Duration = Duration::from_secs(60);
const POLL_INTERVAL: Duration = Duration::from_millis(10);

struct Cli {
    session_dir: PathBuf,
}

fn parse_cli() -> Result<Cli, String> {
    let mut args = env::args().skip(1);
    let mut session_dir: Option<PathBuf> = None;

    while let Some(arg) = args.next() {
        if arg == "--session-dir" {
            let value = args
                .next()
                .ok_or_else(|| "missing value for --session-dir".to_owned())?;
            session_dir = Some(PathBuf::from(value));
        }
    }

    let session_dir = session_dir.ok_or_else(|| "missing required --session-dir".to_owned())?;
    Ok(Cli { session_dir })
}

fn ensure_private_dir(path: &Path) -> io::Result<()> {
    let mut builder = fs::DirBuilder::new();
    #[cfg(unix)]
    builder.mode(0o700);
    match builder.create(path) {
        Ok(()) => Ok(()),
        Err(err) if err.kind() == io::ErrorKind::AlreadyExists => Ok(()),
        Err(err) => Err(err),
    }
}

fn write_report(line: &str) {
    if let Some(path) = env::var_os("KRINO_REPORT_FILE")
        && let Ok(mut file) = OpenOptions::new().create(true).append(true).open(path)
    {
        let _ = file.write_all(line.as_bytes());
        let _ = file.flush();
    }
}

fn write_atomic(dir: &Path, name: &str, content: &str) -> io::Result<()> {
    let tmp_path = dir.join(format!("{name}.tmp"));
    let final_path = dir.join(name);
    fs::write(&tmp_path, content.as_bytes())?;
    fs::rename(&tmp_path, &final_path)
}

struct ParsedRequest {
    id: u64,
    source: u64,
    payload: String,
}

fn parse_request(text: &str) -> Option<ParsedRequest> {
    let mut id: Option<u64> = None;
    let mut source: Option<u64> = None;
    let mut payload: Option<String> = None;

    for line in text.lines() {
        if let Some((k, v)) = line.split_once('=') {
            match k {
                "id" => id = v.parse::<u64>().ok(),
                "source" => source = v.parse::<u64>().ok(),
                "payload" => payload = Some(v.to_owned()),
                _ => {}
            }
        }
    }

    Some(ParsedRequest {
        id: id?,
        source: source?,
        payload: payload.unwrap_or_default(),
    })
}

fn finish_graceful_shutdown(shutdown_path: &Path) -> ExitCode {
    let _ = fs::remove_file(shutdown_path);
    write_report("final ok\n");
    ExitCode::SUCCESS
}

fn main() -> ExitCode {
    let cli = match parse_cli() {
        Ok(c) => c,
        Err(msg) => {
            let _ = writeln!(io::stderr(), "{msg}");
            return ExitCode::from(2);
        }
    };

    if let Err(err) = ensure_private_dir(&cli.session_dir) {
        let _ = writeln!(
            io::stderr(),
            "failed preparing session dir '{}': {err}",
            cli.session_dir.display()
        );
        return ExitCode::from(3);
    }

    let pid = std::process::id();
    let tmpdir = env::var("TMPDIR").unwrap_or_default();
    let _ = writeln!(io::stdout(), "PID={pid}\nTMPDIR={tmpdir}");
    let _ = io::stdout().flush();

    let shutdown_path = cli.session_dir.join("shutdown.txt");
    let deadline = Instant::now() + SAFETY_MAX_RUN;
    let mut incremental_seq: u64 = 0;

    while Instant::now() < deadline {
        if shutdown_path.exists() {
            return finish_graceful_shutdown(&shutdown_path);
        }

        let mut req_files: Vec<(String, PathBuf)> = Vec::new();
        if let Ok(entries) = fs::read_dir(&cli.session_dir) {
            for entry in entries.flatten() {
                let name = entry.file_name().to_string_lossy().into_owned();
                if name.starts_with("req-") && name.ends_with(".txt") {
                    req_files.push((name, entry.path()));
                }
            }
        }
        req_files.sort_by(|a, b| a.0.cmp(&b.0));

        if req_files.is_empty() {
            thread::sleep(POLL_INTERVAL);
            continue;
        }

        for (_, req_path) in req_files {
            let Ok(content) = fs::read_to_string(&req_path) else {
                continue;
            };
            let _ = fs::remove_file(&req_path);
            let Some(req) = parse_request(&content) else {
                continue;
            };

            let resp_name = format!("resp-{}.txt", req.id);
            let cancel_path = cli.session_dir.join(format!("cancel-{}.txt", req.id));

            if req.payload == "elaborate" || req.payload.starts_with("elaborate:") {
                incremental_seq += 1;
                let tag = req.payload.strip_prefix("elaborate:").unwrap_or("default");
                let body = format!(
                    "id={}\nsource={}\npid={pid}\nseq={incremental_seq}\nstatus=ok\npayload=elab:{tag}:seq={incremental_seq}\n",
                    req.id, req.source
                );
                let _ = write_atomic(&cli.session_dir, &resp_name, &body);
            } else if req.payload == "slow" {
                while Instant::now() < deadline {
                    if cancel_path.exists() {
                        let _ = fs::remove_file(&cancel_path);
                        let body = format!(
                            "id={}\nsource={}\npid={pid}\nseq={incremental_seq}\nstatus=cancelled\n",
                            req.id, req.source
                        );
                        let _ = write_atomic(&cli.session_dir, &resp_name, &body);
                        break;
                    }
                    if shutdown_path.exists() {
                        return finish_graceful_shutdown(&shutdown_path);
                    }
                    thread::sleep(POLL_INTERVAL);
                }
            } else if req.payload == "delay-stale-after-cancel" {
                while Instant::now() < deadline {
                    if cancel_path.exists() {
                        let _ = fs::remove_file(&cancel_path);
                        thread::sleep(Duration::from_millis(20));
                        let body = format!(
                            "id={}\nsource={}\npid={pid}\nseq={incremental_seq}\nstatus=ok\npayload=stale:source={}\n",
                            req.id, req.source, req.source
                        );
                        let _ = write_atomic(&cli.session_dir, &resp_name, &body);
                        break;
                    }
                    if shutdown_path.exists() {
                        return finish_graceful_shutdown(&shutdown_path);
                    }
                    thread::sleep(POLL_INTERVAL);
                }
            } else if req.payload == "hang" {
                while Instant::now() < deadline {
                    thread::sleep(Duration::from_millis(25));
                }
                return ExitCode::from(1);
            } else if req.payload == "crash" {
                let _ = Command::new("kill").args(["-9", &pid.to_string()]).status();
                while Instant::now() < deadline {
                    thread::sleep(Duration::from_millis(25));
                }
                return ExitCode::from(1);
            } else {
                incremental_seq += 1;
                let body = format!(
                    "id={}\nsource={}\npid={pid}\nseq={incremental_seq}\nstatus=ok\npayload=echo:{}\n",
                    req.id, req.source, req.payload
                );
                let _ = write_atomic(&cli.session_dir, &resp_name, &body);
            }
        }
    }

    ExitCode::from(1)
}
