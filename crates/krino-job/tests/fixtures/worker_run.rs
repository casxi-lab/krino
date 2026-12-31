//! Isolated run-role OS worker fixture for `krino-job` integration tests.
//!
//! Exercises private per-job `TMPDIR` isolation, distinct OS process identity,
//! structured `KRINO_REPORT_FILE` reporting, non-zero exit codes, spinning for
//! cancellation/shutdown, and OOM exhaustion.

#![forbid(unsafe_code)]

use std::env;
use std::fs::{self, OpenOptions};
use std::hint::black_box;
use std::io::{self, Write};
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::thread;
use std::time::{Duration, Instant};

const SAFETY_MAX_RUN: Duration = Duration::from_secs(60);

struct Cli {
    mode: String,
    exit_code: u8,
    stop_file: Option<PathBuf>,
    scratch_marker: String,
}

fn parse_cli() -> Result<Cli, String> {
    let mut args = env::args().skip(1);
    let mut mode = "ok".to_owned();
    let mut exit_code: u8 = 0;
    let mut stop_file: Option<PathBuf> = None;
    let mut scratch_marker = "run-private.txt".to_owned();

    while let Some(arg) = args.next() {
        match arg.as_str() {
            "--mode" => {
                mode = args.next().ok_or_else(|| "missing --mode".to_owned())?;
            }
            "--exit-code" => {
                let raw = args
                    .next()
                    .ok_or_else(|| "missing --exit-code".to_owned())?;
                exit_code = raw
                    .parse::<u8>()
                    .map_err(|_| format!("invalid --exit-code '{raw}'"))?;
            }
            "--stop-file" => {
                stop_file = Some(PathBuf::from(
                    args.next()
                        .ok_or_else(|| "missing --stop-file".to_owned())?,
                ));
            }
            "--scratch-marker" => {
                scratch_marker = args
                    .next()
                    .ok_or_else(|| "missing --scratch-marker".to_owned())?;
            }
            _ => {}
        }
    }

    Ok(Cli {
        mode,
        exit_code,
        stop_file,
        scratch_marker,
    })
}

fn write_report(line: &str) {
    if let Some(path) = env::var_os("KRINO_REPORT_FILE")
        && let Ok(mut f) = OpenOptions::new().create(true).append(true).open(path)
    {
        let _ = f.write_all(line.as_bytes());
        let _ = f.flush();
    }
}

fn spin_until(stop_file: Option<&Path>) {
    let deadline = Instant::now() + SAFETY_MAX_RUN;
    while Instant::now() < deadline {
        if stop_file.is_some_and(Path::exists) {
            break;
        }
        thread::sleep(Duration::from_millis(15));
    }
}

fn main() -> ExitCode {
    let cli = match parse_cli() {
        Ok(c) => c,
        Err(msg) => {
            let _ = writeln!(io::stderr(), "{msg}");
            return ExitCode::from(2);
        }
    };

    let pid = std::process::id();
    let tmpdir = env::var("TMPDIR").unwrap_or_default();
    let _ = writeln!(io::stdout(), "PID={pid}\nTMPDIR={tmpdir}");

    if !tmpdir.is_empty() {
        let marker_path = PathBuf::from(&tmpdir).join(&cli.scratch_marker);
        let payload = format!("run-pid={pid}\n");
        if let Err(err) = fs::write(&marker_path, payload.as_bytes()) {
            let _ = writeln!(io::stderr(), "failed writing private scratch: {err}");
            return ExitCode::from(4);
        }
        match fs::read_to_string(&marker_path) {
            Ok(read_back) if read_back == payload => {
                let _ = writeln!(io::stdout(), "SCRATCH_OK={}", marker_path.display());
            }
            _ => {
                let _ = writeln!(io::stderr(), "private scratch readback mismatch");
                return ExitCode::from(5);
            }
        }
    }
    let _ = io::stdout().flush();

    match cli.mode.as_str() {
        "ok" => {
            if cli.exit_code == 0 {
                write_report("final ok\n");
            }
            ExitCode::from(cli.exit_code)
        }
        "non-zero" => ExitCode::from(if cli.exit_code == 0 { 7 } else { cli.exit_code }),
        "spin" => {
            let _ = writeln!(io::stdout(), "ready");
            let _ = io::stdout().flush();
            spin_until(cli.stop_file.as_deref());
            write_report("final ok\n");
            ExitCode::SUCCESS
        }
        "oom" => {
            const CHUNK: usize = 1024 * 1024;
            let mut held = Vec::new();
            for i in 0..256usize {
                let mut buf = vec![1u8; CHUNK];
                let mut off = 0;
                while off < buf.len() {
                    buf[off] = (i & 0xff) as u8;
                    off += 4096;
                }
                black_box(&buf);
                held.push(buf);
            }
            black_box(&held);
            spin_until(None);
            ExitCode::SUCCESS
        }
        other => {
            let _ = writeln!(io::stderr(), "unknown run worker mode '{other}'");
            ExitCode::from(2)
        }
    }
}
