#![forbid(unsafe_code)]

//! Dedicated proof-checker worker subprocess launched by `krino-check-runner`
//! inside `krino-job`'s `WorkerRole::Check` jobs.

use std::collections::{BTreeMap, btree_map::Entry};
use std::env;
use std::fs::OpenOptions;
use std::io::{self, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode, Stdio};
use std::thread;
use std::time::{Duration, Instant};

use krino_check::checker::{
    CheckerKind, ConRonOutcome, MAX_CHECKER_BINARY_BYTES, ParanoidOutcome, classify_con_ron,
    classify_leanchecker_paranoid, con_ron_args, con_ron_reports_zero_declarations,
    leanchecker_paranoid_args, verify_binary_digest,
};
use krino_check::sha256::Digest;
use krino_check_runner::*;
use krino_job::REPORT_FILE_ENV;

struct WorkerConfig {
    checker: CheckerKind,
    staged_binary: PathBuf,
    expected_sha256: Digest,
    proof: PathBuf,
    proof_sha256: Digest,
    result_file: PathBuf,
    jobs: u32,
    stdout_cap: usize,
    stderr_cap: usize,
}

fn exit_code(code: i32) -> ExitCode {
    ExitCode::from(u8::try_from(code).unwrap_or(1))
}
fn write_sideband(tag: &str, proof_sha256: Digest) -> io::Result<()> {
    let Ok(report_path) = env::var(REPORT_FILE_ENV) else {
        return Ok(());
    };
    let mut file = OpenOptions::new()
        .create(true)
        .append(true)
        .open(report_path)?;
    writeln!(file, "final {tag} digest={proof_sha256}")?;
    file.flush()
}
fn validate_abs_path(raw: &str, flag: &str) -> Result<PathBuf, String> {
    if raw.is_empty() || raw.as_bytes().contains(&0) {
        return Err(format!("{flag} must be a non-empty path without NUL bytes"));
    }
    let path = PathBuf::from(raw);
    if !path.is_absolute() {
        return Err(format!("{flag} must be an absolute path, got {raw:?}"));
    }
    Ok(path)
}

fn parse_args(args: &[String]) -> Result<WorkerConfig, String> {
    const ALLOWED: &str = "--checker --staged-binary --expected-sha256 --proof \
        --proof-sha256 --result-file --jobs --stdout-cap --stderr-cap";
    let mut map: BTreeMap<&str, &str> = BTreeMap::new();
    let mut i = 0usize;
    while i < args.len() {
        let tok = args[i].as_str();
        if !ALLOWED.split(' ').any(|a| a == tok) {
            return Err(format!("unknown argument {tok:?}"));
        }
        let Entry::Vacant(slot) = map.entry(tok) else {
            return Err(format!("duplicate argument {tok:?}"));
        };
        let val = args
            .get(i + 1)
            .ok_or_else(|| format!("missing value for {tok:?}"))?;
        slot.insert(val.as_str());
        i += 2;
    }
    let req = |k: &str| {
        map.get(k)
            .copied()
            .ok_or_else(|| format!("missing required argument {k}"))
    };
    let checker = parse_checker_kind(req("--checker")?)?;
    let jobs = match map.get("--jobs").copied() {
        Some(raw) => {
            if checker != CheckerKind::ConRon {
                return Err("--jobs is only supported for con-ron".to_owned());
            }
            let n: u32 = raw
                .parse()
                .map_err(|_| format!("invalid --jobs value {raw:?}"))?;
            if n == 0 {
                return Err("--jobs must be at least 1".to_owned());
            }
            n
        }
        None => CON_RON_DEFAULT_JOBS,
    };
    let parse_cap = |flag: &str| -> Result<usize, String> {
        let Some(raw) = map.get(flag).copied() else {
            return Ok(DEFAULT_STREAM_CAP_BYTES);
        };
        let cap: usize = raw
            .parse()
            .map_err(|_| format!("invalid {flag} value {raw:?}"))?;
        if cap > DEFAULT_STREAM_CAP_BYTES {
            return Err(format!(
                "{flag} value {cap} exceeds maximum {DEFAULT_STREAM_CAP_BYTES}"
            ));
        }
        Ok(cap)
    };
    Ok(WorkerConfig {
        checker,
        staged_binary: validate_abs_path(req("--staged-binary")?, "--staged-binary")?,
        expected_sha256: parse_strict_lowercase_digest(req("--expected-sha256")?)?,
        proof: validate_abs_path(req("--proof")?, "--proof")?,
        proof_sha256: parse_strict_lowercase_digest(req("--proof-sha256")?)?,
        result_file: validate_abs_path(req("--result-file")?, "--result-file")?,
        jobs,
        stdout_cap: parse_cap("--stdout-cap")?,
        stderr_cap: parse_cap("--stderr-cap")?,
    })
}

/// Reads `memory.peak` from this worker's dedicated `krino-job-*.scope` cgroup
/// v2 directory using safe `std::fs` reads. Returns `None` outside Linux, when
/// not inside a dedicated `krino-job-*.scope` unit, or if unavailable.
#[cfg(target_os = "linux")]
fn read_self_cgroup_memory_peak() -> Option<u64> {
    let text = std::fs::read_to_string("/proc/self/cgroup").ok()?;
    let rel = text
        .lines()
        .find_map(|l| l.strip_prefix("0::").map(str::trim))?;
    if !rel.starts_with('/') || rel.contains("..") || rel.contains('\0') {
        return None;
    }
    let unit = rel.rsplit('/').next()?;
    if !unit.starts_with("krino-job-") || !unit.ends_with(".scope") {
        return None;
    }
    let peak_path = Path::new("/sys/fs/cgroup")
        .join(rel.trim_start_matches('/'))
        .join("memory.peak");
    std::fs::read_to_string(peak_path).ok()?.trim().parse().ok()
}

#[cfg(not(target_os = "linux"))]
fn read_self_cgroup_memory_peak() -> Option<u64> {
    None
}

fn elapsed_ms_since(start: Instant) -> u64 {
    u64::try_from(start.elapsed().as_millis()).unwrap_or(u64::MAX)
}

fn emit_rejected(result_file: &Path, result: &mut WorkerResultFile) -> ExitCode {
    result.fit_within_byte_limit(MAX_WORKER_RESULT_BYTES);
    if let Err(err) = write_result_file_atomic(result_file, result) {
        eprintln!("krino-check-worker failed to write result file: {err}");
    }
    if let Err(err) = write_sideband("check_rejected", result.proof_sha256) {
        eprintln!("krino-check-worker failed to write sideband report: {err}");
    }
    exit_code(WORKER_EXIT_NON_ACCEPTED)
}

fn build_frozen_argv(cfg: &WorkerConfig) -> Result<Vec<String>, String> {
    let proof_str = cfg
        .proof
        .to_str()
        .ok_or_else(|| "proof path is not valid UTF-8".to_owned())?;
    match cfg.checker {
        CheckerKind::ConRon => con_ron_args(cfg.jobs, proof_str).map_err(|e| e.to_string()),
        CheckerKind::LeanCheckerParanoid => {
            leanchecker_paranoid_args(proof_str).map_err(|e| e.to_string())
        }
    }
}

fn run_worker(cfg: WorkerConfig) -> ExitCode {
    let started = Instant::now();
    let fail = |argv, pre_exec, spawn| {
        let mut res = WorkerResultFile::launch_error(
            cfg.checker,
            cfg.proof_sha256,
            argv,
            pre_exec,
            spawn,
            read_self_cgroup_memory_peak(),
            elapsed_ms_since(started),
        );
        emit_rejected(&cfg.result_file, &mut res)
    };

    let argv = match build_frozen_argv(&cfg) {
        Ok(args) => args,
        Err(err) => {
            return fail(
                Vec::new(),
                Some(format!("frozen argument construction failed: {err}")),
                None,
            );
        }
    };

    // Share the worker's process group/session so fallback teardown kills both.
    let staged_binary = cfg.staged_binary;
    let mut cmd = Command::new(&staged_binary);
    cmd.args(&argv)
        .env_clear()
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    if let Some(tmpdir) = env::var_os("TMPDIR")
        && !tmpdir.is_empty()
    {
        cmd.env("TMPDIR", tmpdir);
    }
    if cfg.checker == CheckerKind::LeanCheckerParanoid {
        cmd.env("LEAN_NUM_THREADS", "1");
    }

    // Re-verify the staged binary digest immediately before the initial spawn
    // and before every bounded ETXTBSY retry.
    let mut child = match retry_verified_spawn(
        MAX_ETXTBSY_RETRIES,
        |attempt| {
            thread::sleep(Duration::from_millis(
                u64::from(attempt).saturating_mul(ETXTBSY_RETRY_STEP_MS),
            ))
        },
        |_| {
            verify_binary_digest(
                &staged_binary,
                cfg.expected_sha256,
                MAX_CHECKER_BINARY_BYTES,
            )
            .map(|_| ())
        },
        || cmd.spawn(),
    ) {
        Ok(c) => c,
        Err(VerifiedSpawnError::VerifyFailed { attempt, error }) => {
            return fail(
                argv,
                Some(format!(
                    "pre-exec binary verification failed on attempt {attempt}: {error}"
                )),
                None,
            );
        }
        Err(VerifiedSpawnError::SpawnFailed { error, retries }) => {
            let msg = if is_etxtbsy(&error) {
                format!("ETXTBSY retries exhausted after {retries} retries: {error}")
            } else {
                format!("failed to spawn checker: {error}")
            };
            return fail(argv, None, Some(msg));
        }
    };

    if let Err(err) = write_launch_marker(&cfg.result_file) {
        eprintln!("krino-check-worker failed to write launch marker: {err}");
    }

    let stdout = child.stdout.take().expect("piped stdout");
    let stderr = child.stderr.take().expect("piped stderr");
    let (out_cap, err_cap) = (cfg.stdout_cap, cfg.stderr_cap);
    let out_thread = match thread::Builder::new()
        .name("krino-check-stdout".to_owned())
        .spawn(move || drain_stream_bounded_to_eof(stdout, out_cap))
    {
        Ok(h) => h,
        Err(err) => {
            let _ = child.kill();
            let _ = child.wait();
            return fail(
                argv,
                None,
                Some(format!("failed to spawn stdout reader thread: {err}")),
            );
        }
    };
    let err_thread = match thread::Builder::new()
        .name("krino-check-stderr".to_owned())
        .spawn(move || drain_stream_bounded_to_eof(stderr, err_cap))
    {
        Ok(h) => h,
        Err(err) => {
            let _ = child.kill();
            let _ = child.wait();
            let _ = out_thread.join();
            return fail(
                argv,
                None,
                Some(format!("failed to spawn stderr reader thread: {err}")),
            );
        }
    };

    let wait_res = child.wait();
    let mut pipe_err: Option<String> = None;
    let mut join_stream =
        |h: thread::JoinHandle<io::Result<BoundedStreamCapture>>, name: &str| match h.join() {
            Ok(Ok(c)) => (c.text, c.truncated),
            Ok(Err(e)) => {
                pipe_err.get_or_insert_with(|| format!("{name} pipe read failed: {e}"));
                (String::new(), false)
            }
            Err(_) => {
                pipe_err.get_or_insert_with(|| format!("{name} reader thread panicked"));
                (String::new(), false)
            }
        };
    let (stdout_text, stdout_truncated) = join_stream(out_thread, "stdout");
    let (stderr_text, stderr_truncated) = join_stream(err_thread, "stderr");
    let (peak_memory_bytes, elapsed_ms) =
        (read_self_cgroup_memory_peak(), elapsed_ms_since(started));

    let status = match (wait_res, pipe_err) {
        (Ok(s), None) => s,
        (res, pipe) => {
            let msg = match res {
                Err(e) => format!("failed waiting for checker process: {e}"),
                Ok(_) => pipe.unwrap_or_else(|| "pipe read failed".to_owned()),
            };
            let mut r = WorkerResultFile::launch_error(
                cfg.checker,
                cfg.proof_sha256,
                argv,
                None,
                Some(msg),
                peak_memory_bytes,
                elapsed_ms,
            );
            (r.stdout, r.stdout_truncated) = (stdout_text, stdout_truncated);
            (r.stderr, r.stderr_truncated) = (stderr_text, stderr_truncated);
            return emit_rejected(&cfg.result_file, &mut r);
        }
    };

    let code = status.code();
    #[cfg(unix)]
    let signal = {
        use std::os::unix::process::ExitStatusExt;
        status.signal()
    };
    #[cfg(not(unix))]
    let signal: Option<i32> = None;

    let spawn_error = (code.is_none() && signal.is_none())
        .then(|| "checker terminated without exit code or signal".to_owned());
    let pre_trim_zero_decl =
        cfg.checker == CheckerKind::ConRon && con_ron_reports_zero_declarations(&stdout_text);

    let mut result = WorkerResultFile {
        schema: WORKER_RESULT_SCHEMA.to_owned(),
        checker: cfg.checker,
        proof_sha256: cfg.proof_sha256,
        argv,
        pre_exec_error: None,
        spawn_error,
        exit_code: code,
        signal,
        stdout: stdout_text,
        stdout_truncated,
        stderr: stderr_text,
        stderr_truncated,
        peak_memory_bytes,
        elapsed_ms,
    };
    result.fit_within_byte_limit(MAX_WORKER_RESULT_BYTES);
    let accepted = !pre_trim_zero_decl
        && match cfg.checker {
            CheckerKind::ConRon => {
                !result.stdout_truncated
                    && classify_con_ron(result.process_status(), &result.stdout)
                        == ConRonOutcome::Accepted
            }
            CheckerKind::LeanCheckerParanoid => {
                classify_leanchecker_paranoid(result.process_status()) == ParanoidOutcome::Accepted
            }
        };
    if let Err(err) = write_result_file_atomic(&cfg.result_file, &result) {
        eprintln!("krino-check-worker failed to write result file atomically: {err}");
        let _ = write_sideband("check_rejected", cfg.proof_sha256);
        return exit_code(WORKER_EXIT_NON_ACCEPTED);
    }
    let tag = if accepted {
        "check_accepted"
    } else {
        "check_rejected"
    };
    if let Err(err) = write_sideband(tag, cfg.proof_sha256) {
        eprintln!("krino-check-worker failed to write sideband report: {err}");
        return exit_code(WORKER_EXIT_NON_ACCEPTED);
    }
    if accepted {
        ExitCode::SUCCESS
    } else {
        exit_code(WORKER_EXIT_NON_ACCEPTED)
    }
}

fn main() -> ExitCode {
    let args: Result<Vec<String>, _> = env::args_os()
        .skip(1)
        .map(std::ffi::OsString::into_string)
        .collect();
    let Ok(args) = args else {
        eprintln!("krino-check-worker usage error: non-UTF-8 argument");
        return exit_code(WORKER_EXIT_USAGE);
    };
    match parse_args(&args) {
        Ok(cfg) => run_worker(cfg),
        Err(err) => {
            eprintln!("krino-check-worker usage error: {err}");
            exit_code(WORKER_EXIT_USAGE)
        }
    }
}
