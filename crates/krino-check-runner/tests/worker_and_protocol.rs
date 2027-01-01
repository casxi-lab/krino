#![forbid(unsafe_code)]

//! Portable unit and direct worker-subprocess tests for `krino-check-runner`
//! budgets, worker JSON protocol, atomic result writes, bounded EOF pipe
//! draining, bounded `ETXTBSY` retry logic, and runner-side reclassification
//! cross-checks.

use std::fs;
use std::io::{self, Cursor};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::{Mutex, MutexGuard, PoisonError};

use krino_check::checker::{
    CheckerKind, ConRonOutcome, ParanoidOutcome, con_ron_reports_zero_declarations,
};
use krino_check::sha256::{Digest, sha256};
use krino_check_runner::{
    CON_RON_DEFAULT_JOBS, CON_RON_DEFAULT_MEMORY_HARD_BYTES, CON_RON_DEFAULT_MEMORY_SOFT_BYTES,
    CheckerBudget, CheckerBudgetError, DEFAULT_GRACE_PERIOD_NS, DEFAULT_STREAM_CAP_BYTES,
    DEFAULT_TIME_LIMIT_NS, DualCheckBudgets, LAUNCH_MARKER_FILENAME, MAX_ERROR_NOTE_BYTES,
    MAX_ETXTBSY_RETRIES, MAX_WORKER_RESULT_BYTES, PARANOID_DEFAULT_MEMORY_HARD_BYTES,
    PARANOID_DEFAULT_MEMORY_SOFT_BYTES, PARANOID_DEFAULT_THREADS, ResultFileReadError,
    VerifiedSpawnError, WORKER_EXIT_NON_ACCEPTED, WORKER_EXIT_USAGE, WORKER_RESULT_SCHEMA,
    WorkerResultFile, drain_stream_bounded_to_eof, is_etxtbsy, launch_marker_path,
    read_and_validate_worker_result, read_launch_marker, reclassify_con_ron_outcome,
    reclassify_paranoid_outcome, retry_verified_spawn, temp_result_path, write_launch_marker,
    write_result_file_atomic,
};
use krino_job::{
    BudgetKind, CancelDetail, CancelReason, CompletedOutcome, CompletionKind, ExhaustionDetail,
    FailureReason, FinalReportKind, HandoffDir, HandoffReport, REPORT_FILE_ENV, SemanticError,
    SnapshotDigest, TerminalState,
};

static SUBPROCESS_TEST_LOCK: Mutex<()> = Mutex::new(());

fn lock_subprocess_tests() -> MutexGuard<'static, ()> {
    SUBPROCESS_TEST_LOCK
        .lock()
        .unwrap_or_else(PoisonError::into_inner)
}

fn test_handoff_dir(label: &str) -> HandoffDir {
    let root = PathBuf::from(env!("CARGO_TARGET_TMPDIR"));
    fs::create_dir_all(&root).expect("create target tmpdir");
    HandoffDir::new_in(&root, label).expect("create handoff dir")
}

fn sample_digest(byte: u8) -> Digest {
    let hex = format!("{byte:02x}").repeat(32);
    Digest::from_hex(&hex).expect("valid hex digest")
}

fn sample_result(checker: CheckerKind, proof_sha256: Digest, exit_code: i32) -> WorkerResultFile {
    WorkerResultFile {
        schema: WORKER_RESULT_SCHEMA.to_owned(),
        checker,
        proof_sha256,
        argv: vec!["--verified".to_owned(), "/abs/proof.ndjson".to_owned()],
        pre_exec_error: None,
        spawn_error: None,
        exit_code: Some(exit_code),
        signal: None,
        stdout: String::new(),
        stdout_truncated: false,
        stderr: String::new(),
        stderr_truncated: false,
        peak_memory_bytes: Some(12_345_678),
        elapsed_ms: 42,
    }
}

fn sideband(kind: FinalReportKind, digest: Digest) -> HandoffReport {
    HandoffReport {
        final_kind: Some(kind),
        digest: Some(SnapshotDigest::new(*digest.as_bytes())),
        export_relpath: None,
        export_size: None,
        stages_reported: 0,
        protocol_error: None,
    }
}

#[cfg(unix)]
fn write_executable_script(path: &Path, body: &str) -> Digest {
    use std::os::unix::fs::PermissionsExt;
    fs::write(path, body.as_bytes()).expect("write script");
    fs::set_permissions(path, fs::Permissions::from_mode(0o700)).expect("chmod script");
    sha256(body.as_bytes())
}

#[test]
fn named_default_budgets_and_validation() {
    let defaults = DualCheckBudgets::default();
    assert!(defaults.validate().is_ok());

    assert_eq!(defaults.con_ron.parallelism, CON_RON_DEFAULT_JOBS);
    assert_eq!(defaults.con_ron.time_limit_ns, Some(DEFAULT_TIME_LIMIT_NS));
    assert_eq!(defaults.con_ron.grace_period_ns, DEFAULT_GRACE_PERIOD_NS);
    assert_eq!(
        defaults.con_ron.memory_soft_bytes,
        Some(CON_RON_DEFAULT_MEMORY_SOFT_BYTES)
    );
    assert_eq!(
        defaults.con_ron.memory_hard_bytes,
        Some(CON_RON_DEFAULT_MEMORY_HARD_BYTES)
    );
    assert_eq!(defaults.con_ron.stdout_cap_bytes, DEFAULT_STREAM_CAP_BYTES);
    assert_eq!(defaults.con_ron.stderr_cap_bytes, DEFAULT_STREAM_CAP_BYTES);

    assert_eq!(
        defaults.leanchecker_paranoid.parallelism,
        PARANOID_DEFAULT_THREADS
    );
    assert_eq!(
        defaults.leanchecker_paranoid.memory_soft_bytes,
        Some(PARANOID_DEFAULT_MEMORY_SOFT_BYTES)
    );
    assert_eq!(
        defaults.leanchecker_paranoid.memory_hard_bytes,
        Some(PARANOID_DEFAULT_MEMORY_HARD_BYTES)
    );

    assert!(
        CheckerBudget::con_ron_default()
            .with_parallelism(4)
            .to_job_budget(CheckerKind::ConRon)
            .is_ok()
    );
    assert!(matches!(
        CheckerBudget::con_ron_default()
            .with_parallelism(0)
            .to_job_budget(CheckerKind::ConRon),
        Err(CheckerBudgetError::JobBudget(_))
    ));
    assert_eq!(
        CheckerBudget::leanchecker_paranoid_default()
            .with_parallelism(2)
            .to_job_budget(CheckerKind::LeanCheckerParanoid),
        Err(CheckerBudgetError::UnsupportedParanoidParallelism(2))
    );
    assert!(matches!(
        CheckerBudget::con_ron_default()
            .with_memory_limits(Some(512), Some(256))
            .to_job_budget(CheckerKind::ConRon),
        Err(CheckerBudgetError::JobBudget(_))
    ));
    assert_eq!(
        CheckerBudget::con_ron_default()
            .with_stream_caps(DEFAULT_STREAM_CAP_BYTES + 1, DEFAULT_STREAM_CAP_BYTES)
            .to_job_budget(CheckerKind::ConRon),
        Err(CheckerBudgetError::StdoutCapTooLarge {
            cap: DEFAULT_STREAM_CAP_BYTES + 1,
            max: DEFAULT_STREAM_CAP_BYTES,
        })
    );
}

#[test]
fn worker_result_json_roundtrip_and_strict_rejections() {
    let digest = sample_digest(0xab);
    let mut rf = sample_result(CheckerKind::ConRon, digest, 0);
    rf.stdout = "line1\n\"quoted\"\t\u{0001}end".to_owned();
    rf.stderr = "note: hoisted".to_owned();

    let raw = rf.to_json_string();
    let parsed = WorkerResultFile::from_json_str(&raw).expect("parse roundtrip");
    assert_eq!(parsed, rf);

    // Reject unknown key.
    let with_extra = format!("{},\"extra\":1}}", &raw[..raw.len() - 1]);
    assert!(WorkerResultFile::from_json_str(&with_extra).is_err());

    // Reject wrong schema.
    let bad_schema = raw.replace(WORKER_RESULT_SCHEMA, "krino.check-worker-result/99");
    assert!(WorkerResultFile::from_json_str(&bad_schema).is_err());

    // Reject uppercase hex in proof_sha256.
    let upper = raw.replace(&digest.to_string(), &digest.to_string().to_uppercase());
    assert!(WorkerResultFile::from_json_str(&upper).is_err());

    // Reject mutually exclusive exit_code + signal.
    let mut both = rf.clone();
    both.signal = Some(9);
    assert!(both.validate().is_err());

    // Reject missing exit_code, signal, and launch error.
    let mut neither = rf.clone();
    neither.exit_code = None;
    assert!(neither.validate().is_err());

    // Reject non-positive signal.
    let mut bad_sig = rf.clone();
    bad_sig.exit_code = None;
    bad_sig.signal = Some(0);
    assert!(bad_sig.validate().is_err());

    // Fit within 192 KiB even when heavy JSON escaping expands control bytes 6x,
    // without wiping stdout to empty.
    let mut escaped = rf.clone();
    escaped.stdout = "\u{0001}".repeat(DEFAULT_STREAM_CAP_BYTES);
    escaped.stderr = "\u{0002}".repeat(DEFAULT_STREAM_CAP_BYTES);
    assert!(escaped.to_json_string().len() > MAX_WORKER_RESULT_BYTES);
    escaped.fit_within_byte_limit(MAX_WORKER_RESULT_BYTES);
    assert!(escaped.to_json_string().len() <= MAX_WORKER_RESULT_BYTES);
    assert!(escaped.stdout_truncated);
    assert!(escaped.stderr_truncated);
    assert!(
        escaped.stdout.len() > 30_000,
        "exact escaped-byte trim must retain prefix rather than clearing stdout"
    );
    assert!(WorkerResultFile::from_json_str(&escaped.to_json_string()).is_ok());

    // Zero-declaration defense line survives exact escaped-byte truncation on con-ron exit 0.
    let mut zero_escaped = rf.clone();
    zero_escaped.stdout = format!(
        "{}\ncon-ron: accepted 0 declarations in 1ms\n",
        "\u{0001}".repeat(40_000)
    );
    zero_escaped.fit_within_byte_limit(MAX_WORKER_RESULT_BYTES);
    assert!(zero_escaped.to_json_string().len() <= MAX_WORKER_RESULT_BYTES);
    assert!(zero_escaped.stdout_truncated);
    assert!(con_ron_reports_zero_declarations(&zero_escaped.stdout));
    assert!(WorkerResultFile::from_json_str(&zero_escaped.to_json_string()).is_ok());

    // Oversized pre_exec_error / spawn_error notes are capped at MAX_ERROR_NOTE_BYTES
    // on UTF-8 boundaries with explicit "...[truncated]" marker (3-byte '€' hits
    // a non-char-boundary cut at 4082 % 3 == 2).
    let long_err = "€".repeat(MAX_ERROR_NOTE_BYTES);
    let mut pre_err_rf = WorkerResultFile::launch_error(
        CheckerKind::ConRon,
        digest,
        vec!["--verified".to_owned(), "/abs/proof.ndjson".to_owned()],
        Some(long_err.clone()),
        None,
        None,
        1,
    );
    pre_err_rf.fit_within_byte_limit(MAX_WORKER_RESULT_BYTES);
    assert!(
        pre_err_rf
            .pre_exec_error
            .as_deref()
            .is_some_and(|s| s.len() <= MAX_ERROR_NOTE_BYTES && s.ends_with("...[truncated]"))
    );
    assert!(WorkerResultFile::from_json_str(&pre_err_rf.to_json_string()).is_ok());

    let mut spawn_err_rf = WorkerResultFile::launch_error(
        CheckerKind::ConRon,
        digest,
        vec!["--verified".to_owned(), "/abs/proof.ndjson".to_owned()],
        None,
        Some(long_err),
        None,
        1,
    );
    spawn_err_rf.fit_within_byte_limit(MAX_WORKER_RESULT_BYTES);
    assert!(
        spawn_err_rf
            .spawn_error
            .as_deref()
            .is_some_and(|s| s.len() <= MAX_ERROR_NOTE_BYTES && s.ends_with("...[truncated]"))
    );
    assert!(WorkerResultFile::from_json_str(&spawn_err_rf.to_json_string()).is_ok());

    // Oversized fixed argv still exceeds MAX_WORKER_RESULT_BYTES after trimming
    // and is rejected fail-closed by read_and_validate_worker_result as TooLarge.
    let mut dir = test_handoff_dir("oversized-argv");
    let mut huge_argv = rf;
    huge_argv.argv = vec!["a".repeat(MAX_WORKER_RESULT_BYTES + 1024)];
    huge_argv.fit_within_byte_limit(MAX_WORKER_RESULT_BYTES);
    let huge_path = dir.path().join("huge-argv.json");
    write_result_file_atomic(&huge_path, &huge_argv).expect("write huge argv");
    assert_eq!(
        read_and_validate_worker_result(&huge_path, CheckerKind::ConRon, digest),
        Err(ResultFileReadError::TooLarge {
            max_bytes: MAX_WORKER_RESULT_BYTES,
        })
    );
    dir.cleanup().expect("cleanup");

    // Table-driven JSON parser rejections: duplicate keys, trailing data, deep nesting.
    let dup_key = format!("{{\"schema\":\"a\",{}", &raw[1..]);
    let trailing = format!("{raw} trailing");
    let deep_nest = r#"{"a":[[[[[[1]]]]]]}"#;
    for (label, bad_json, expected_substr) in [
        ("duplicate_key", dup_key.as_str(), ""),
        ("trailing_data", trailing.as_str(), ""),
        ("excessive_depth", deep_nest, "nesting depth"),
    ] {
        let Err(err) = WorkerResultFile::from_json_str(bad_json) else {
            panic!("{label} must be rejected");
        };
        if !expected_substr.is_empty() {
            assert!(
                err.contains(expected_substr),
                "{label} error {err:?} must mention {expected_substr:?}"
            );
        }
    }
}

#[test]
fn drain_stream_bounded_to_eof_drains_all_bytes_and_flags_truncation() {
    let payload = vec![b'x'; DEFAULT_STREAM_CAP_BYTES + 25_000];
    let mut cursor = Cursor::new(payload.as_slice());
    let cap = drain_stream_bounded_to_eof(&mut cursor, DEFAULT_STREAM_CAP_BYTES).expect("drain");
    assert_eq!(cursor.position() as usize, payload.len());
    assert_eq!(cap.total_bytes as usize, payload.len());
    assert_eq!(cap.text.len(), DEFAULT_STREAM_CAP_BYTES);
    assert!(cap.truncated);

    let small = b"exact fit";
    let cap_small =
        drain_stream_bounded_to_eof(Cursor::new(small.as_slice()), small.len()).expect("drain");
    assert!(!cap_small.truncated);
    assert_eq!(cap_small.text, "exact fit");
    assert_eq!(cap_small.total_bytes as usize, small.len());
}

#[test]
fn write_result_file_atomic_uses_create_new_and_rejects_preexisting_tmp() {
    let mut dir = test_handoff_dir("atomic-tmp");
    let target = dir.path().join("result.json");
    let tmp = temp_result_path(&target);
    let digest = sample_digest(0x11);
    let rf = sample_result(CheckerKind::ConRon, digest, 0);

    // Pre-existing regular .tmp file must cause AlreadyExists without overwrite.
    fs::write(&tmp, b"preexisting-sentinel").expect("write tmp");
    let err = write_result_file_atomic(&target, &rf).expect_err("must reject preexisting tmp");
    assert_eq!(err.kind(), io::ErrorKind::AlreadyExists);
    assert_eq!(fs::read(&tmp).expect("read tmp"), b"preexisting-sentinel");
    assert!(!target.exists());
    fs::remove_file(&tmp).expect("remove tmp");

    // Pre-existing symlink .tmp must also be rejected without following target.
    #[cfg(unix)]
    {
        let victim = dir.path().join("victim");
        fs::write(&victim, b"untouched").expect("write victim");
        std::os::unix::fs::symlink(&victim, &tmp).expect("symlink tmp");
        let err = write_result_file_atomic(&target, &rf).expect_err("must reject tmp symlink");
        assert_eq!(err.kind(), io::ErrorKind::AlreadyExists);
        assert_eq!(fs::read(victim).expect("read victim"), b"untouched");
        fs::remove_file(&tmp).expect("remove symlink");
    }

    // Clean write succeeds and leaves no .tmp behind.
    write_result_file_atomic(&target, &rf).expect("atomic write");
    assert!(!tmp.exists());
    let loaded =
        read_and_validate_worker_result(&target, CheckerKind::ConRon, digest).expect("read back");
    assert_eq!(loaded, rf);

    dir.cleanup().expect("cleanup");
}

#[test]
fn read_and_validate_worker_result_rejects_oversize_symlink_and_mismatches() {
    let mut dir = test_handoff_dir("read-validate");
    let digest = sample_digest(0x22);
    let other_digest = sample_digest(0x33);

    // Missing file.
    let missing = dir.path().join("missing.json");
    assert_eq!(
        read_and_validate_worker_result(&missing, CheckerKind::ConRon, digest),
        Err(ResultFileReadError::Missing)
    );

    // Oversized > 192 KiB.
    let oversized = dir.path().join("oversized.json");
    fs::write(&oversized, vec![b' '; MAX_WORKER_RESULT_BYTES + 1]).expect("write oversized");
    assert_eq!(
        read_and_validate_worker_result(&oversized, CheckerKind::ConRon, digest),
        Err(ResultFileReadError::TooLarge {
            max_bytes: MAX_WORKER_RESULT_BYTES,
        })
    );

    // Valid file with checker & digest mismatch checks.
    let valid = dir.path().join("valid.json");
    let rf = sample_result(CheckerKind::ConRon, digest, 0);
    write_result_file_atomic(&valid, &rf).expect("write valid");
    assert_eq!(
        read_and_validate_worker_result(&valid, CheckerKind::LeanCheckerParanoid, digest),
        Err(ResultFileReadError::CheckerMismatch {
            expected: CheckerKind::LeanCheckerParanoid,
            actual: CheckerKind::ConRon,
        })
    );
    assert_eq!(
        read_and_validate_worker_result(&valid, CheckerKind::ConRon, other_digest),
        Err(ResultFileReadError::ProofDigestMismatch {
            expected: other_digest,
            actual: digest,
        })
    );

    // Symlink to a valid file is rejected.
    #[cfg(unix)]
    {
        let link = dir.path().join("link.json");
        std::os::unix::fs::symlink(&valid, &link).expect("create symlink");
        assert_eq!(
            read_and_validate_worker_result(&link, CheckerKind::ConRon, digest),
            Err(ResultFileReadError::NotRegularFile)
        );
    }

    dir.cleanup().expect("cleanup");
}

#[test]
fn retry_verified_spawn_bounds_retries_and_short_circuits_other_errors() {
    // 1. Bounded ETXTBSY retries succeed on 4th attempt, calling verify before every spawn.
    let mut spawn_attempts = 0u32;
    let mut slept = Vec::new();
    let mut verify_attempts = Vec::new();
    let ok = retry_verified_spawn(
        MAX_ETXTBSY_RETRIES,
        |n| slept.push(n),
        |a| {
            verify_attempts.push(a);
            Ok::<(), &str>(())
        },
        || {
            spawn_attempts += 1;
            if spawn_attempts <= 3 {
                Err(io::Error::from(io::ErrorKind::ExecutableFileBusy))
            } else {
                Ok("spawned")
            }
        },
    )
    .expect("succeeds on 4th attempt");
    assert_eq!(ok, "spawned");
    assert_eq!(slept, [1, 2, 3]);
    assert_eq!(verify_attempts, [0, 1, 2, 3]);

    // 2. Exhausted ETXTBSY retries (simulated via raw errno 26), verifying before each spawn.
    let mut exhaust_verifies = Vec::new();
    let res = retry_verified_spawn(
        2,
        |_| {},
        |a| {
            exhaust_verifies.push(a);
            Ok::<(), &str>(())
        },
        || -> io::Result<()> { Err(io::Error::from_raw_os_error(26)) },
    );
    match res {
        Err(VerifiedSpawnError::SpawnFailed { error, retries }) => {
            assert!(is_etxtbsy(&error));
            assert_eq!(retries, 2);
        }
        other => panic!("expected SpawnFailed, got {other:?}"),
    }
    assert_eq!(exhaust_verifies, [0, 1, 2]);

    // 3. Non-ETXTBSY error fails immediately with zero retries and a single verify.
    let mut short_verifies = Vec::new();
    let res = retry_verified_spawn(
        MAX_ETXTBSY_RETRIES,
        |_| panic!("must not retry NotFound"),
        |a| {
            short_verifies.push(a);
            Ok::<(), &str>(())
        },
        || -> io::Result<()> { Err(io::Error::from(io::ErrorKind::NotFound)) },
    );
    match res {
        Err(VerifiedSpawnError::SpawnFailed { error, retries }) => {
            assert_eq!(error.kind(), io::ErrorKind::NotFound);
            assert_eq!(retries, 0);
        }
        other => panic!("expected SpawnFailed, got {other:?}"),
    }
    assert_eq!(short_verifies, [0]);
}

#[test]
fn retry_verified_spawn_re_verifies_before_every_etxtbsy_retry() {
    // Attempt 0 verifies OK and hits ETXTBSY; attempt 1 verification fails ->
    // aborts immediately without invoking spawn a second time.
    let mut verify_attempts = Vec::new();
    let mut slept = Vec::new();
    let mut spawn_calls = 0u32;
    let res: Result<(), VerifiedSpawnError<&str>> = retry_verified_spawn(
        MAX_ETXTBSY_RETRIES,
        |n| slept.push(n),
        |attempt| {
            verify_attempts.push(attempt);
            if attempt == 0 {
                Ok(())
            } else {
                Err("digest changed during ETXTBSY window")
            }
        },
        || {
            spawn_calls += 1;
            Err(io::Error::from(io::ErrorKind::ExecutableFileBusy))
        },
    );
    assert!(matches!(
        res,
        Err(VerifiedSpawnError::VerifyFailed {
            attempt: 1,
            error: "digest changed during ETXTBSY window"
        })
    ));
    assert_eq!(verify_attempts, [0, 1]);
    assert_eq!(slept, [1]);
    assert_eq!(
        spawn_calls, 1,
        "spawn must not be called after failed re-verify"
    );
}

#[test]
fn reclassification_cross_check_matrix() {
    let digest = sample_digest(0x44);
    let other_digest = sample_digest(0x55);
    let ok_term = TerminalState::Completed(CompletedOutcome::Succeeded(CompletionKind::Standard));
    let rej_term = TerminalState::Completed(CompletedOutcome::SemanticError(
        SemanticError::CheckerRejected,
    ));
    let hr_ok = sideband(FinalReportKind::CheckAccepted, digest);
    let hr_rej = sideband(FinalReportKind::CheckRejected, digest);
    let exp_argv = ["--verified".to_owned(), "/abs/proof.ndjson".to_owned()];

    // Consistent con-ron accept.
    let cr_ok = sample_result(CheckerKind::ConRon, digest, 0);
    let r = reclassify_con_ron_outcome(ok_term, Some(&hr_ok), digest, &exp_argv, Ok(&cr_ok));
    assert_eq!(r.outcome, ConRonOutcome::Accepted);
    assert!(r.discrepancy.is_none());

    // Mismatched argv on Succeeded or CheckerRejected degrades to Error.
    let mut cr_bad_argv = cr_ok.clone();
    cr_bad_argv.argv = vec!["--trusted".to_owned(), "/abs/proof.ndjson".to_owned()];
    let r = reclassify_con_ron_outcome(ok_term, Some(&hr_ok), digest, &exp_argv, Ok(&cr_bad_argv));
    assert_eq!(r.outcome, ConRonOutcome::Error);
    assert!(r.discrepancy.as_deref().is_some_and(|d| d.contains("argv")));
    let mut cr_rej_bad_argv = sample_result(CheckerKind::ConRon, digest, 1);
    cr_rej_bad_argv.argv = vec!["--trusted".to_owned(), "/abs/proof.ndjson".to_owned()];
    let r = reclassify_con_ron_outcome(
        rej_term,
        Some(&hr_rej),
        digest,
        &exp_argv,
        Ok(&cr_rej_bad_argv),
    );
    assert_eq!(r.outcome, ConRonOutcome::Error);
    assert!(r.discrepancy.as_deref().is_some_and(|d| d.contains("argv")));

    // Contradictory: succeeded job but exit 0 with zero declarations -> Error.
    let mut cr_zero = sample_result(CheckerKind::ConRon, digest, 0);
    cr_zero.stdout = "con-ron: accepted 0 declarations in 1ms\n".to_owned();
    let r = reclassify_con_ron_outcome(ok_term, Some(&hr_ok), digest, &exp_argv, Ok(&cr_zero));
    assert_eq!(r.outcome, ConRonOutcome::Error);
    assert!(r.zero_declarations);
    assert!(r.discrepancy.is_some());

    // Fail-closed: con-ron exit 0 with truncated stdout cannot confirm absence
    // of zero-declaration output, under both CheckerRejected and Succeeded.
    let mut cr_trunc = sample_result(CheckerKind::ConRon, digest, 0);
    cr_trunc.stdout = "con-ron:".to_owned();
    cr_trunc.stdout_truncated = true;
    let r = reclassify_con_ron_outcome(rej_term, Some(&hr_rej), digest, &exp_argv, Ok(&cr_trunc));
    assert_eq!(r.outcome, ConRonOutcome::Error);
    assert!(
        r.discrepancy
            .as_deref()
            .is_some_and(|d| d.contains("truncated") && d.contains("zero-declaration"))
    );
    let r = reclassify_con_ron_outcome(ok_term, Some(&hr_ok), digest, &exp_argv, Ok(&cr_trunc));
    assert_eq!(r.outcome, ConRonOutcome::Error);
    assert!(
        r.discrepancy
            .as_deref()
            .is_some_and(|d| d.contains("contradictory") && d.contains("truncated"))
    );

    // Contradictory: succeeded job but exit 1 in result file -> Error.
    let cr_exit1 = sample_result(CheckerKind::ConRon, digest, 1);
    let r = reclassify_con_ron_outcome(ok_term, Some(&hr_ok), digest, &exp_argv, Ok(&cr_exit1));
    assert_eq!(r.outcome, ConRonOutcome::Error);
    assert!(r.discrepancy.is_some());

    // Succeeded job with missing result file -> Error.
    let r = reclassify_con_ron_outcome(
        ok_term,
        Some(&hr_ok),
        digest,
        &exp_argv,
        Err(&ResultFileReadError::Missing),
    );
    assert_eq!(r.outcome, ConRonOutcome::Error);

    // Succeeded job with mismatched proof digest in result file -> Error.
    let cr_wrong_digest = sample_result(CheckerKind::ConRon, other_digest, 0);
    let r = reclassify_con_ron_outcome(
        ok_term,
        Some(&hr_ok),
        digest,
        &exp_argv,
        Ok(&cr_wrong_digest),
    );
    assert_eq!(r.outcome, ConRonOutcome::Error);

    // CheckerRejected + exit 1/2/3 -> Rejected / Declined / Error.
    assert_eq!(
        reclassify_con_ron_outcome(rej_term, Some(&hr_rej), digest, &exp_argv, Ok(&cr_exit1))
            .outcome,
        ConRonOutcome::Rejected
    );
    let cr_exit2 = sample_result(CheckerKind::ConRon, digest, 2);
    assert_eq!(
        reclassify_con_ron_outcome(rej_term, Some(&hr_rej), digest, &exp_argv, Ok(&cr_exit2))
            .outcome,
        ConRonOutcome::Declined
    );
    // CheckerRejected + contradictory exit 0 -> Error.
    let r = reclassify_con_ron_outcome(rej_term, Some(&hr_rej), digest, &exp_argv, Ok(&cr_ok));
    assert_eq!(r.outcome, ConRonOutcome::Error);
    assert!(r.discrepancy.is_some());

    // Paranoid exit 1 with misleading "accepts" stdout -> NotAccepted.
    let mut par_exit1 = sample_result(CheckerKind::LeanCheckerParanoid, digest, 1);
    par_exit1.stdout = "Lean default kernel accepts the solution\n".to_owned();
    let r = reclassify_paranoid_outcome(rej_term, Some(&hr_rej), digest, &exp_argv, Ok(&par_exit1));
    assert_eq!(r.outcome, ParanoidOutcome::NotAccepted);
    assert!(r.discrepancy.is_none());

    // ResourceExhausted maps to ResourceExhausted with or without result file.
    let oom_term = TerminalState::ResourceExhausted(ExhaustionDetail {
        kind: BudgetKind::Memory,
        forced: true,
    });
    assert_eq!(
        reclassify_con_ron_outcome(
            oom_term,
            None,
            digest,
            &exp_argv,
            Err(&ResultFileReadError::Missing)
        )
        .outcome,
        ConRonOutcome::ResourceExhausted
    );
    assert_eq!(
        reclassify_paranoid_outcome(oom_term, None, digest, &exp_argv, Ok(&par_exit1)).outcome,
        ParanoidOutcome::ResourceExhausted
    );

    // All FailureReason variants and Cancelled map fail-closed to Error.
    for reason in [
        FailureReason::WorkerCrash,
        FailureReason::ProtocolError,
        FailureReason::InvalidRoleDeclaration,
        FailureReason::InternalError,
    ] {
        let term = TerminalState::Failed(reason);
        assert_eq!(
            reclassify_con_ron_outcome(term, None, digest, &exp_argv, Ok(&cr_ok)).outcome,
            ConRonOutcome::Error
        );
        assert_eq!(
            reclassify_paranoid_outcome(term, None, digest, &exp_argv, Ok(&par_exit1)).outcome,
            ParanoidOutcome::Error
        );
    }
    let cancel_term = TerminalState::Cancelled(CancelDetail {
        reason: CancelReason::UserStop,
        forced: false,
        budget_note: None,
    });
    assert_eq!(
        reclassify_con_ron_outcome(cancel_term, None, digest, &exp_argv, Ok(&cr_ok)).outcome,
        ConRonOutcome::Error
    );
}

#[cfg(unix)]
#[test]
fn worker_cli_rejects_bad_arguments_with_usage_exit() {
    let _guard = lock_subprocess_tests();
    let worker = env!("CARGO_BIN_EXE_krino-check-worker");
    let mut dir = test_handoff_dir("worker-usage");
    let report = dir.path().join("report.txt");
    let digest = sample_digest(0x66).to_string();

    // Unknown argument.
    let out = Command::new(worker)
        .args(["--bogus", "1"])
        .env(REPORT_FILE_ENV, &report)
        .output()
        .expect("run worker");
    assert_eq!(out.status.code(), Some(WORKER_EXIT_USAGE));
    assert!(!report.exists());

    // --jobs passed for leanchecker-paranoid.
    let out = Command::new(worker)
        .args([
            "--checker",
            "leanchecker-paranoid",
            "--staged-binary",
            "/bin/true",
            "--expected-sha256",
            &digest,
            "--proof",
            "/abs/proof.ndjson",
            "--proof-sha256",
            &digest,
            "--result-file",
            &dir.path().join("res.json").to_string_lossy(),
            "--jobs",
            "1",
        ])
        .env(REPORT_FILE_ENV, report)
        .output()
        .expect("run worker");
    assert_eq!(out.status.code(), Some(WORKER_EXIT_USAGE));

    // Relative proof path.
    let out = Command::new(worker)
        .args([
            "--checker",
            "con-ron",
            "--staged-binary",
            "/bin/true",
            "--expected-sha256",
            &digest,
            "--proof",
            "relative/proof.ndjson",
            "--proof-sha256",
            &digest,
            "--result-file",
            &dir.path().join("res.json").to_string_lossy(),
        ])
        .output()
        .expect("run worker");
    assert_eq!(out.status.code(), Some(WORKER_EXIT_USAGE));

    // Table-driven CLI negative cases: duplicate flag, missing value, empty path,
    // invalid digest, --jobs 0, and stream cap exceeding 64 KiB.
    let res_str = dir.path().join("res.json").to_string_lossy().into_owned();
    let over_cap = (DEFAULT_STREAM_CAP_BYTES + 1).to_string();
    let upper_digest = "A".repeat(64);
    let bad_arg_cases: [(&str, &[&str]); 7] = [
        (
            "duplicate_flag",
            &["--checker", "con-ron", "--checker", "con-ron"],
        ),
        ("missing_value", &["--checker"]),
        (
            "empty_proof_path",
            &[
                "--checker",
                "con-ron",
                "--staged-binary",
                "/bin/true",
                "--expected-sha256",
                &digest,
                "--proof",
                "",
                "--proof-sha256",
                &digest,
                "--result-file",
                &res_str,
            ],
        ),
        (
            "uppercase_digest",
            &[
                "--checker",
                "con-ron",
                "--staged-binary",
                "/bin/true",
                "--expected-sha256",
                &upper_digest,
                "--proof",
                "/abs/proof.ndjson",
                "--proof-sha256",
                &digest,
                "--result-file",
                &res_str,
            ],
        ),
        (
            "jobs_zero",
            &[
                "--checker",
                "con-ron",
                "--staged-binary",
                "/bin/true",
                "--expected-sha256",
                &digest,
                "--proof",
                "/abs/proof.ndjson",
                "--proof-sha256",
                &digest,
                "--result-file",
                &res_str,
                "--jobs",
                "0",
            ],
        ),
        (
            "stdout_cap_too_large",
            &[
                "--checker",
                "con-ron",
                "--staged-binary",
                "/bin/true",
                "--expected-sha256",
                &digest,
                "--proof",
                "/abs/proof.ndjson",
                "--proof-sha256",
                &digest,
                "--result-file",
                &res_str,
                "--stdout-cap",
                &over_cap,
            ],
        ),
        (
            "stderr_cap_too_large",
            &[
                "--checker",
                "con-ron",
                "--staged-binary",
                "/bin/true",
                "--expected-sha256",
                &digest,
                "--proof",
                "/abs/proof.ndjson",
                "--proof-sha256",
                &digest,
                "--result-file",
                &res_str,
                "--stderr-cap",
                &over_cap,
            ],
        ),
    ];
    for (label, cli) in bad_arg_cases {
        let out = Command::new(worker).args(cli).output().expect("run worker");
        assert_eq!(
            out.status.code(),
            Some(WORKER_EXIT_USAGE),
            "{label} must exit with WORKER_EXIT_USAGE"
        );
    }

    dir.cleanup().expect("cleanup");
}

#[cfg(unix)]
#[test]
fn worker_pre_exec_digest_mismatch_aborts_with_zero_launches() {
    let _guard = lock_subprocess_tests();
    let worker = env!("CARGO_BIN_EXE_krino-check-worker");
    let mut dir = test_handoff_dir("worker-pre-exec");
    let marker = dir.path().join("launched.marker");
    let fake_bin = dir.path().join("fake-con-ron");
    let _actual = write_executable_script(
        &fake_bin,
        &format!(
            "#!/bin/sh\necho launched > '{}'\nexit 0\n",
            marker.display()
        ),
    );
    let wrong_digest = sample_digest(0xaa);
    let proof_digest = sample_digest(0xbb);
    let proof_path = dir.path().join("proof.ndjson");
    fs::write(&proof_path, b"dummy\n").expect("write proof");
    let result_path = dir.path().join("result.json");
    let report_path = dir.path().join("report.txt");

    let out = Command::new(worker)
        .args([
            "--checker",
            "con-ron",
            "--staged-binary",
            &fake_bin.to_string_lossy(),
            "--expected-sha256",
            &wrong_digest.to_string(),
            "--proof",
            &proof_path.to_string_lossy(),
            "--proof-sha256",
            &proof_digest.to_string(),
            "--result-file",
            &result_path.to_string_lossy(),
        ])
        .env(REPORT_FILE_ENV, &report_path)
        .output()
        .expect("run worker");

    assert_eq!(out.status.code(), Some(WORKER_EXIT_NON_ACCEPTED));
    assert!(!marker.exists(), "swapped binary must never be launched");
    let report_text = fs::read_to_string(report_path).expect("read report");
    assert_eq!(
        report_text,
        format!("final check_rejected digest={proof_digest}\n")
    );
    let rf = read_and_validate_worker_result(&result_path, CheckerKind::ConRon, proof_digest)
        .expect("read result");
    assert!(rf.pre_exec_error.is_some());
    assert_eq!(rf.exit_code, None);
    assert_eq!(rf.signal, None);

    dir.cleanup().expect("cleanup");
}

#[cfg(unix)]
#[test]
fn worker_enforces_zero_decl_paranoid_exit1_overflow_drain_and_clean_env() {
    let _guard = lock_subprocess_tests();
    let worker = env!("CARGO_BIN_EXE_krino-check-worker");
    let mut dir = test_handoff_dir("worker-behavior");
    let proof_digest = sample_digest(0xcc);
    let proof_path = dir.path().join("proof.ndjson");
    fs::write(&proof_path, b"dummy\n").expect("write proof");

    // 1. con-ron exit 0 with zero declarations -> worker emits check_rejected & exit 1.
    let zero_bin = dir.path().join("zero-con-ron");
    let zero_digest = write_executable_script(
        &zero_bin,
        "#!/bin/sh\necho 'con-ron: accepted 0 declarations in 0.1ms'\nexit 0\n",
    );
    let res1 = dir.path().join("res1.json");
    let rep1 = dir.path().join("rep1.txt");
    let out1 = Command::new(worker)
        .args([
            "--checker",
            "con-ron",
            "--staged-binary",
            &zero_bin.to_string_lossy(),
            "--expected-sha256",
            &zero_digest.to_string(),
            "--proof",
            &proof_path.to_string_lossy(),
            "--proof-sha256",
            &proof_digest.to_string(),
            "--result-file",
            &res1.to_string_lossy(),
        ])
        .env(REPORT_FILE_ENV, &rep1)
        .output()
        .expect("run worker 1");
    assert_eq!(out1.status.code(), Some(WORKER_EXIT_NON_ACCEPTED));
    assert_eq!(
        fs::read_to_string(rep1).expect("rep1"),
        format!("final check_rejected digest={proof_digest}\n")
    );
    let rf1 =
        read_and_validate_worker_result(&res1, CheckerKind::ConRon, proof_digest).expect("rf1");
    assert_eq!(rf1.exit_code, Some(0));
    let recl1 = reclassify_con_ron_outcome(
        TerminalState::Completed(CompletedOutcome::SemanticError(
            SemanticError::CheckerRejected,
        )),
        Some(&sideband(FinalReportKind::CheckRejected, proof_digest)),
        proof_digest,
        &[
            "--verified".to_owned(),
            "--jobs=1".to_owned(),
            "--".to_owned(),
            proof_path.to_string_lossy().into_owned(),
        ],
        Ok(&rf1),
    );
    assert_eq!(recl1.outcome, ConRonOutcome::Error);
    assert!(recl1.zero_declarations);

    // 2. leanchecker-paranoid exit 1 with misleading "accepts" stdout -> check_rejected & NotAccepted.
    let par_bin = dir.path().join("fake-paranoid");
    let par_digest = write_executable_script(
        &par_bin,
        "#!/bin/sh\necho 'Lean default kernel accepts the solution'\necho 'Quotient post-check rejects' >&2\nexit 1\n",
    );
    let res2 = dir.path().join("res2.json");
    let rep2 = dir.path().join("rep2.txt");
    let out2 = Command::new(worker)
        .args([
            "--checker",
            "leanchecker-paranoid",
            "--staged-binary",
            &par_bin.to_string_lossy(),
            "--expected-sha256",
            &par_digest.to_string(),
            "--proof",
            &proof_path.to_string_lossy(),
            "--proof-sha256",
            &proof_digest.to_string(),
            "--result-file",
            &res2.to_string_lossy(),
        ])
        .env(REPORT_FILE_ENV, rep2)
        .output()
        .expect("run worker 2");
    assert_eq!(out2.status.code(), Some(WORKER_EXIT_NON_ACCEPTED));
    let rf2 =
        read_and_validate_worker_result(&res2, CheckerKind::LeanCheckerParanoid, proof_digest)
            .expect("rf2");
    let recl2 = reclassify_paranoid_outcome(
        TerminalState::Completed(CompletedOutcome::SemanticError(
            SemanticError::CheckerRejected,
        )),
        Some(&sideband(FinalReportKind::CheckRejected, proof_digest)),
        proof_digest,
        &[
            "--from-export".to_owned(),
            proof_path.to_string_lossy().into_owned(),
        ],
        Ok(&rf2),
    );
    assert_eq!(recl2.outcome, ParanoidOutcome::NotAccepted);

    // 3. Oversized (> 64 KiB) stdout + stderr flood drains to EOF without deadlock,
    //    and clean env clears KRINO_HOST_MARKER + sets LEAN_NUM_THREADS=1 only for paranoid.
    let flood_bin = dir.path().join("flood-paranoid");
    let env_dump = dir.path().join("env.dump");
    let flood_script = format!(
        "#!/bin/sh\n/usr/bin/env > '{}'\n\
         line='0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcde'\n\
         i=0\nwhile [ \"$i\" -lt 1200 ]; do\n\
           printf '%s\\n' \"$line\"\n\
           printf '%s\\n' \"$line\" >&2\n\
           i=$((i + 1))\n\
         done\nexit 0\n",
        env_dump.display()
    );
    let flood_digest = write_executable_script(&flood_bin, &flood_script);
    let res3 = dir.path().join("res3.json");
    let rep3 = dir.path().join("rep3.txt");
    let custom_tmpdir = dir.path().join("custom-tmp");
    fs::create_dir_all(&custom_tmpdir).expect("create custom tmpdir");
    let out3 = Command::new(worker)
        .args([
            "--checker",
            "leanchecker-paranoid",
            "--staged-binary",
            &flood_bin.to_string_lossy(),
            "--expected-sha256",
            &flood_digest.to_string(),
            "--proof",
            &proof_path.to_string_lossy(),
            "--proof-sha256",
            &proof_digest.to_string(),
            "--result-file",
            &res3.to_string_lossy(),
        ])
        .env("KRINO_HOST_MARKER", "must-not-leak")
        .env("TMPDIR", &custom_tmpdir)
        .env(REPORT_FILE_ENV, &rep3)
        .output()
        .expect("run worker 3");
    assert!(out3.status.success());
    assert_eq!(
        fs::read_to_string(rep3).expect("rep3"),
        format!("final check_accepted digest={proof_digest}\n")
    );
    let rf3 =
        read_and_validate_worker_result(&res3, CheckerKind::LeanCheckerParanoid, proof_digest)
            .expect("rf3");
    assert!(rf3.stdout_truncated);
    assert!(rf3.stderr_truncated);
    assert_eq!(rf3.stdout.len(), DEFAULT_STREAM_CAP_BYTES);
    assert_eq!(rf3.stderr.len(), DEFAULT_STREAM_CAP_BYTES);

    let env_text = fs::read_to_string(env_dump).expect("read env dump");
    assert!(env_text.lines().any(|l| l == "LEAN_NUM_THREADS=1"));
    let expected_tmpdir = format!("TMPDIR={}", custom_tmpdir.display());
    assert!(
        env_text.lines().any(|l| l == expected_tmpdir),
        "TMPDIR must be forwarded to checker env, got: {env_text}"
    );
    assert!(!env_text.contains("KRINO_HOST_MARKER"));
    assert!(!env_text.contains(REPORT_FILE_ENV));

    // 4. Pre-existing .tmp file causes worker to fail closed without overwriting .tmp.
    let res4 = dir.path().join("res4.json");
    let tmp4 = temp_result_path(&res4);
    fs::write(&tmp4, b"keep-me").expect("write tmp4");
    let rep4 = dir.path().join("rep4.txt");
    let ok_bin = dir.path().join("ok-con-ron");
    let ok_digest = write_executable_script(&ok_bin, "#!/bin/sh\nexit 0\n");
    let out4 = Command::new(worker)
        .args([
            "--checker",
            "con-ron",
            "--staged-binary",
            &ok_bin.to_string_lossy(),
            "--expected-sha256",
            &ok_digest.to_string(),
            "--proof",
            &proof_path.to_string_lossy(),
            "--proof-sha256",
            &proof_digest.to_string(),
            "--result-file",
            &res4.to_string_lossy(),
        ])
        .env(REPORT_FILE_ENV, &rep4)
        .output()
        .expect("run worker 4");
    assert_eq!(out4.status.code(), Some(WORKER_EXIT_NON_ACCEPTED));
    assert_eq!(fs::read(tmp4).expect("tmp4"), b"keep-me");
    assert!(!res4.exists());
    assert_eq!(
        fs::read_to_string(rep4).expect("rep4"),
        format!("final check_rejected digest={proof_digest}\n")
    );

    dir.cleanup().expect("cleanup");
}

#[cfg(unix)]
#[test]
fn worker_con_ron_exit_zero_with_truncated_stdout_fails_closed() {
    let _guard = lock_subprocess_tests();
    let worker = env!("CARGO_BIN_EXE_krino-check-worker");
    let mut dir = test_handoff_dir("worker-con-ron-trunc");
    let proof_digest = sample_digest(0xdd);
    let proof_path = dir.path().join("proof.ndjson");
    fs::write(&proof_path, b"dummy\n").expect("write proof");

    let zero_bin = dir.path().join("zero-con-ron");
    let zero_digest = write_executable_script(
        &zero_bin,
        "#!/bin/sh\necho 'con-ron: accepted 0 declarations in 1ms'\nexit 0\n",
    );
    let exp_argv = [
        "--verified".to_owned(),
        "--jobs=1".to_owned(),
        "--".to_owned(),
        proof_path.to_string_lossy().into_owned(),
    ];

    for cap in ["0", "8"] {
        let res = dir.path().join(format!("res-{cap}.json"));
        let rep = dir.path().join(format!("rep-{cap}.txt"));
        let out = Command::new(worker)
            .args([
                "--checker",
                "con-ron",
                "--staged-binary",
                &zero_bin.to_string_lossy(),
                "--expected-sha256",
                &zero_digest.to_string(),
                "--proof",
                &proof_path.to_string_lossy(),
                "--proof-sha256",
                &proof_digest.to_string(),
                "--result-file",
                &res.to_string_lossy(),
                "--stdout-cap",
                cap,
                "--stderr-cap",
                "64",
            ])
            .env(REPORT_FILE_ENV, &rep)
            .output()
            .expect("run worker");

        assert_eq!(out.status.code(), Some(WORKER_EXIT_NON_ACCEPTED));
        assert_eq!(
            fs::read_to_string(rep).expect("read report"),
            format!("final check_rejected digest={proof_digest}\n")
        );
        let rf = read_and_validate_worker_result(&res, CheckerKind::ConRon, proof_digest)
            .expect("read result");
        assert_eq!(rf.exit_code, Some(0));
        assert!(rf.stdout_truncated);
        let recl = reclassify_con_ron_outcome(
            TerminalState::Completed(CompletedOutcome::SemanticError(
                SemanticError::CheckerRejected,
            )),
            Some(&sideband(FinalReportKind::CheckRejected, proof_digest)),
            proof_digest,
            &exp_argv,
            Ok(&rf),
        );
        assert_eq!(recl.outcome, ConRonOutcome::Error);
        assert!(
            recl.discrepancy
                .as_deref()
                .is_some_and(|d| d.contains("truncated"))
        );
    }

    dir.cleanup().expect("cleanup");
}

#[cfg(unix)]
#[test]
fn worker_records_signal_kill_and_spawn_failure_as_non_accepted_error() {
    let _guard = lock_subprocess_tests();
    let worker = env!("CARGO_BIN_EXE_krino-check-worker");
    let mut dir = test_handoff_dir("worker-sig-spawn");
    let proof_digest = sample_digest(0xee);
    let proof_path = dir.path().join("proof.ndjson");
    fs::write(&proof_path, b"dummy\n").expect("write proof");
    let exp_argv = [
        "--verified".to_owned(),
        "--jobs=1".to_owned(),
        "--".to_owned(),
        proof_path.to_string_lossy().into_owned(),
    ];

    // 1. Checker killed by SIGKILL (signal 9).
    let sig_bin = dir.path().join("sigkill-checker");
    let sig_digest = write_executable_script(&sig_bin, "#!/bin/sh\nkill -9 $$\n");
    let sig_res = dir.path().join("sig.json");
    let sig_rep = dir.path().join("sig.rep");
    let sig_out = Command::new(worker)
        .args([
            "--checker",
            "con-ron",
            "--staged-binary",
            &sig_bin.to_string_lossy(),
            "--expected-sha256",
            &sig_digest.to_string(),
            "--proof",
            &proof_path.to_string_lossy(),
            "--proof-sha256",
            &proof_digest.to_string(),
            "--result-file",
            &sig_res.to_string_lossy(),
        ])
        .env(REPORT_FILE_ENV, &sig_rep)
        .output()
        .expect("run worker sigkill");
    assert_eq!(sig_out.status.code(), Some(WORKER_EXIT_NON_ACCEPTED));
    assert_eq!(
        fs::read_to_string(sig_rep).expect("sig rep"),
        format!("final check_rejected digest={proof_digest}\n")
    );
    let sig_rf = read_and_validate_worker_result(&sig_res, CheckerKind::ConRon, proof_digest)
        .expect("sig result");
    assert_eq!(sig_rf.exit_code, None);
    assert_eq!(sig_rf.signal, Some(9));
    let sig_recl = reclassify_con_ron_outcome(
        TerminalState::Completed(CompletedOutcome::SemanticError(
            SemanticError::CheckerRejected,
        )),
        Some(&sideband(FinalReportKind::CheckRejected, proof_digest)),
        proof_digest,
        &exp_argv,
        Ok(&sig_rf),
    );
    assert_eq!(sig_recl.outcome, ConRonOutcome::Error);

    // 2. Spawn failure via nonexistent interpreter in shebang.
    let bad_bin = dir.path().join("bad-shebang-checker");
    let bad_digest = write_executable_script(&bad_bin, "#!/nonexistent/krino-interp\n");
    let bad_res = dir.path().join("bad.json");
    let bad_rep = dir.path().join("bad.rep");
    let bad_out = Command::new(worker)
        .args([
            "--checker",
            "con-ron",
            "--staged-binary",
            &bad_bin.to_string_lossy(),
            "--expected-sha256",
            &bad_digest.to_string(),
            "--proof",
            &proof_path.to_string_lossy(),
            "--proof-sha256",
            &proof_digest.to_string(),
            "--result-file",
            &bad_res.to_string_lossy(),
        ])
        .env(REPORT_FILE_ENV, &bad_rep)
        .output()
        .expect("run worker spawn fail");
    assert_eq!(bad_out.status.code(), Some(WORKER_EXIT_NON_ACCEPTED));
    assert_eq!(
        fs::read_to_string(bad_rep).expect("bad rep"),
        format!("final check_rejected digest={proof_digest}\n")
    );
    let bad_rf = read_and_validate_worker_result(&bad_res, CheckerKind::ConRon, proof_digest)
        .expect("bad result");
    assert!(bad_rf.spawn_error.is_some());
    assert_eq!(bad_rf.exit_code, None);
    assert_eq!(bad_rf.signal, None);
    let bad_recl = reclassify_con_ron_outcome(
        TerminalState::Completed(CompletedOutcome::SemanticError(
            SemanticError::CheckerRejected,
        )),
        Some(&sideband(FinalReportKind::CheckRejected, proof_digest)),
        proof_digest,
        &exp_argv,
        Ok(&bad_rf),
    );
    assert_eq!(bad_recl.outcome, ConRonOutcome::Error);

    dir.cleanup().expect("cleanup");
}

#[test]
fn launch_marker_create_new_and_strict_read() {
    let mut dir = test_handoff_dir("launch-marker");
    let result_file = dir.path().join("result.json");
    let marker_path = launch_marker_path(&result_file);
    assert_eq!(
        marker_path.file_name().and_then(|n| n.to_str()),
        Some(LAUNCH_MARKER_FILENAME)
    );

    // Absent marker reads false.
    assert!(!read_launch_marker(&result_file));

    // Clean write creates a regular file and reads true; a second write fails AlreadyExists.
    write_launch_marker(&result_file).expect("write launch marker");
    assert!(read_launch_marker(&result_file));
    let err = write_launch_marker(&result_file).expect_err("must reject existing marker");
    assert_eq!(err.kind(), io::ErrorKind::AlreadyExists);
    fs::remove_file(&marker_path).expect("remove marker");

    // Pre-existing directory at marker path reads false and rejects write.
    fs::create_dir(&marker_path).expect("create dir at marker");
    assert!(!read_launch_marker(&result_file));
    assert!(write_launch_marker(&result_file).is_err());
    fs::remove_dir(&marker_path).expect("remove marker dir");

    // Pre-existing symlink at marker path reads false and rejects write without following target.
    #[cfg(unix)]
    {
        let victim = dir.path().join("victim");
        fs::write(&victim, b"untouched").expect("write victim");
        std::os::unix::fs::symlink(&victim, &marker_path).expect("create symlink");
        assert!(!read_launch_marker(&result_file));
        let err = write_launch_marker(&result_file).expect_err("must reject symlink marker");
        assert_eq!(err.kind(), io::ErrorKind::AlreadyExists);
        assert_eq!(fs::read(&victim).expect("read victim"), b"untouched");
        fs::remove_file(&marker_path).expect("remove symlink");
    }

    dir.cleanup().expect("cleanup");
}
