//! Portable unit and integration tests for host budget derivation,
//! memory-enforcement display, stop-timeline monotonicity, and host records.

#![forbid(unsafe_code)]

use std::fs;

use krino_job::host::report::{
    ProcessExitStatus, poll_stage_reports, resolve_final_report, validate_export_artifact,
};
use krino_job::host::scratch::{cleanup_job_scratch, create_private_job_scratch};
use krino_job::{
    BoundedReadError, BudgetError, CompletedOutcome, CompletionKind, DEFAULT_MAX_EXPORT_BYTES,
    ExecutionMode, FailureReason, FinalReportKind, FinishReport, HandoffDir, HostJobRecord,
    HostMonotonicClock, JobBudget, JobClock, JobId, MAX_INITIAL_STDIN_BYTES, MemoryEnforcement,
    ScratchCleanup, SemanticError, SnapshotDigest, StopTimeline, TeardownScope, WorkerBudgetEnv,
    WorkerRole, format_digest_hex, read_regular_file_bounded,
};

#[test]
fn worker_budget_env_derives_strictly_from_budget() {
    assert_eq!(
        WorkerBudgetEnv::from_budget(&JobBudget::new(0, 100)),
        Err(BudgetError::ZeroParallelism)
    );
    let inverted = JobBudget::new(2, 100).with_memory_limits(Some(8192), Some(4096));
    assert_eq!(
        WorkerBudgetEnv::from_budget(&inverted),
        Err(BudgetError::SoftExceedsHardMemory {
            soft: 8192,
            hard: 4096,
        })
    );

    // Parallelism is copied verbatim without reading host hardware concurrency.
    for parallelism in [1u32, 3, 7] {
        let budget = JobBudget::new(parallelism, 500)
            .with_time_limit_ns(Some(10_000_000))
            .with_memory_limits(Some(16 * 1024 * 1024), Some(64 * 1024 * 1024));
        let env = WorkerBudgetEnv::from_budget(&budget).expect("valid budget");
        assert!(env.assert_env_ready().is_ok());
        assert_eq!(env.lean_num_threads, parallelism);
        assert_eq!(env.memory_mib, Some(64));
        assert_eq!(env.max_heartbeats, None);
        assert_eq!(
            env.env_pairs(),
            vec![("LEAN_NUM_THREADS", parallelism.to_string())]
        );
        assert_eq!(
            env.cli_args(),
            vec![
                "-j".to_owned(),
                parallelism.to_string(),
                "--memory".to_owned(),
                "64".to_owned(),
            ]
        );
    }

    // Soft-only sub-MiB limit rounds up to 1 MiB; max_heartbeats passes through unchanged.
    let small_soft = JobBudget::new(2, 250)
        .with_memory_limits(Some(512 * 1024), None)
        .with_max_heartbeats(Some(250_000));
    let env_small = WorkerBudgetEnv::from_budget(&small_soft).expect("small soft");
    assert_eq!(env_small.memory_mib, Some(1));
    assert_eq!(env_small.max_heartbeats, Some(250_000));
    assert_eq!(
        env_small.cli_args(),
        vec!["-j", "2", "--memory", "1", "-DmaxHeartbeats=250000"]
    );

    // Direct zero-thread struct fails pre-spawn check.
    let bad = WorkerBudgetEnv {
        lean_num_threads: 0,
        memory_mib: None,
        max_heartbeats: None,
    };
    assert_eq!(bad.assert_env_ready(), Err(BudgetError::ZeroParallelism));
}

#[test]
fn stop_timeline_enforces_monotonicity_and_no_reuse_after_kill() {
    let mut timeline = StopTimeline::new();
    assert!(timeline.is_monotonic());
    assert!(!timeline.is_complete());

    timeline.record_acked(100);
    timeline.record_publishing_stopped(90); // clamped to >= acked
    timeline.record_last_worker_stopped(120);
    timeline.record_reusable(150);
    assert!(timeline.is_complete());
    assert!(timeline.is_monotonic());
    assert_eq!(timeline.acked_ns, Some(100));
    assert_eq!(timeline.publishing_stopped_ns, Some(100));
    assert_eq!(timeline.last_worker_stopped_ns, Some(120));
    assert_eq!(timeline.reusable_ns, Some(150));

    // Manual regression fails monotonicity.
    let regressed = StopTimeline {
        acked_ns: Some(200),
        publishing_stopped_ns: Some(150),
        last_worker_stopped_ns: Some(250),
        reusable_ns: Some(300),
        killed: false,
        worker_reused: false,
    };
    assert!(!regressed.is_monotonic());

    // Killed worker with worker_reused=true violates invariant; mark_killed clears reuse.
    let mut killed_reused = StopTimeline {
        acked_ns: Some(10),
        publishing_stopped_ns: Some(20),
        last_worker_stopped_ns: Some(30),
        reusable_ns: Some(40),
        killed: true,
        worker_reused: true,
    };
    assert!(!killed_reused.is_monotonic());
    killed_reused.mark_killed();
    assert!(killed_reused.killed);
    assert!(!killed_reused.worker_reused);
    assert!(killed_reused.is_monotonic());
}

#[test]
fn memory_enforcement_display_and_host_job_record_are_honest() {
    let cgroup = MemoryEnforcement::CgroupV2 {
        soft_bytes: Some(16 * 1024 * 1024),
        hard_bytes: 64 * 1024 * 1024,
    };
    assert!(cgroup.is_enforced());
    let cgroup_text = cgroup.to_string();
    assert!(cgroup_text.contains("cgroup v2"));
    assert!(cgroup_text.contains("67108864"));

    for reason in [
        "",
        "fallback mode forced",
        "host has no enforced memory budget: delegated memory missing",
    ] {
        let unenforced = MemoryEnforcement::UnenforcedNoCgroup {
            reason: reason.to_owned(),
        };
        assert!(!unenforced.is_enforced());
        let rendered = unenforced.to_string();
        assert!(
            rendered.contains("host has no enforced memory budget"),
            "missing required phrase in '{rendered}'"
        );
        assert_eq!(
            rendered
                .matches("host has no enforced memory budget")
                .count(),
            1,
            "phrase must not be duplicated in '{rendered}'"
        );
    }

    let env = WorkerBudgetEnv::from_budget(&JobBudget::new(2, 500)).expect("budget");
    let record = HostJobRecord::new(
        JobId::new(7).expect("job id"),
        MemoryEnforcement::UnenforcedNoCgroup {
            reason: "fallback".to_owned(),
        },
        env,
    );
    assert_eq!(record.execution_mode, ExecutionMode::HostSimulated);
    assert_eq!(record.derived_env, env);
    assert_eq!(record.output_summary, None);
    assert_eq!(record.stdout_snapshot, None);
    assert_eq!(record.stderr_snapshot, None);
    assert_eq!(record.teardown_scope, TeardownScope::Unconfirmed);
    assert_eq!(TeardownScope::default(), TeardownScope::Unconfirmed);
    assert_eq!(record.scratch_path, None);
    assert_eq!(record.scratch_cleanup, ScratchCleanup::Pending);
    assert_eq!(ScratchCleanup::default(), ScratchCleanup::Pending);
    assert_eq!(record.handoff_report, None);
    assert_eq!(record.termination_signal, None);
    assert_eq!(record.core_dumped, None);
    assert_eq!(record.core_dump_caveat, None);
    assert_eq!(MAX_INITIAL_STDIN_BYTES, 1_048_576);
    assert!(record.stop_timeline.is_monotonic());
}

#[test]
fn host_monotonic_clock_is_monotonic_and_fork_shares_origin() {
    let mut clock = HostMonotonicClock::new();
    let mut forked = clock.fork();
    let t0 = clock.now_ns();
    let f0 = forked.now_ns();
    let t1 = clock.now_ns();
    let f1 = forked.now_ns();
    assert!(t0 <= f0);
    assert!(f0 <= t1);
    assert!(t1 <= f1);
    assert!(clock.elapsed_ns() >= f1);
}

#[test]
fn bounded_read_handles_missing_regular_oversized_dir_and_symlink() {
    let mut dir = HandoffDir::new("scratch-portable").expect("handoff dir");
    let missing = dir.path().join("absent.txt");
    assert_eq!(
        read_regular_file_bounded(&missing, 64).expect("missing"),
        None
    );

    let regular = dir.path().join("regular.txt");
    fs::write(&regular, b"hello").expect("write");
    assert_eq!(
        read_regular_file_bounded(&regular, 5).expect("exact"),
        Some(b"hello".to_vec())
    );
    assert!(matches!(
        read_regular_file_bounded(&regular, 4),
        Err(BoundedReadError::TooLarge { max_bytes: 4 })
    ));
    assert!(matches!(
        read_regular_file_bounded(dir.path(), 64),
        Err(BoundedReadError::NotRegularFile)
    ));

    #[cfg(unix)]
    {
        let link = dir.path().join("sym.txt");
        std::os::unix::fs::symlink(&regular, &link).expect("symlink");
        assert!(matches!(
            read_regular_file_bounded(&link, 64),
            Err(BoundedReadError::NotRegularFile)
        ));
    }

    let scratch =
        create_private_job_scratch(dir.path(), JobId::new(1).expect("id"), 1).expect("mk");
    assert!(scratch.exists());
    assert!(matches!(
        cleanup_job_scratch(&scratch, false),
        ScratchCleanup::RetainedUnconfirmedTeardown { .. }
    ));
    assert!(scratch.exists());
    assert_eq!(cleanup_job_scratch(&scratch, true), ScratchCleanup::Cleaned);
    assert!(!scratch.exists());

    dir.cleanup().expect("cleanup");
    assert!(!dir.path().exists());
}

#[test]
fn sideband_report_parser_maps_exit0_reject_and_rejects_protocol_violations() {
    let mut dir = HandoffDir::new("report-portable").expect("dir");
    let report_path = dir.path().join("job.report");
    let digest = SnapshotDigest::new([0x3au8; 32]);
    let hex = format_digest_hex(digest);

    fs::write(&report_path, format!("final check_rejected digest={hex}\n")).expect("write");
    let (stages, report, handoff) = resolve_final_report(
        &report_path,
        WorkerRole::Check,
        true,
        true,
        ProcessExitStatus::Exited(0),
        digest,
        None,
        DEFAULT_MAX_EXPORT_BYTES,
        &[],
    );
    assert!(stages.is_empty());
    assert_eq!(
        report,
        FinishReport::SemanticError(SemanticError::CheckerRejected)
    );
    let hr = handoff.expect("handoff report");
    assert_eq!(hr.final_kind, Some(FinalReportKind::CheckRejected));
    assert_eq!(hr.digest, Some(digest));
    assert_eq!(hr.protocol_error, None);

    fs::write(
        &report_path,
        format!("stage 1 ok\nfinal check_accepted digest={hex}"),
    )
    .expect("write");
    let polled = poll_stage_reports(&report_path, WorkerRole::Check, &[]).expect("poll");
    assert_eq!(
        polled,
        vec![(1, CompletedOutcome::Succeeded(CompletionKind::Standard))]
    );
    let (_, rep, hr2) = resolve_final_report(
        &report_path,
        WorkerRole::Check,
        true,
        true,
        ProcessExitStatus::Exited(0),
        digest,
        None,
        DEFAULT_MAX_EXPORT_BYTES,
        &polled,
    );
    assert_eq!(rep, FinishReport::Failed(FailureReason::ProtocolError));
    assert!(hr2.and_then(|h| h.protocol_error).is_some());

    fs::write(&report_path, "final ok export=../escape.bin size=4\n").expect("write");
    let (_, rep2, _) = resolve_final_report(
        &report_path,
        WorkerRole::Compile,
        true,
        true,
        ProcessExitStatus::Exited(0),
        digest,
        Some(dir.path()),
        DEFAULT_MAX_EXPORT_BYTES,
        &[],
    );
    assert_eq!(rep2, FinishReport::Failed(FailureReason::ProtocolError));

    // Role whitelists and unconditional structured report requirement for Check.
    let missing_report = dir.path().join("absent.report");
    let (_, rep_missing_check, _) = resolve_final_report(
        &missing_report,
        WorkerRole::Check,
        false,
        true,
        ProcessExitStatus::Exited(0),
        digest,
        None,
        DEFAULT_MAX_EXPORT_BYTES,
        &[],
    );
    assert_eq!(
        rep_missing_check,
        FinishReport::Failed(FailureReason::ProtocolError)
    );

    fs::write(&report_path, "final ok\n").expect("write");
    let (_, rep_check_ok, _) = resolve_final_report(
        &report_path,
        WorkerRole::Check,
        true,
        true,
        ProcessExitStatus::Exited(0),
        digest,
        None,
        DEFAULT_MAX_EXPORT_BYTES,
        &[],
    );
    assert_eq!(
        rep_check_ok,
        FinishReport::Failed(FailureReason::ProtocolError)
    );

    fs::write(&report_path, format!("final check_accepted digest={hex}\n")).expect("write");
    let (_, rep_compile_chk, _) = resolve_final_report(
        &report_path,
        WorkerRole::Compile,
        true,
        true,
        ProcessExitStatus::Exited(0),
        digest,
        None,
        DEFAULT_MAX_EXPORT_BYTES,
        &[],
    );
    assert_eq!(
        rep_compile_chk,
        FinishReport::Failed(FailureReason::ProtocolError)
    );

    fs::write(&report_path, "final elaboration_error\n").expect("write");
    let (_, rep_run_elab, _) = resolve_final_report(
        &report_path,
        WorkerRole::Run,
        true,
        true,
        ProcessExitStatus::Exited(1),
        digest,
        None,
        DEFAULT_MAX_EXPORT_BYTES,
        &[],
    );
    assert_eq!(
        rep_run_elab,
        FinishReport::Failed(FailureReason::ProtocolError)
    );

    // Unconfirmed teardown rejects check_accepted and exported artifacts.
    fs::write(&report_path, format!("final check_accepted digest={hex}\n")).expect("write");
    let (_, rep_unconf_chk, hr_unconf_chk) = resolve_final_report(
        &report_path,
        WorkerRole::Check,
        true,
        false,
        ProcessExitStatus::Exited(0),
        digest,
        None,
        DEFAULT_MAX_EXPORT_BYTES,
        &[],
    );
    assert_eq!(
        rep_unconf_chk,
        FinishReport::Failed(FailureReason::ProtocolError)
    );
    assert!(
        hr_unconf_chk
            .and_then(|h| h.protocol_error)
            .is_some_and(|m| m.contains("unconfirmed teardown"))
    );

    let export_file = dir.path().join("ok.export");
    fs::write(&export_file, b"payload").expect("write export");
    fs::write(
        &report_path,
        format!("final ok digest={hex} export=ok.export size=7\n"),
    )
    .expect("write");
    let (_, rep_unconf_exp, hr_unconf_exp) = resolve_final_report(
        &report_path,
        WorkerRole::Compile,
        true,
        false,
        ProcessExitStatus::Exited(0),
        digest,
        Some(dir.path()),
        DEFAULT_MAX_EXPORT_BYTES,
        &[],
    );
    assert_eq!(
        rep_unconf_exp,
        FinishReport::Failed(FailureReason::ProtocolError)
    );
    assert!(
        hr_unconf_exp
            .and_then(|h| h.protocol_error)
            .is_some_and(|m| m.contains("unconfirmed teardown"))
    );

    dir.cleanup().expect("cleanup");
}

#[test]
fn validate_export_artifact_rejects_symlinks_and_size_mismatch() {
    let mut handoff = HandoffDir::new("val-export").expect("handoff");
    let mut outside = HandoffDir::new("val-outside").expect("outside");

    let real_file = handoff.path().join("real.export");
    fs::write(&real_file, b"12345").expect("write real");
    assert_eq!(
        validate_export_artifact(Some(handoff.path()), "real.export", Some(5), 64),
        Ok(5)
    );

    // Declared size mismatch rejected.
    let mismatch = validate_export_artifact(Some(handoff.path()), "real.export", Some(6), 64)
        .expect_err("size mismatch must fail");
    assert!(mismatch.contains("!= declared 6"), "got '{mismatch}'");

    #[cfg(unix)]
    {
        // Leaf symlink pointing to existing regular file with matching size.
        let leaf_link = handoff.path().join("leaf.export");
        std::os::unix::fs::symlink(&real_file, &leaf_link).expect("leaf symlink");
        let leaf_err = validate_export_artifact(Some(handoff.path()), "leaf.export", Some(5), 64)
            .expect_err("leaf symlink must fail");
        assert!(leaf_err.contains("symlink"), "got '{leaf_err}'");

        // Intermediate-directory symlink pointing outside handoff_root with matching size.
        let outside_proof = outside.path().join("proof.export");
        fs::write(&outside_proof, b"12345").expect("write outside");
        let dir_link = handoff.path().join("dirlink");
        std::os::unix::fs::symlink(outside.path(), &dir_link).expect("dir symlink");
        let dir_err =
            validate_export_artifact(Some(handoff.path()), "dirlink/proof.export", Some(5), 64)
                .expect_err("intermediate dir symlink must fail");
        assert!(dir_err.contains("symlink"), "got '{dir_err}'");

        // Real parent traversal (`../<outside_name>/proof.export`) to an existing file with matching size.
        let outside_name = outside
            .path()
            .file_name()
            .expect("outside dir basename")
            .to_string_lossy();
        let traversal_rel = format!("../{outside_name}/proof.export");
        let trav_err = validate_export_artifact(Some(handoff.path()), &traversal_rel, Some(5), 64)
            .expect_err("parent traversal must fail");
        assert!(
            trav_err.contains("unsafe export path component"),
            "got '{trav_err}'"
        );
    }

    handoff.cleanup().expect("cleanup handoff");
    outside.cleanup().expect("cleanup outside");
}

#[test]
fn resolve_final_report_table_covers_protocol_signaled_strict_digits_and_role_stages() {
    let mut dir = HandoffDir::new("report-table").expect("dir");
    let report_path = dir.path().join("table.report");
    let export_file = dir.path().join("ok.export");
    fs::write(&export_file, b"12345").expect("write export");
    let digest = SnapshotDigest::new([0x22u8; 32]);
    let hex = format_digest_hex(digest);
    let wrong_hex = format_digest_hex(SnapshotDigest::new([0x99u8; 32]));
    let ok_stage = CompletedOutcome::Succeeded(CompletionKind::Standard);
    let elab_stage = CompletedOutcome::SemanticError(SemanticError::ElaborationError);

    let proto = FinishReport::Failed(FailureReason::ProtocolError);
    let crash = FinishReport::Failed(FailureReason::WorkerCrash);

    type ReportCase = (
        &'static str,
        WorkerRole,
        ProcessExitStatus,
        Vec<u8>,
        Vec<(u32, CompletedOutcome)>,
        FinishReport,
        &'static str,
    );

    let cases: Vec<ReportCase> = vec![
        (
            "duplicate final",
            WorkerRole::Compile,
            ProcessExitStatus::Exited(0),
            b"final ok\nfinal ok\n".to_vec(),
            vec![],
            proto,
            "duplicate final line in report",
        ),
        (
            "stage after final",
            WorkerRole::Compile,
            ProcessExitStatus::Exited(0),
            b"final ok\nstage 1 ok\n".to_vec(),
            vec![],
            proto,
            "stage line appeared after final line",
        ),
        (
            "NUL byte",
            WorkerRole::Compile,
            ProcessExitStatus::Exited(0),
            b"final ok\0\n".to_vec(),
            vec![],
            proto,
            "non-printable",
        ),
        (
            "non-ASCII byte",
            WorkerRole::Compile,
            ProcessExitStatus::Exited(0),
            vec![b'f', b'i', b'n', b'a', b'l', b' ', 0x80, b'\n'],
            vec![],
            proto,
            "non-printable",
        ),
        (
            "ESC control byte",
            WorkerRole::Compile,
            ProcessExitStatus::Exited(0),
            b"final ok\x1b\n".to_vec(),
            vec![],
            proto,
            "non-printable",
        ),
        (
            "TAB control byte",
            WorkerRole::Compile,
            ProcessExitStatus::Exited(0),
            b"final\tok\n".to_vec(),
            vec![],
            proto,
            "non-printable",
        ),
        (
            "report shrank",
            WorkerRole::Compile,
            ProcessExitStatus::Exited(0),
            b"stage 1 ok\nfinal ok\n".to_vec(),
            vec![(1, ok_stage), (2, ok_stage)],
            proto,
            "shrank before finalization",
        ),
        (
            "emitted stage prefix rewritten",
            WorkerRole::Compile,
            ProcessExitStatus::Exited(0),
            b"stage 1 semantic_error elaboration\nfinal ok\n".to_vec(),
            vec![(1, ok_stage)],
            proto,
            "rewrote previously emitted stage lines",
        ),
        (
            "final ok with non-zero exit",
            WorkerRole::Compile,
            ProcessExitStatus::Exited(1),
            b"final ok\n".to_vec(),
            vec![],
            proto,
            "final ok contradicts",
        ),
        (
            "final check_accepted with non-zero exit",
            WorkerRole::Check,
            ProcessExitStatus::Exited(1),
            format!("final check_accepted digest={hex}\n").into_bytes(),
            vec![],
            proto,
            "final check_accepted requires exit 0",
        ),
        (
            "final ok with Signaled",
            WorkerRole::Compile,
            ProcessExitStatus::Signaled,
            b"final ok\n".to_vec(),
            vec![],
            proto,
            "final ok contradicts",
        ),
        (
            "final check_accepted with Signaled",
            WorkerRole::Check,
            ProcessExitStatus::Signaled,
            format!("final check_accepted digest={hex}\n").into_bytes(),
            vec![],
            proto,
            "final check_accepted requires exit 0",
        ),
        (
            "final check_rejected with Signaled",
            WorkerRole::Check,
            ProcessExitStatus::Signaled,
            format!("final check_rejected digest={hex}\n").into_bytes(),
            vec![],
            proto,
            "final check_rejected contradicted by signal exit",
        ),
        (
            "final elaboration_error with Signaled",
            WorkerRole::Compile,
            ProcessExitStatus::Signaled,
            b"final elaboration_error\n".to_vec(),
            vec![],
            proto,
            "final elaboration_error contradicted by signal exit",
        ),
        (
            "final needs_exec_right with Signaled",
            WorkerRole::Compile,
            ProcessExitStatus::Signaled,
            b"final needs_exec_right\n".to_vec(),
            vec![],
            proto,
            "final needs_exec_right contradicted by signal exit",
        ),
        (
            "stage only no final with Signaled -> WorkerCrash",
            WorkerRole::Compile,
            ProcessExitStatus::Signaled,
            b"stage 1 ok\n".to_vec(),
            vec![],
            crash,
            "worker signaled before writing final report line",
        ),
        (
            "partial unterminated line with Signaled -> WorkerCrash",
            WorkerRole::Compile,
            ProcessExitStatus::Signaled,
            b"stage 1 ok\nfinal o".to_vec(),
            vec![(1, ok_stage)],
            crash,
            "worker signaled with incomplete report: unterminated trailing report line",
        ),
        (
            "Check valid final check_accepted followed by trailing partial + Exited(0) -> ProtocolError",
            WorkerRole::Check,
            ProcessExitStatus::Exited(0),
            format!("final check_accepted digest={hex}\nx").into_bytes(),
            vec![],
            proto,
            "unterminated trailing",
        ),
        (
            "Compile valid final ok followed by trailing partial + Exited(0) -> ProtocolError",
            WorkerRole::Compile,
            ProcessExitStatus::Exited(0),
            b"final ok\nx".to_vec(),
            vec![],
            proto,
            "unterminated trailing",
        ),
        (
            "Compile final check_accepted followed by trailing partial + Signaled -> ProtocolError",
            WorkerRole::Compile,
            ProcessExitStatus::Signaled,
            format!("final check_accepted digest={hex}\nx").into_bytes(),
            vec![],
            proto,
            "unterminated trailing",
        ),
        (
            "Check final check_rejected wrong digest followed by trailing partial + Signaled -> ProtocolError",
            WorkerRole::Check,
            ProcessExitStatus::Signaled,
            format!("final check_rejected digest={wrong_hex}\nx").into_bytes(),
            vec![],
            proto,
            "unterminated trailing",
        ),
        (
            "Compile emitted stage rewritten followed by trailing partial + Signaled -> ProtocolError",
            WorkerRole::Compile,
            ProcessExitStatus::Signaled,
            b"stage 1 semantic_error elaboration\nx".to_vec(),
            vec![(1, ok_stage)],
            proto,
            "rewrote",
        ),
        (
            "Compile emitted stage shrunk to trailing partial + Signaled -> ProtocolError",
            WorkerRole::Compile,
            ProcessExitStatus::Signaled,
            b"x".to_vec(),
            vec![(1, ok_stage)],
            proto,
            "shrank",
        ),
        (
            "Check empty report + Exited(0) -> ProtocolError",
            WorkerRole::Check,
            ProcessExitStatus::Exited(0),
            b"".to_vec(),
            vec![],
            proto,
            "missing final line",
        ),
        (
            "Check stage-only no final + Exited(0) -> ProtocolError",
            WorkerRole::Check,
            ProcessExitStatus::Exited(0),
            b"stage 1 ok\n".to_vec(),
            vec![],
            proto,
            "missing final line",
        ),
        (
            "Check check_rejected digest mismatch + Exited(1) -> ProtocolError",
            WorkerRole::Check,
            ProcessExitStatus::Exited(1),
            format!("final check_rejected digest={wrong_hex}\n").into_bytes(),
            vec![],
            proto,
            "final check_rejected digest mismatch",
        ),
        (
            "Compile forbidden stage + Signaled -> ProtocolError",
            WorkerRole::Compile,
            ProcessExitStatus::Signaled,
            b"stage 1 semantic_error check_rejected\n".to_vec(),
            vec![],
            proto,
            "stage outcome is not permitted for ",
        ),
        (
            "Compile duplicate final + Signaled -> ProtocolError",
            WorkerRole::Compile,
            ProcessExitStatus::Signaled,
            b"final ok\nfinal ok\n".to_vec(),
            vec![],
            proto,
            "duplicate final line in report",
        ),
        (
            "Run stage non_zero_exit:0 rejected",
            WorkerRole::Run,
            ProcessExitStatus::Exited(0),
            b"stage 1 semantic_error non_zero_exit:0\nfinal ok\n".to_vec(),
            vec![],
            proto,
            "must be non-zero",
        ),
        (
            "Run stage non_zero_exit:+5 rejected",
            WorkerRole::Run,
            ProcessExitStatus::Exited(0),
            b"stage 1 semantic_error non_zero_exit:+5\nfinal ok\n".to_vec(),
            vec![],
            proto,
            "invalid non_zero_exit code",
        ),
        (
            "leading plus in stage index",
            WorkerRole::Compile,
            ProcessExitStatus::Exited(0),
            b"stage +1 ok\nfinal ok\n".to_vec(),
            vec![],
            proto,
            "invalid stage index '+1'",
        ),
        (
            "leading plus in export size",
            WorkerRole::Compile,
            ProcessExitStatus::Exited(0),
            b"final ok export=ok.export size=+5\n".to_vec(),
            vec![],
            proto,
            "invalid export size '+5'",
        ),
        (
            "Compile stage check_rejected forbidden",
            WorkerRole::Compile,
            ProcessExitStatus::Exited(0),
            b"stage 1 semantic_error check_rejected\nfinal ok\n".to_vec(),
            vec![],
            proto,
            "stage outcome is not permitted for ",
        ),
        (
            "Compile stage non_zero_exit forbidden",
            WorkerRole::Compile,
            ProcessExitStatus::Exited(0),
            b"stage 1 semantic_error non_zero_exit:1\nfinal ok\n".to_vec(),
            vec![],
            proto,
            "stage outcome is not permitted for ",
        ),
        (
            "Run stage elaboration forbidden",
            WorkerRole::Run,
            ProcessExitStatus::Exited(0),
            b"stage 1 semantic_error elaboration\nfinal ok\n".to_vec(),
            vec![],
            proto,
            "stage outcome is not permitted for ",
        ),
        (
            "Run stage check_rejected forbidden",
            WorkerRole::Run,
            ProcessExitStatus::Exited(0),
            b"stage 1 semantic_error check_rejected\nfinal ok\n".to_vec(),
            vec![],
            proto,
            "stage outcome is not permitted for ",
        ),
        (
            "Run stage needs_exec_right forbidden",
            WorkerRole::Run,
            ProcessExitStatus::Exited(0),
            b"stage 1 needs_exec_right\nfinal ok\n".to_vec(),
            vec![],
            proto,
            "stage outcome is not permitted for ",
        ),
        (
            "Check stage check_rejected forbidden",
            WorkerRole::Check,
            ProcessExitStatus::Exited(0),
            format!("stage 1 semantic_error check_rejected\nfinal check_accepted digest={hex}\n")
                .into_bytes(),
            vec![],
            proto,
            "stage outcome is not permitted for ",
        ),
        (
            "Check stage elaboration forbidden",
            WorkerRole::Check,
            ProcessExitStatus::Exited(0),
            format!("stage 1 semantic_error elaboration\nfinal check_accepted digest={hex}\n")
                .into_bytes(),
            vec![],
            proto,
            "stage outcome is not permitted for ",
        ),
        (
            "Check stage non_zero_exit forbidden",
            WorkerRole::Check,
            ProcessExitStatus::Exited(0),
            format!("stage 1 semantic_error non_zero_exit:1\nfinal check_accepted digest={hex}\n")
                .into_bytes(),
            vec![],
            proto,
            "stage outcome is not permitted for ",
        ),
        (
            "Check stage needs_exec_right forbidden",
            WorkerRole::Check,
            ProcessExitStatus::Exited(0),
            format!("stage 1 needs_exec_right\nfinal check_accepted digest={hex}\n").into_bytes(),
            vec![],
            proto,
            "stage outcome is not permitted for ",
        ),
    ];

    // Also verify poll_stage_reports catches prefix rewrite directly and accepts valid Run non_zero_exit stages.
    fs::write(&report_path, b"stage 1 semantic_error elaboration\n").expect("write");
    assert!(
        poll_stage_reports(&report_path, WorkerRole::Compile, &[(1, ok_stage)])
            .is_err_and(|e| e.contains("rewrote"))
    );
    assert!(poll_stage_reports(&report_path, WorkerRole::Compile, &[(1, elab_stage)]).is_ok());

    fs::write(
        &report_path,
        b"stage 1 semantic_error non_zero_exit:5\nstage 2 semantic_error non_zero_exit:-1\nfinal ok\n",
    )
    .expect("write run stages");
    let run_stages = poll_stage_reports(&report_path, WorkerRole::Run, &[]).expect("run poll");
    assert_eq!(
        run_stages,
        vec![
            (
                1,
                CompletedOutcome::SemanticError(SemanticError::NonZeroExit(5))
            ),
            (
                2,
                CompletedOutcome::SemanticError(SemanticError::NonZeroExit(-1))
            ),
        ]
    );
    let (rem_run, fin_run, hr_run) = resolve_final_report(
        &report_path,
        WorkerRole::Run,
        true,
        true,
        ProcessExitStatus::Exited(0),
        digest,
        Some(dir.path()),
        DEFAULT_MAX_EXPORT_BYTES,
        &[],
    );
    assert_eq!(rem_run, run_stages);
    assert_eq!(fin_run, FinishReport::CompletedOk);
    assert_eq!(hr_run.and_then(|h| h.protocol_error), None);

    for (label, role, exit_status, content, emitted, expected, expected_reason) in cases {
        fs::write(&report_path, &content).expect("write case");
        let (_, actual, handoff) = resolve_final_report(
            &report_path,
            role,
            true,
            true,
            exit_status,
            digest,
            Some(dir.path()),
            DEFAULT_MAX_EXPORT_BYTES,
            &emitted,
        );
        assert_eq!(actual, expected, "case '{label}' failed");
        let reason = handoff
            .as_ref()
            .and_then(|h| h.protocol_error.as_deref())
            .unwrap_or("");
        assert!(
            reason.contains(expected_reason),
            "case '{label}' expected protocol_error containing '{expected_reason}', got '{reason}'"
        );
    }

    dir.cleanup().expect("cleanup");
}

#[test]
fn report_file_disappeared_after_emitted_stages_is_protocol_error() {
    let mut dir = HandoffDir::new("report-disappeared").expect("dir");
    let missing_report = dir.path().join("vanished.report");
    let digest = SnapshotDigest::new([0x44u8; 32]);
    let emitted = vec![(1u32, CompletedOutcome::Succeeded(CompletionKind::Standard))];

    // Before any stage lines are emitted, a missing report file is benign during polling.
    assert_eq!(
        poll_stage_reports(&missing_report, WorkerRole::Compile, &[]).expect("empty poll"),
        Vec::new()
    );

    // Once stage lines were emitted, disappearance during polling is a protocol error.
    let poll_err = poll_stage_reports(&missing_report, WorkerRole::Compile, &emitted)
        .expect_err("missing report after emitted stages must fail");
    assert!(
        poll_err.contains("disappeared"),
        "expected 'disappeared' in poll error, got '{poll_err}'"
    );

    // Disappearance after emitted stages is always ProtocolError in resolve_final_report,
    // regardless of require_structured or ProcessExitStatus::Signaled.
    let final_cases = [
        ("exited0_unstructured", false, ProcessExitStatus::Exited(0)),
        ("exited0_structured", true, ProcessExitStatus::Exited(0)),
        ("signaled_unstructured", false, ProcessExitStatus::Signaled),
        ("signaled_structured", true, ProcessExitStatus::Signaled),
    ];
    for (label, require_structured, exit_status) in final_cases {
        let (remaining, finish, handoff) = resolve_final_report(
            &missing_report,
            WorkerRole::Compile,
            require_structured,
            true,
            exit_status,
            digest,
            None,
            DEFAULT_MAX_EXPORT_BYTES,
            &emitted,
        );
        assert!(
            remaining.is_empty(),
            "case '{label}' should emit no remaining stages"
        );
        assert_eq!(
            finish,
            FinishReport::Failed(FailureReason::ProtocolError),
            "case '{label}' must map to ProtocolError"
        );
        let hr = handoff.expect("case must produce HandoffReport");
        assert_eq!(hr.stages_reported, emitted.len());
        let err = hr.protocol_error.as_deref().unwrap_or("");
        assert!(
            err.contains("disappeared"),
            "case '{label}' expected 'disappeared' in protocol_error, got '{err}'"
        );
    }

    dir.cleanup().expect("cleanup");
}
