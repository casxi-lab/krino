//! Portable unit and integration tests for host budget derivation,
//! memory-enforcement display, stop-timeline monotonicity, and host records.

#![forbid(unsafe_code)]

use std::fs;

use krino_job::host::report::{ProcessExitStatus, poll_stage_reports, resolve_final_report};
use krino_job::host::scratch::{cleanup_job_scratch, create_private_job_scratch};
use krino_job::{
    BoundedReadError, BudgetError, CompletedOutcome, CompletionKind, DEFAULT_MAX_EXPORT_BYTES,
    ExecutionMode, FailureReason, FinalReportKind, FinishReport, HandoffDir, HostJobRecord,
    JobBudget, JobId, MemoryEnforcement, ScratchCleanup, SemanticError, SnapshotDigest,
    StopTimeline, TeardownScope, WorkerBudgetEnv, WorkerRole, format_digest_hex,
    read_regular_file_bounded,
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
        assert_eq!(env.cli_args(), vec!["--memory", "64"]);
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
        vec!["--memory", "1", "-DmaxHeartbeats=250000"]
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
    assert!(record.stop_timeline.is_monotonic());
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
        0,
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
    let polled = poll_stage_reports(&report_path, 0).expect("poll");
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
        1,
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
        0,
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
        0,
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
        0,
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
        0,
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
        0,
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
        0,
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
        0,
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
