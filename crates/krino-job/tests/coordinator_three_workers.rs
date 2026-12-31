//! Integration tests for [`CheckingCoordinator`], the three isolated OS
//! worker binaries (`krino-worker-compile`, `krino-worker-run`,
//! `krino-worker-check`), sideband `KRINO_REPORT_FILE` handoff, strict clean
//! check environments, version/digest binding, and per-job `0o700` scratch
//! lifecycle across all four terminal states.

#![forbid(unsafe_code)]

use krino_job::{
    BackendEvent, CancelAck, CancelReason, CheckRoleConfig, CheckStage, CheckingCoordinator,
    CompileRoleConfig, CompletedOutcome, CompletionKind, ControllableBackend, CoordinatorError,
    ExecutionMode, FinishReport, JobBudget, ManualClock, PresentationKind, SemanticError,
    SnapshotDigest, TerminalState, Versions, WorkerRole, WorkerRoleConfig,
};

fn sample_digest(tag: u8) -> SnapshotDigest {
    SnapshotDigest::new([tag; 32])
}

fn assert_presentation_invariants() {
    let all = [
        PresentationKind::CompileCompleted,
        PresentationKind::RunCompleted,
        PresentationKind::CheckCompleted,
        PresentationKind::CheckRejected,
        PresentationKind::NeedsExecRight,
        PresentationKind::Failed,
        PresentationKind::Cancelled,
        PresentationKind::ResourceExhausted,
    ];
    for kind in all {
        let text = kind.label();
        assert!(
            !text.contains("Proof passed"),
            "host presentation must never claim 'Proof passed': '{text}'"
        );
        assert!(
            !text.contains("policy satisfied"),
            "host presentation must never claim 'policy satisfied': '{text}'"
        );
    }
    assert_ne!(
        PresentationKind::CompileCompleted,
        PresentationKind::RunCompleted
    );
    assert_ne!(
        PresentationKind::CompileCompleted,
        PresentationKind::CheckCompleted
    );
    assert_ne!(
        PresentationKind::RunCompleted,
        PresentationKind::CheckCompleted
    );
    assert_ne!(
        PresentationKind::CompileCompleted.label(),
        PresentationKind::RunCompleted.label()
    );
    assert_ne!(
        PresentationKind::CompileCompleted.label(),
        PresentationKind::CheckCompleted.label()
    );
    assert_ne!(
        PresentationKind::RunCompleted.label(),
        PresentationKind::CheckCompleted.label()
    );
}

fn complete_controllable_stage(
    coord: &mut CheckingCoordinator<ControllableBackend, ManualClock>,
    job: krino_job::JobId,
    report: FinishReport,
) {
    coord.backend_mut().push_event(BackendEvent::Started(job));
    coord
        .backend_mut()
        .push_event(BackendEvent::Finished { job, report });
    let _ = coord.poll_backend();
}

#[test]
fn controllable_coordinator_shared_contract_and_negative_order() {
    assert_presentation_invariants();

    let clock = ManualClock::new(10);
    let mut coord = CheckingCoordinator::new(ControllableBackend::new(), clock);
    let session = coord.open_session().expect("session");
    let versions = Versions::new(1, 1, 1);
    let budget = JobBudget::new(1, 500);
    let digest = sample_digest(0x42);

    // 1. Out-of-order check_before_compile creates zero child jobs, zero launches, zero commits.
    let parent_neg = coord
        .submit_check_pipeline(session, versions, budget, digest)
        .expect("pipeline");
    let before_launches = coord.backend().submitted().len();
    let err = coord
        .submit_stage(
            parent_neg,
            CheckStage::Check,
            WorkerRoleConfig::Check(CheckRoleConfig::new()),
            versions,
            budget,
            digest,
        )
        .expect_err("check before compile must be rejected");
    assert_eq!(
        err,
        CoordinatorError::StageOutOfOrder {
            expected: Some(CheckStage::Elaborate),
            requested: CheckStage::Check,
        }
    );
    assert_eq!(coord.backend().submitted().len(), before_launches);
    assert_eq!(coord.layer().machine().children(parent_neg), Some(&[][..]));
    assert!(coord.committed_conclusions().is_empty());

    // Wrong role and version mismatch also rejected with zero launches.
    assert_eq!(
        coord.submit_stage(
            parent_neg,
            CheckStage::Elaborate,
            WorkerRoleConfig::Check(CheckRoleConfig::new()),
            versions,
            budget,
            digest,
        ),
        Err(CoordinatorError::WrongStageRole {
            stage: CheckStage::Elaborate,
            expected: WorkerRole::Compile,
            actual: WorkerRole::Check,
        })
    );
    assert_eq!(
        coord.submit_stage(
            parent_neg,
            CheckStage::Elaborate,
            WorkerRoleConfig::Compile(CompileRoleConfig::document_default()),
            Versions::new(2, 1, 1),
            budget,
            digest,
        ),
        Err(CoordinatorError::VersionMismatch {
            parent: parent_neg,
            expected: versions,
            actual: Versions::new(2, 1, 1),
        })
    );
    assert_eq!(coord.backend().submitted().len(), before_launches);

    // Cancel parent_neg -> Cancelled, zero commits.
    assert_eq!(
        coord.cancel(parent_neg, CancelReason::UserStop),
        CancelAck::Cancelled
    );
    assert_eq!(
        coord.presentation_for(parent_neg),
        Some(PresentationKind::Cancelled)
    );
    assert!(coord.committed_conclusions().is_empty());

    // 2. Full Elaborate -> Export -> Check -> Commit path.
    let parent_ok = coord
        .submit_check_pipeline(session, versions, budget, digest)
        .expect("pipeline ok");
    let elab = coord
        .submit_stage(
            parent_ok,
            CheckStage::Elaborate,
            WorkerRoleConfig::Compile(CompileRoleConfig::document_default()),
            versions,
            budget,
            digest,
        )
        .expect("elaborate");
    // Cannot submit Export before Elaborate succeeds.
    assert_eq!(
        coord.submit_stage(
            parent_ok,
            CheckStage::Export,
            WorkerRoleConfig::Compile(CompileRoleConfig::document_default()),
            versions,
            budget,
            digest,
        ),
        Err(CoordinatorError::PreviousStageNotSucceeded {
            previous: CheckStage::Elaborate,
            requested: CheckStage::Export,
        })
    );
    complete_controllable_stage(&mut coord, elab, FinishReport::CompletedOk);

    let export = coord
        .submit_stage(
            parent_ok,
            CheckStage::Export,
            WorkerRoleConfig::Compile(CompileRoleConfig::document_default()),
            versions,
            budget,
            digest,
        )
        .expect("export");
    complete_controllable_stage(&mut coord, export, FinishReport::CompletedOk);

    let check = coord
        .submit_stage(
            parent_ok,
            CheckStage::Check,
            WorkerRoleConfig::Check(CheckRoleConfig::new()),
            versions,
            budget,
            digest,
        )
        .expect("check");
    complete_controllable_stage(&mut coord, check, FinishReport::CompletedOk);

    // Digest mismatch fails without committing.
    assert_eq!(
        coord.try_commit(parent_ok, digest, sample_digest(0x99)),
        Err(CoordinatorError::DigestMismatch {
            exported: digest,
            checked: sample_digest(0x99),
        })
    );
    assert!(coord.committed_conclusions().is_empty());

    let receipt = coord
        .try_commit(parent_ok, digest, digest)
        .expect("commit receipt");
    assert_eq!(receipt.parent, parent_ok);
    assert_eq!(receipt.execution_mode, ExecutionMode::HostSimulated);
    assert_eq!(receipt.presentation, PresentationKind::CheckCompleted);
    assert_eq!(coord.committed_conclusions(), &[parent_ok]);
    assert_eq!(
        coord.presentation_for(parent_ok),
        Some(PresentationKind::CheckCompleted)
    );
    assert_eq!(
        coord.take_terminal(parent_ok),
        Some(TerminalState::Completed(CompletedOutcome::Succeeded(
            CompletionKind::CheckCommitted
        )))
    );
    assert_eq!(coord.take_terminal(parent_ok), None);

    // 3. Check rejected -> CheckerRejected, zero new commits.
    let parent_rej = coord
        .submit_check_pipeline(session, versions, budget, digest)
        .expect("pipeline rej");
    let e2 = coord
        .submit_stage(
            parent_rej,
            CheckStage::Elaborate,
            WorkerRoleConfig::Compile(CompileRoleConfig::document_default()),
            versions,
            budget,
            digest,
        )
        .expect("e2");
    complete_controllable_stage(&mut coord, e2, FinishReport::CompletedOk);
    let x2 = coord
        .submit_stage(
            parent_rej,
            CheckStage::Export,
            WorkerRoleConfig::Compile(CompileRoleConfig::document_default()),
            versions,
            budget,
            digest,
        )
        .expect("x2");
    complete_controllable_stage(&mut coord, x2, FinishReport::CompletedOk);
    let c2 = coord
        .submit_stage(
            parent_rej,
            CheckStage::Check,
            WorkerRoleConfig::Check(CheckRoleConfig::new()),
            versions,
            budget,
            digest,
        )
        .expect("c2");
    complete_controllable_stage(
        &mut coord,
        c2,
        FinishReport::SemanticError(SemanticError::CheckerRejected),
    );
    assert_eq!(
        coord.terminal(parent_rej),
        Some(TerminalState::Completed(CompletedOutcome::SemanticError(
            SemanticError::CheckerRejected
        )))
    );
    assert_eq!(
        coord.presentation_for(parent_rej),
        Some(PresentationKind::CheckRejected)
    );
    assert_eq!(
        coord.try_commit(parent_rej, digest, digest),
        Err(CoordinatorError::StagesIncomplete(parent_rej))
    );
    assert_eq!(coord.committed_conclusions(), &[parent_ok]);

    // 4. Distinct presentations for compile, run, and check.
    let comp = coord
        .submit_compile(
            session,
            versions,
            CompileRoleConfig::document_default(),
            budget,
            digest,
        )
        .expect("compile");
    complete_controllable_stage(&mut coord, comp, FinishReport::CompletedOk);
    let run = coord
        .submit_run(session, versions, budget, digest)
        .expect("run");
    complete_controllable_stage(&mut coord, run, FinishReport::CompletedOk);
    assert_eq!(
        coord.presentation_for(comp),
        Some(PresentationKind::CompileCompleted)
    );
    assert_eq!(
        coord.presentation_for(run),
        Some(PresentationKind::RunCompleted)
    );
    assert_eq!(
        coord.metadata(comp).expect("m").manifest().execution_mode(),
        ExecutionMode::HostSimulated
    );
    assert_eq!(
        coord.metadata(run).expect("m").manifest().execution_mode(),
        ExecutionMode::HostSimulated
    );
    assert!(coord.shutdown().is_empty());
}

#[cfg(target_os = "linux")]
mod linux_three_workers {
    use std::collections::BTreeSet;
    use std::fs;
    use std::os::unix::fs::PermissionsExt;
    use std::path::{Path, PathBuf};
    use std::process::Command;
    use std::sync::atomic::{AtomicUsize, Ordering};
    use std::sync::{Arc, Mutex};
    use std::time::{Duration, Instant};

    use krino_job::{
        BackendJobRequest, BudgetKind, CancelDetail, CgroupPolicy, ExhaustionDetail, FailureReason,
        FinalReportKind, HandoffDir, HostBackend, HostBackendConfig, HostCommandSpec, JobBackend,
        JobClock, JobPhase, OutputLimits, ScratchCleanup, SessionPort, StreamLimit, TeardownScope,
        format_digest_hex,
    };

    use super::*;

    fn compile_bin() -> PathBuf {
        PathBuf::from(env!("CARGO_BIN_EXE_krino-worker-compile"))
    }

    fn run_bin() -> PathBuf {
        PathBuf::from(env!("CARGO_BIN_EXE_krino-worker-run"))
    }

    fn check_bin() -> PathBuf {
        PathBuf::from(env!("CARGO_BIN_EXE_krino-worker-check"))
    }

    fn default_limits() -> OutputLimits {
        OutputLimits::new(StreamLimit::new(16 * 1024), 64, 512, 32, 512, 100)
    }

    fn cgroup_budget() -> JobBudget {
        JobBudget::new(1, 300).with_memory_limits(Some(16 * 1024 * 1024), Some(64 * 1024 * 1024))
    }

    fn require_cgroup_backend(
        clock: &ManualClock,
        resolver: impl Fn(&BackendJobRequest) -> HostCommandSpec + 'static,
    ) -> HostBackend {
        let cfg = HostBackendConfig::new(CgroupPolicy::RequireSystemdUserScope, default_limits());
        HostBackend::new(clock.fork(), cfg, resolver).expect("systemd-run --user memory delegation")
    }

    fn drain_until<B, P>(
        coord: &mut CheckingCoordinator<B, ManualClock>,
        timeout: Duration,
        mut pred: P,
    ) where
        B: JobBackend,
        P: FnMut(&mut CheckingCoordinator<B, ManualClock>) -> bool,
    {
        let dl = Instant::now() + timeout;
        while Instant::now() < dl {
            if pred(coord) {
                return;
            }
            let _ = coord.poll_backend();
            if pred(coord) {
                return;
            }
            let _ = coord.wait_one_event();
        }
        let _ = coord.poll_backend();
        assert!(
            pred(coord),
            "condition not satisfied within {} ms",
            timeout.as_millis()
        );
    }

    fn parse_kv_from_stdout(stdout: &str, key: &str) -> Option<String> {
        let prefix = format!("{key}=");
        stdout
            .lines()
            .find_map(|line| line.strip_prefix(&prefix).map(str::to_owned))
    }

    fn run_pipeline_with_check_script(
        script: &str,
        expected_parent_terminal: TerminalState,
        expect_commit: bool,
    ) {
        let mut handoff = HandoffDir::new("pipe-script").expect("handoff");
        let handoff_path = handoff.path().to_path_buf();
        let export_rel = "proof.export".to_owned();
        let export_full = handoff_path.join(&export_rel);
        let digest = sample_digest(0x55);
        let digest_hex = format_digest_hex(digest);
        let script_owned = script.to_owned();

        let clock = ManualClock::new(10);
        let h_root = handoff_path.clone();
        let e_full = export_full.clone();
        let e_rel = export_rel.clone();
        let d_hex = digest_hex.clone();
        let backend = require_cgroup_backend(&clock, move |req| match req.role.role() {
            WorkerRole::Compile => HostCommandSpec::new(compile_bin())
                .with_args([
                    "--mode",
                    "ok",
                    "--export-out",
                    &e_full.to_string_lossy(),
                    "--export-rel",
                    &e_rel,
                    "--digest",
                    &d_hex,
                ])
                .with_require_structured_report(true)
                .with_handoff_root(&h_root),
            WorkerRole::Check => HostCommandSpec::new(check_bin())
                .with_args([
                    "--export-in",
                    &e_full.to_string_lossy(),
                    "--script",
                    &script_owned,
                    "--report-digest",
                    &d_hex,
                    "--assert-no-systemd-env",
                ])
                .with_working_dir(&h_root)
                .with_require_structured_report(true),
            WorkerRole::Run => HostCommandSpec::new(run_bin()).with_require_structured_report(true),
        });

        let mut coord = CheckingCoordinator::new(backend, clock);
        let session = coord.open_session().expect("session");
        let versions = Versions::new(1, 1, 1);
        let budget = cgroup_budget();
        let parent = coord
            .submit_check_pipeline(session, versions, budget, digest)
            .expect("pipeline");

        let elab = coord
            .submit_stage(
                parent,
                CheckStage::Elaborate,
                WorkerRoleConfig::Compile(CompileRoleConfig::document_default()),
                versions,
                budget,
                digest,
            )
            .expect("elab");
        drain_until(&mut coord, Duration::from_secs(10), |c| {
            c.terminal(elab).is_some()
        });
        assert!(
            coord
                .terminal(elab)
                .is_some_and(TerminalState::is_succeeded)
        );

        let export = coord
            .submit_stage(
                parent,
                CheckStage::Export,
                WorkerRoleConfig::Compile(CompileRoleConfig::document_default()),
                versions,
                budget,
                digest,
            )
            .expect("export");
        drain_until(&mut coord, Duration::from_secs(10), |c| {
            c.terminal(export).is_some()
        });
        assert!(
            coord
                .terminal(export)
                .is_some_and(TerminalState::is_succeeded)
        );
        let exp_digest = coord
            .backend()
            .record(export)
            .and_then(|r| r.handoff_report.as_ref())
            .and_then(|h| h.digest)
            .expect("export digest");

        let check = coord
            .submit_stage(
                parent,
                CheckStage::Check,
                WorkerRoleConfig::Check(CheckRoleConfig::new()),
                versions,
                budget,
                exp_digest,
            )
            .expect("check");
        drain_until(&mut coord, Duration::from_secs(10), |c| {
            c.terminal(check).is_some()
        });

        if expect_commit {
            let chk_digest = coord
                .backend()
                .record(check)
                .and_then(|r| r.handoff_report.as_ref())
                .and_then(|h| h.digest)
                .expect("check digest");
            let receipt = coord
                .try_commit(parent, exp_digest, chk_digest)
                .expect("commit");
            assert_eq!(receipt.presentation, PresentationKind::CheckCompleted);
            assert_eq!(coord.committed_conclusions(), &[parent]);
        } else {
            assert!(
                coord.try_commit(parent, exp_digest, exp_digest).is_err(),
                "script '{script}' must never commit"
            );
            assert!(
                coord.committed_conclusions().is_empty(),
                "script '{script}' committed unexpectedly"
            );
        }

        assert_eq!(
            coord.take_terminal(parent),
            Some(expected_parent_terminal),
            "unexpected parent terminal for script '{script}'"
        );
        assert_eq!(
            coord.take_terminal(parent),
            None,
            "parent must emit terminal state exactly once for script '{script}'"
        );
        assert!(coord.shutdown().is_empty());
        handoff.cleanup().expect("handoff cleanup");
    }

    #[test]
    fn host_three_distinct_os_workers_handoff_and_shared_contract() {
        assert_presentation_invariants();

        let mut handoff = HandoffDir::new("three-workers").expect("handoff");
        let handoff_path = handoff.path().to_path_buf();
        let export_rel = "module.export".to_owned();
        let export_full = handoff_path.join(&export_rel);
        let digest = sample_digest(0x7a);
        let digest_hex = format_digest_hex(digest);

        let clock = ManualClock::new(100);
        let h_root = handoff_path.clone();
        let e_full = export_full.clone();
        let e_rel = export_rel.clone();
        let d_hex = digest_hex.clone();
        let backend = require_cgroup_backend(&clock, move |req| match req.role.role() {
            WorkerRole::Compile => HostCommandSpec::new(compile_bin())
                .with_args([
                    "--mode",
                    "ok",
                    "--export-out",
                    &e_full.to_string_lossy(),
                    "--export-rel",
                    &e_rel,
                    "--digest",
                    &d_hex,
                ])
                .with_require_structured_report(true)
                .with_handoff_root(&h_root),
            WorkerRole::Run => HostCommandSpec::new(run_bin())
                .with_args(["--mode", "ok"])
                .with_require_structured_report(true),
            WorkerRole::Check => HostCommandSpec::new(check_bin())
                .with_args([
                    "--export-in",
                    &e_full.to_string_lossy(),
                    "--script",
                    "accept",
                    "--report-digest",
                    &d_hex,
                    "--assert-no-systemd-env",
                ])
                .with_working_dir(&h_root)
                .with_require_structured_report(true),
        });

        let mut coord = CheckingCoordinator::new(backend, clock);
        let session = coord.open_session().expect("session");
        let versions = Versions::new(1, 2, 3);
        let budget = cgroup_budget();

        // Check-before-compile negative check on HostBackend: zero launches, zero commits.
        let neg_parent = coord
            .submit_check_pipeline(session, versions, budget, digest)
            .expect("neg parent");
        assert_eq!(
            coord.submit_stage(
                neg_parent,
                CheckStage::Check,
                WorkerRoleConfig::Check(CheckRoleConfig::new()),
                versions,
                budget,
                digest,
            ),
            Err(CoordinatorError::StageOutOfOrder {
                expected: Some(CheckStage::Elaborate),
                requested: CheckStage::Check,
            })
        );
        assert_eq!(coord.layer().machine().children(neg_parent), Some(&[][..]));
        assert_eq!(
            coord.cancel(neg_parent, CancelReason::UserStop),
            CancelAck::Cancelled
        );

        // Full 3-stage pipeline + standalone Run worker.
        let parent = coord
            .submit_check_pipeline(session, versions, budget, digest)
            .expect("pipeline");
        let elab = coord
            .submit_stage(
                parent,
                CheckStage::Elaborate,
                WorkerRoleConfig::Compile(CompileRoleConfig::document_default()),
                versions,
                budget,
                digest,
            )
            .expect("elab");
        drain_until(&mut coord, Duration::from_secs(10), |c| {
            c.terminal(elab).is_some()
        });
        assert_eq!(
            coord.presentation_for(elab),
            Some(PresentationKind::CompileCompleted)
        );

        let export = coord
            .submit_stage(
                parent,
                CheckStage::Export,
                WorkerRoleConfig::Compile(CompileRoleConfig::document_default()),
                versions,
                budget,
                digest,
            )
            .expect("export");
        drain_until(&mut coord, Duration::from_secs(10), |c| {
            c.terminal(export).is_some()
        });
        let export_rec = coord.backend().record(export).expect("export record");
        assert_eq!(export_rec.scratch_cleanup, ScratchCleanup::Cleaned);
        let export_scratch = export_rec.scratch_path.as_deref().expect("export scratch");
        assert!(
            !Path::new(export_scratch).exists(),
            "compile scratch must be deleted after teardown"
        );
        assert!(
            export_full.exists(),
            "handoff export must outlive compile scratch cleanup"
        );
        let exp_report = export_rec.handoff_report.as_ref().expect("export report");
        assert_eq!(exp_report.final_kind, Some(FinalReportKind::Ok));
        assert_eq!(exp_report.digest, Some(digest));

        let check = coord
            .submit_stage(
                parent,
                CheckStage::Check,
                WorkerRoleConfig::Check(CheckRoleConfig::new()),
                versions,
                budget,
                exp_report.digest.expect("digest"),
            )
            .expect("check");
        drain_until(&mut coord, Duration::from_secs(10), |c| {
            c.terminal(check).is_some()
        });
        let check_rec = coord.backend().record(check).expect("check record");
        assert_eq!(check_rec.scratch_cleanup, ScratchCleanup::Cleaned);
        let chk_report = check_rec.handoff_report.as_ref().expect("check report");
        assert_eq!(chk_report.final_kind, Some(FinalReportKind::CheckAccepted));
        assert_eq!(chk_report.digest, Some(digest));

        let receipt = coord
            .try_commit(
                parent,
                exp_report.digest.unwrap(),
                chk_report.digest.unwrap(),
            )
            .expect("commit");
        assert_eq!(receipt.execution_mode, ExecutionMode::HostSimulated);
        assert_eq!(receipt.presentation, PresentationKind::CheckCompleted);
        assert_eq!(coord.committed_conclusions(), &[parent]);

        let run_job = coord
            .submit_run(session, versions, budget, digest)
            .expect("run");
        drain_until(&mut coord, Duration::from_secs(10), |c| {
            c.terminal(run_job).is_some()
        });
        assert_eq!(
            coord.presentation_for(run_job),
            Some(PresentationKind::RunCompleted)
        );
        let run_rec = coord.backend().record(run_job).expect("run record");
        assert_eq!(run_rec.scratch_cleanup, ScratchCleanup::Cleaned);

        // Verify all 3 worker binaries ran as distinct OS PIDs with distinct private TMPDIRs.
        let mut pids = BTreeSet::new();
        let mut tmpdirs = BTreeSet::new();
        pids.insert(std::process::id().to_string());
        for job_id in [export, run_job, check] {
            let rec = coord.backend().record(job_id).expect("rec");
            let stdout = rec
                .stdout_snapshot
                .as_ref()
                .expect("stdout")
                .render_with_marker();
            let pid = parse_kv_from_stdout(&stdout, "PID").expect("PID line");
            let tmpdir = parse_kv_from_stdout(&stdout, "TMPDIR").expect("TMPDIR line");
            assert!(pids.insert(pid.clone()), "duplicate worker PID {pid}");
            assert!(
                tmpdirs.insert(tmpdir.clone()),
                "duplicate worker TMPDIR {tmpdir}"
            );
            assert_eq!(rec.scratch_path.as_deref(), Some(tmpdir.as_str()));
            assert!(!Path::new(&tmpdir).exists());
        }
        assert_eq!(pids.len(), 4);
        assert_eq!(tmpdirs.len(), 3);

        assert!(coord.shutdown().is_empty());
        handoff.cleanup().expect("handoff cleanup");
    }

    #[test]
    fn check_worker_sideband_verdicts_and_protocol_violations_never_commit() {
        run_pipeline_with_check_script(
            "accept",
            TerminalState::Completed(CompletedOutcome::Succeeded(CompletionKind::CheckCommitted)),
            true,
        );
        run_pipeline_with_check_script(
            "exit0-reject",
            TerminalState::Completed(CompletedOutcome::SemanticError(
                SemanticError::CheckerRejected,
            )),
            false,
        );
        for proto_script in [
            "missing-report",
            "malformed-report",
            "oversized-report",
            "unterminated-line",
            "fifo-report",
            "bad-digest",
        ] {
            run_pipeline_with_check_script(
                proto_script,
                TerminalState::Failed(FailureReason::ProtocolError),
                false,
            );
        }
        run_pipeline_with_check_script(
            "crash",
            TerminalState::Failed(FailureReason::WorkerCrash),
            false,
        );
    }

    #[test]
    fn export_artifact_missing_symlink_and_oversized_fail_protocol_before_check() {
        for mode in ["missing-export", "symlink-export", "oversized-export"] {
            let mut handoff = HandoffDir::new("export-neg").expect("handoff");
            let h_root = handoff.path().to_path_buf();
            let export_rel = format!("{mode}.bin");
            let export_full = h_root.join(&export_rel);
            let digest = sample_digest(0x61);
            let digest_hex = format_digest_hex(digest);
            let check_launched = Arc::new(Mutex::new(false));
            let check_flag = Arc::clone(&check_launched);
            let compile_calls = Arc::new(AtomicUsize::new(0));
            let compile_counter = Arc::clone(&compile_calls);
            let mode_owned = mode.to_owned();

            let clock = ManualClock::new(10);
            let h_clone = h_root.clone();
            let backend = require_cgroup_backend(&clock, move |req| match req.role.role() {
                WorkerRole::Compile => {
                    let call_idx = compile_counter.fetch_add(1, Ordering::Relaxed);
                    if call_idx == 0 {
                        HostCommandSpec::new(compile_bin())
                            .with_args(["--mode", "ok"])
                            .with_require_structured_report(true)
                    } else {
                        HostCommandSpec::new(compile_bin())
                            .with_args([
                                "--mode",
                                &mode_owned,
                                "--export-out",
                                &export_full.to_string_lossy(),
                                "--export-rel",
                                &export_rel,
                                "--digest",
                                &digest_hex,
                                "--bytes",
                                "4096",
                            ])
                            .with_require_structured_report(true)
                            .with_handoff_root(&h_clone)
                            .with_max_export_bytes(1024)
                    }
                }
                WorkerRole::Check => {
                    *check_flag.lock().expect("lock") = true;
                    HostCommandSpec::new(check_bin()).with_require_structured_report(true)
                }
                WorkerRole::Run => HostCommandSpec::new(run_bin()),
            });

            let mut coord = CheckingCoordinator::new(backend, clock);
            let session = coord.open_session().expect("session");
            let versions = Versions::new(1, 1, 1);
            let budget = cgroup_budget();
            let parent = coord
                .submit_check_pipeline(session, versions, budget, digest)
                .expect("pipeline");

            let elab = coord
                .submit_stage(
                    parent,
                    CheckStage::Elaborate,
                    WorkerRoleConfig::Compile(CompileRoleConfig::document_default()),
                    versions,
                    budget,
                    digest,
                )
                .expect("elab");
            drain_until(&mut coord, Duration::from_secs(10), |c| {
                c.terminal(elab).is_some()
            });
            assert!(
                coord
                    .terminal(elab)
                    .is_some_and(TerminalState::is_succeeded)
            );

            let export = coord
                .submit_stage(
                    parent,
                    CheckStage::Export,
                    WorkerRoleConfig::Compile(CompileRoleConfig::document_default()),
                    versions,
                    budget,
                    digest,
                )
                .expect("export");
            drain_until(&mut coord, Duration::from_secs(10), |c| {
                c.terminal(parent).is_some()
            });
            assert_eq!(
                coord.terminal(export),
                Some(TerminalState::Failed(FailureReason::ProtocolError)),
                "mode '{mode}' must fail with ProtocolError"
            );
            assert_eq!(
                coord.take_terminal(parent),
                Some(TerminalState::Failed(FailureReason::ProtocolError)),
                "parent must fail with ProtocolError for '{mode}'"
            );
            assert_eq!(coord.take_terminal(parent), None);
            assert!(!*check_launched.lock().expect("lock"));
            assert!(coord.committed_conclusions().is_empty());
            assert!(coord.shutdown().is_empty());
            handoff.cleanup().expect("cleanup");
        }
    }

    #[test]
    fn compile_sideband_needs_exec_right_and_elaboration_error_halt_before_check() {
        for (mode, expected_terminal, expected_pres) in [
            (
                "needs-exec-right",
                TerminalState::Completed(CompletedOutcome::NeedsExecRight),
                PresentationKind::NeedsExecRight,
            ),
            (
                "elaboration-error",
                TerminalState::Completed(CompletedOutcome::SemanticError(
                    SemanticError::ElaborationError,
                )),
                PresentationKind::Failed,
            ),
        ] {
            let check_launched = Arc::new(Mutex::new(false));
            let check_flag = Arc::clone(&check_launched);
            let mode_owned = mode.to_owned();
            let clock = ManualClock::new(10);
            let backend = require_cgroup_backend(&clock, move |req| match req.role.role() {
                WorkerRole::Compile => HostCommandSpec::new(compile_bin())
                    .with_args(["--mode", &mode_owned])
                    .with_require_structured_report(true),
                WorkerRole::Check => {
                    *check_flag.lock().expect("lock") = true;
                    HostCommandSpec::new(check_bin()).with_require_structured_report(true)
                }
                WorkerRole::Run => HostCommandSpec::new(run_bin()),
            });

            let mut coord = CheckingCoordinator::new(backend, clock);
            let session = coord.open_session().expect("session");
            let versions = Versions::new(1, 1, 1);
            let budget = cgroup_budget();
            let digest = sample_digest(0x62);
            let parent = coord
                .submit_check_pipeline(session, versions, budget, digest)
                .expect("pipeline");
            let elab = coord
                .submit_stage(
                    parent,
                    CheckStage::Elaborate,
                    WorkerRoleConfig::Compile(CompileRoleConfig::document_default()),
                    versions,
                    budget,
                    digest,
                )
                .expect("elab");
            drain_until(&mut coord, Duration::from_secs(10), |c| {
                c.terminal(parent).is_some()
            });
            assert_eq!(coord.terminal(elab), Some(expected_terminal));
            assert_eq!(coord.presentation_for(parent), Some(expected_pres));
            assert_eq!(coord.take_terminal(parent), Some(expected_terminal));
            assert_eq!(coord.take_terminal(parent), None);
            assert!(
                coord
                    .submit_stage(
                        parent,
                        CheckStage::Export,
                        WorkerRoleConfig::Compile(CompileRoleConfig::document_default()),
                        versions,
                        budget,
                        digest,
                    )
                    .is_err()
            );
            assert!(!*check_launched.lock().expect("lock"));
            assert!(coord.committed_conclusions().is_empty());
            assert!(coord.shutdown().is_empty());
        }
    }

    #[test]
    fn multistage_sideband_reports_ok_and_force_kills_protocol_violations() {
        // 1. Multi-stage normal completion (2 stages -> ok).
        let clock = ManualClock::new(10);
        let backend = require_cgroup_backend(&clock, |_| {
            HostCommandSpec::new(compile_bin())
                .with_args(["--mode", "multi-stage-ok"])
                .with_require_structured_report(true)
        });
        let mut coord = CheckingCoordinator::new(backend, clock);
        let session = coord.open_session().expect("session");
        let job_ok = coord
            .submit_compile_stages(
                session,
                Versions::new(1, 1, 1),
                2,
                CompileRoleConfig::document_default(),
                cgroup_budget(),
                sample_digest(0x63),
            )
            .expect("submit multi-stage ok");
        drain_until(&mut coord, Duration::from_secs(10), |c| {
            c.terminal(job_ok).is_some()
        });
        assert_eq!(
            coord.terminal(job_ok),
            Some(TerminalState::Completed(CompletedOutcome::Succeeded(
                CompletionKind::Standard
            )))
        );
        let ok_rec = coord.backend().record(job_ok).expect("ok rec");
        assert_eq!(
            ok_rec.handoff_report.as_ref().map(|h| h.stages_reported),
            Some(2)
        );
        assert!(coord.shutdown().is_empty());

        // 2. Duplicate and out-of-order stage lines trigger ProtocolError + ForceKill.
        for bad_mode in ["multi-stage-duplicate", "multi-stage-out-of-order"] {
            let mode_owned = bad_mode.to_owned();
            let clock2 = ManualClock::new(10);
            let backend2 = require_cgroup_backend(&clock2, move |_| {
                HostCommandSpec::new(compile_bin())
                    .with_args(["--mode", &mode_owned])
                    .with_require_structured_report(true)
            });
            let mut coord2 = CheckingCoordinator::new(backend2, clock2);
            let s2 = coord2.open_session().expect("session");
            let bad_job = coord2
                .submit_compile_stages(
                    s2,
                    Versions::new(1, 1, 1),
                    2,
                    CompileRoleConfig::document_default(),
                    cgroup_budget(),
                    sample_digest(0x64),
                )
                .expect("submit bad multi-stage");
            drain_until(&mut coord2, Duration::from_secs(10), |c| {
                c.terminal(bad_job).is_some()
                    && c.backend()
                        .record(bad_job)
                        .is_some_and(|r| r.stop_timeline.last_worker_stopped_ns.is_some())
            });
            assert_eq!(
                coord2.terminal(bad_job),
                Some(TerminalState::Failed(FailureReason::ProtocolError)),
                "mode '{bad_mode}' must trigger ProtocolError"
            );
            let rec = coord2.backend().record(bad_job).expect("bad rec");
            assert!(
                rec.stop_timeline.killed,
                "mode '{bad_mode}' must trigger ForceKill on spinning worker"
            );
            assert_eq!(rec.teardown_scope, TeardownScope::ProcessTreeConfirmed);
            assert!(coord2.shutdown().is_empty());
        }
    }

    #[test]
    fn clean_check_env_strips_inherited_poison_in_cgroup_and_fallback() {
        const CHILD_GUARD: &str = "KRINO_POISONED_ENV_CHILD";
        if std::env::var_os(CHILD_GUARD).is_none() {
            let exe = std::env::current_exe().expect("current test exe");
            let output = Command::new(exe)
                .args([
                    "--exact",
                    "linux_three_workers::clean_check_env_strips_inherited_poison_in_cgroup_and_fallback",
                    "--nocapture",
                ])
                .env(CHILD_GUARD, "1")
                .env("LEAN_PATH", "/poisoned/olean")
                .env("LD_PRELOAD", "/poisoned/lib.so")
                .env("LD_LIBRARY_PATH", "/poisoned/lib")
                .output()
                .expect("re-exec poisoned coordinator child");
            let stdout_str = String::from_utf8_lossy(&output.stdout);
            assert!(
                output.status.success(),
                "poisoned coordinator child failed (status={}):\nstdout:\n{stdout_str}\nstderr:\n{}",
                output.status,
                String::from_utf8_lossy(&output.stderr)
            );
            assert!(
                stdout_str.contains("1 passed"),
                "re-exec child must execute the target test, got:\n{stdout_str}"
            );
            return;
        }

        // Verify the coordinator process itself truly carries the poisoned vars.
        assert_eq!(std::env::var("LEAN_PATH").as_deref(), Ok("/poisoned/olean"));
        assert_eq!(
            std::env::var("LD_PRELOAD").as_deref(),
            Ok("/poisoned/lib.so")
        );
        assert_eq!(
            std::env::var("LD_LIBRARY_PATH").as_deref(),
            Ok("/poisoned/lib")
        );

        let mut handoff = HandoffDir::new("clean-env").expect("handoff");
        let export_file = handoff.path().join("sealed.export");
        fs::write(&export_file, b"sealed-proof-bytes\n").expect("write export");
        let digest = sample_digest(0x71);
        let digest_hex = format_digest_hex(digest);

        for policy in [
            CgroupPolicy::RequireSystemdUserScope,
            CgroupPolicy::ForceFallbackNoCgroup,
        ] {
            let layer_clock = ManualClock::new(10);
            let h2 = handoff.path().to_path_buf();
            let e2 = export_file.clone();
            let d2 = digest_hex.clone();
            let b2 = HostBackend::new(
                layer_clock.fork(),
                HostBackendConfig::new(policy, default_limits()),
                move |_| {
                    HostCommandSpec::new(check_bin())
                        .with_args([
                            "--export-in",
                            &e2.to_string_lossy(),
                            "--script",
                            "accept",
                            "--report-digest",
                            &d2,
                            "--assert-no-systemd-env",
                            "--dump-env",
                        ])
                        .with_working_dir(&h2)
                        .with_require_structured_report(true)
                },
            )
            .expect("host backend");
            let mut layer = krino_job::JobLayer::new(b2, layer_clock);
            let s2 = layer.open_session().expect("session");
            let chk = layer
                .submit_single(
                    krino_job::JobSpec::single(s2, Versions::new(1, 1, 1)),
                    WorkerRoleConfig::Check(CheckRoleConfig::new()),
                    cgroup_budget(),
                    digest,
                )
                .expect("submit check");

            let dl = Instant::now() + Duration::from_secs(10);
            while layer.terminal(chk).is_none() && Instant::now() < dl {
                let _ = layer.poll_backend();
                let _ = layer.wait_one_event();
            }
            assert_eq!(
                layer.terminal(chk),
                Some(TerminalState::Completed(CompletedOutcome::Succeeded(
                    CompletionKind::Standard
                ))),
                "clean check worker failed under {policy:?}; stderr={:?}",
                layer
                    .backend()
                    .record(chk)
                    .and_then(|r| r.stderr_snapshot.as_ref())
                    .map(|s| s.render_with_marker())
            );
            let stdout = layer
                .backend()
                .record(chk)
                .and_then(|r| r.stdout_snapshot.as_ref())
                .expect("stdout")
                .render_with_marker();
            for forbidden in [
                "ENV:LEAN_PATH=",
                "ENV:LD_PRELOAD=",
                "ENV:LD_LIBRARY_PATH=",
                "ENV:XDG_RUNTIME_DIR=",
                "ENV:DBUS_SESSION_BUS_ADDRESS=",
                "ENV:HOME=",
                "ENV:KRINO_POISONED_ENV_CHILD=",
            ] {
                assert!(
                    !stdout.contains(forbidden),
                    "forbidden env '{forbidden}' leaked under {policy:?}:\n{stdout}"
                );
            }
            assert!(stdout.contains("ENV:PATH=/usr/bin:/bin"));
            assert!(stdout.contains("ENV:TMPDIR="));
            assert!(stdout.contains("ENV:KRINO_REPORT_FILE="));
            assert!(stdout.contains("ENV:LEAN_NUM_THREADS=1"));
            assert!(layer.shutdown().is_empty());
        }
        handoff.cleanup().expect("cleanup");
    }

    #[test]
    fn clean_check_prelaunch_rejects_plugins_olean_and_loader_env_without_spawning() {
        let mut olean_dir = HandoffDir::new("olean-cwd").expect("olean dir");
        fs::write(olean_dir.path().join("Fake.olean"), b"not-allowed").expect("write olean");
        let olean_path = olean_dir.path().to_path_buf();

        let bad_specs: Vec<(&str, HostCommandSpec)> = vec![
            (
                "--plugin flag",
                HostCommandSpec::new(check_bin()).with_args(["--plugin", "evil.so"]),
            ),
            (
                "--plugin= flag",
                HostCommandSpec::new(check_bin()).with_args(["--plugin=evil.so"]),
            ),
            (
                "--load-dynlib flag",
                HostCommandSpec::new(check_bin()).with_args(["--load-dynlib", "evil.so"]),
            ),
            (
                "--load-dynlib= flag",
                HostCommandSpec::new(check_bin()).with_args(["--load-dynlib=evil.so"]),
            ),
            (
                ".olean arg",
                HostCommandSpec::new(check_bin()).with_args(["--export-in", "Foo.olean"]),
            ),
            (
                "LEAN_PATH extra_env",
                HostCommandSpec::new(check_bin()).with_extra_env([("LEAN_PATH", "/some/path")]),
            ),
            (
                "LD_PRELOAD extra_env",
                HostCommandSpec::new(check_bin()).with_extra_env([("LD_PRELOAD", "/some/lib.so")]),
            ),
            (
                "LD_LIBRARY_PATH extra_env",
                HostCommandSpec::new(check_bin()).with_extra_env([("LD_LIBRARY_PATH", "/lib")]),
            ),
            (
                ".olean extra_env value",
                HostCommandSpec::new(check_bin()).with_extra_env([("CUSTOM_ARG", "bar.OLEAN")]),
            ),
            (
                ".olean in working_dir",
                HostCommandSpec::new(check_bin()).with_working_dir(&olean_path),
            ),
        ];

        for (label, spec) in bad_specs {
            let clock = ManualClock::new(10);
            let spec_clone = spec.clone();
            let backend = require_cgroup_backend(&clock, move |_| spec_clone.clone());
            let mut layer = krino_job::JobLayer::new(backend, clock);
            let session = layer.open_session().expect("session");
            let job = layer
                .submit_single(
                    krino_job::JobSpec::single(session, Versions::new(1, 1, 1)),
                    WorkerRoleConfig::Check(CheckRoleConfig::new()),
                    cgroup_budget(),
                    sample_digest(0x75),
                )
                .expect("submit");
            let _ = layer.poll_backend();
            assert_eq!(
                layer.terminal(job),
                Some(TerminalState::Failed(FailureReason::InvalidRoleDeclaration)),
                "case '{label}' must fail pre-launch with InvalidRoleDeclaration"
            );
            let rec = layer.backend().record(job).expect("rec");
            assert_eq!(
                rec.scratch_path, None,
                "case '{label}' must not create scratch or spawn a process"
            );
            assert_eq!(rec.scope_path, None);
            assert!(
                rec.teardown_note
                    .as_deref()
                    .is_some_and(|n| n.contains("clean check launch rejected")),
                "case '{label}' missing rejection note"
            );
            assert!(layer.shutdown().is_empty());
        }
        olean_dir.cleanup().expect("cleanup");
    }

    #[test]
    fn three_version_superseding_and_digest_binding_prevent_stale_commit() {
        for newer in [
            Versions::new(2, 1, 1),
            Versions::new(1, 2, 1),
            Versions::new(1, 1, 2),
        ] {
            let clock = ManualClock::new(10);
            let backend = require_cgroup_backend(&clock, |_| {
                HostCommandSpec::new(compile_bin())
                    .with_args(["--mode", "slow"])
                    .with_require_structured_report(true)
            });
            let mut coord = CheckingCoordinator::new(backend, clock.clone());
            let session = coord.open_session().expect("session");
            let initial = Versions::new(1, 1, 1);
            let digest = sample_digest(0x81);
            let parent = coord
                .submit_check_pipeline(session, initial, cgroup_budget(), digest)
                .expect("pipeline");
            let elab = coord
                .submit_stage(
                    parent,
                    CheckStage::Elaborate,
                    WorkerRoleConfig::Compile(CompileRoleConfig::document_default()),
                    initial,
                    cgroup_budget(),
                    digest,
                )
                .expect("elab");

            let mut ready = Vec::new();
            drain_until(&mut coord, Duration::from_secs(10), |c| {
                while let Some(chunk) = c.backend_mut().channel_mut().try_recv_data() {
                    ready.extend_from_slice(&chunk.bytes);
                }
                c.layer().machine().phase(elab) == Some(JobPhase::Running)
                    && String::from_utf8_lossy(&ready).contains("ready")
            });

            let count = coord.advance_versions(session, newer);
            assert!(count.requested >= 1);
            clock.advance_ns(300);
            coord.tick_clock();
            drain_until(&mut coord, Duration::from_secs(10), |c| {
                c.terminal(parent).is_some()
            });
            assert!(matches!(
                coord.terminal(parent),
                Some(TerminalState::Cancelled(CancelDetail {
                    reason: CancelReason::Superseded,
                    ..
                }))
            ));
            assert!(coord.committed_conclusions().is_empty());
            assert!(coord.shutdown().is_empty());
        }
    }

    #[test]
    fn per_job_private_scratch_cleaned_on_all_four_terminals_shutdown_and_honest_on_chmod() {
        let clock = ManualClock::new(10);
        let backend = require_cgroup_backend(&clock, |req| match req.versions.source {
            1 => HostCommandSpec::new(run_bin())
                .with_args(["--mode", "ok"])
                .with_require_structured_report(true),
            2 => HostCommandSpec::new(compile_bin())
                .with_args(["--mode", "crash"])
                .with_require_structured_report(true),
            3 => HostCommandSpec::new("/bin/sh")
                .with_args([
                    "-c".to_owned(),
                    r#"trap "" TERM; exec "$@""#.to_owned(),
                    "krino-trap".to_owned(),
                    run_bin().to_string_lossy().into_owned(),
                    "--mode".to_owned(),
                    "spin".to_owned(),
                ])
                .with_forward_budget_args(false),
            4 => HostCommandSpec::new(run_bin()).with_args(["--mode", "oom"]),
            5 => HostCommandSpec::new(run_bin()).with_args(["--mode", "spin"]),
            _ => HostCommandSpec::new(compile_bin())
                .with_args(["--mode", "chmod-scratch"])
                .with_require_structured_report(true),
        });
        let mut coord = CheckingCoordinator::new(backend, clock.clone());
        let session = coord.open_session().expect("session");
        let budget = cgroup_budget();

        // 1. Completed
        let j_ok = coord
            .submit_run(session, Versions::new(1, 0, 0), budget, sample_digest(1))
            .expect("ok");
        drain_until(&mut coord, Duration::from_secs(10), |c| {
            c.terminal(j_ok).is_some()
        });
        assert!(matches!(
            coord.terminal(j_ok),
            Some(TerminalState::Completed(_))
        ));

        // 2. Failed (crash)
        let j_fail = coord
            .submit_compile(
                session,
                Versions::new(2, 0, 0),
                CompileRoleConfig::document_default(),
                budget,
                sample_digest(2),
            )
            .expect("fail");
        drain_until(&mut coord, Duration::from_secs(10), |c| {
            c.terminal(j_fail).is_some()
        });
        assert_eq!(
            coord.terminal(j_fail),
            Some(TerminalState::Failed(FailureReason::WorkerCrash))
        );

        // 3. Cancelled (forced kill)
        let j_cancel = coord
            .submit_run(session, Versions::new(3, 0, 0), budget, sample_digest(3))
            .expect("cancel");
        let mut cancel_ready = Vec::new();
        drain_until(&mut coord, Duration::from_secs(10), |c| {
            while let Some(ch) = c.backend_mut().channel_mut().try_recv_data() {
                if ch.job == j_cancel {
                    cancel_ready.extend_from_slice(&ch.bytes);
                }
            }
            c.layer().machine().phase(j_cancel) == Some(JobPhase::Running)
                && String::from_utf8_lossy(&cancel_ready).contains("ready")
        });
        assert_eq!(
            coord.cancel(j_cancel, CancelReason::UserStop),
            CancelAck::Requested
        );
        clock.advance_ns(300);
        coord.tick_clock();
        drain_until(&mut coord, Duration::from_secs(10), |c| {
            c.terminal(j_cancel).is_some()
        });
        assert!(matches!(
            coord.terminal(j_cancel),
            Some(TerminalState::Cancelled(CancelDetail { forced: true, .. }))
        ));

        // 4. ResourceExhausted (OOM)
        let oom_budget = JobBudget::new(1, 300).with_memory_limits(None, Some(48 * 1024 * 1024));
        let j_oom = coord
            .submit_run(
                session,
                Versions::new(4, 0, 0),
                oom_budget,
                sample_digest(4),
            )
            .expect("oom");
        drain_until(&mut coord, Duration::from_secs(10), |c| {
            c.terminal(j_oom).is_some()
        });
        assert_eq!(
            coord.terminal(j_oom),
            Some(TerminalState::ResourceExhausted(ExhaustionDetail {
                kind: BudgetKind::Memory,
                forced: true,
            }))
        );

        for id in [j_ok, j_fail, j_cancel, j_oom] {
            let rec = coord.backend().record(id).expect("rec");
            assert_eq!(rec.scratch_cleanup, ScratchCleanup::Cleaned);
            let p = rec.scratch_path.as_deref().expect("scratch path");
            assert!(
                !Path::new(p).exists(),
                "scratch '{p}' must be deleted after terminal state"
            );
        }

        // 5. Honest CleanupFailed when worker chmods a scratch subdirectory to 0o500.
        let j_chmod = coord
            .submit_compile(
                session,
                Versions::new(6, 0, 0),
                CompileRoleConfig::document_default(),
                budget,
                sample_digest(6),
            )
            .expect("chmod");
        drain_until(&mut coord, Duration::from_secs(10), |c| {
            c.terminal(j_chmod).is_some()
        });
        let chmod_rec = coord.backend().record(j_chmod).expect("chmod rec");
        let failed_path = match &chmod_rec.scratch_cleanup {
            ScratchCleanup::CleanupFailed { path, error } => {
                assert!(!error.is_empty());
                path.clone()
            }
            other => panic!("expected CleanupFailed for 0o500 subdir, got {other:?}"),
        };
        assert!(
            chmod_rec
                .teardown_note
                .as_deref()
                .is_some_and(|n| n.contains("scratch cleanup failed"))
        );
        // Restore permissions so cleanup succeeds after assertion.
        let locked = Path::new(&failed_path).join("locked-subdir");
        if locked.exists() {
            fs::set_permissions(&locked, fs::Permissions::from_mode(0o700))
                .expect("restore subdir perms");
        }
        let _ = fs::remove_dir_all(&failed_path);

        // 6. Active job cleaned on shutdown().
        let j_shut = coord
            .submit_run(session, Versions::new(5, 0, 0), budget, sample_digest(5))
            .expect("shut");
        let mut shut_ready = Vec::new();
        drain_until(&mut coord, Duration::from_secs(10), |c| {
            while let Some(ch) = c.backend_mut().channel_mut().try_recv_data() {
                if ch.job == j_shut {
                    shut_ready.extend_from_slice(&ch.bytes);
                }
            }
            c.layer().machine().phase(j_shut) == Some(JobPhase::Running)
                && String::from_utf8_lossy(&shut_ready).contains("ready")
        });
        let shut_scratch = coord
            .backend()
            .record(j_shut)
            .and_then(|r| r.scratch_path.clone())
            .expect("shut scratch");
        assert!(Path::new(&shut_scratch).exists());

        assert!(coord.shutdown().is_empty());
        let shut_rec = coord.backend().record(j_shut).expect("shut rec");
        assert_eq!(shut_rec.scratch_cleanup, ScratchCleanup::Cleaned);
        assert!(!Path::new(&shut_scratch).exists());
    }
}
