//! Integration tests for [`CheckingCoordinator`], the three isolated OS
//! worker binaries (`krino-worker-compile`, `krino-worker-run`,
//! `krino-worker-check`), sideband `KRINO_REPORT_FILE` handoff, strict clean
//! check environments, version/digest binding, and per-job `0o700` scratch
//! lifecycle across all four terminal states.

#![forbid(unsafe_code)]

use krino_job::{
    BackendEvent, CancelAck, CancelReason, CheckRoleConfig, CheckStage, CheckingCoordinator,
    CompileRoleConfig, CompletedOutcome, CompletionKind, ControllableBackend, CoordinatorError,
    ExecutionMode, FinishReport, JobBackend, JobBudget, JobId, ManualClock, PresentationKind,
    SemanticError, SnapshotDigest, TerminalState, Versions, WorkerRole, WorkerRoleConfig,
};

fn sample_digest(tag: u8) -> SnapshotDigest {
    SnapshotDigest::new([tag; 32])
}

fn assert_presentation_invariants() {
    let all = [
        PresentationKind::CompileCompleted,
        PresentationKind::CompileError,
        PresentationKind::RunCompleted,
        PresentationKind::RunNonZeroExit,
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
    let distinct = [
        PresentationKind::CompileCompleted,
        PresentationKind::CompileError,
        PresentationKind::RunCompleted,
        PresentationKind::RunNonZeroExit,
        PresentationKind::CheckCompleted,
        PresentationKind::CheckRejected,
        PresentationKind::Failed,
    ];
    for i in 0..distinct.len() {
        for j in (i + 1)..distinct.len() {
            assert_ne!(distinct[i], distinct[j]);
            assert_ne!(distinct[i].label(), distinct[j].label());
        }
    }
}

/// Shared coordinator contract suite executed identically against both
/// [`ControllableBackend`] and Linux [`krino_job::HostBackend`].
fn run_shared_coordinator_contract<B, FDrive>(
    backend: B,
    clock: ManualClock,
    budget: JobBudget,
    mut drive_to_terminal: FDrive,
) where
    B: JobBackend,
    FDrive: FnMut(&mut CheckingCoordinator<B, ManualClock>, JobId, FinishReport),
{
    assert_presentation_invariants();

    let mut coord = CheckingCoordinator::new(backend, clock);
    let session = coord.open_session().expect("session");
    let v_ok = Versions::new(1, 1, 1);
    let v_rej = Versions::new(2, 1, 1);
    let v_comp_err = Versions::new(3, 1, 1);
    let v_run_nz = Versions::new(4, 1, 1);
    let digest = sample_digest(0x42);

    // 1. Out-of-order check_before_compile creates zero child jobs and zero commits.
    let parent_neg = coord
        .submit_check_pipeline(session, v_ok, budget, digest)
        .expect("pipeline neg");
    let err = coord
        .submit_stage(
            parent_neg,
            CheckStage::Check,
            WorkerRoleConfig::Check(CheckRoleConfig::new()),
            v_ok,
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
    assert_eq!(coord.layer().machine().children(parent_neg), Some(&[][..]));
    assert!(coord.committed_conclusions().is_empty());

    // Wrong role and version mismatch also rejected with zero child jobs.
    assert_eq!(
        coord.submit_stage(
            parent_neg,
            CheckStage::Elaborate,
            WorkerRoleConfig::Check(CheckRoleConfig::new()),
            v_ok,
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
            v_rej,
            budget,
            digest,
        ),
        Err(CoordinatorError::VersionMismatch {
            parent: parent_neg,
            expected: v_ok,
            actual: v_rej,
        })
    );
    assert_eq!(coord.layer().machine().children(parent_neg), Some(&[][..]));

    // Cancel before running -> Cancelled, zero commits.
    assert_eq!(
        coord.cancel(parent_neg, CancelReason::UserStop),
        CancelAck::Cancelled
    );
    assert_eq!(
        coord.presentation_for(parent_neg),
        Some(PresentationKind::Cancelled)
    );
    assert!(coord.committed_conclusions().is_empty());

    // 2. Full Elaborate -> Export -> Check -> try_commit path.
    let parent_ok = coord
        .submit_check_pipeline(session, v_ok, budget, digest)
        .expect("pipeline ok");
    let elab = coord
        .submit_stage(
            parent_ok,
            CheckStage::Elaborate,
            WorkerRoleConfig::Compile(CompileRoleConfig::document_default()),
            v_ok,
            budget,
            digest,
        )
        .expect("elaborate");
    assert_eq!(
        coord.submit_stage(
            parent_ok,
            CheckStage::Export,
            WorkerRoleConfig::Compile(CompileRoleConfig::document_default()),
            v_ok,
            budget,
            digest,
        ),
        Err(CoordinatorError::PreviousStageNotSucceeded {
            previous: CheckStage::Elaborate,
            requested: CheckStage::Export,
        })
    );
    drive_to_terminal(&mut coord, elab, FinishReport::CompletedOk);
    assert_eq!(
        coord.presentation_for(elab),
        Some(PresentationKind::CompileCompleted)
    );

    let export = coord
        .submit_stage(
            parent_ok,
            CheckStage::Export,
            WorkerRoleConfig::Compile(CompileRoleConfig::document_default()),
            v_ok,
            budget,
            digest,
        )
        .expect("export");
    drive_to_terminal(&mut coord, export, FinishReport::CompletedOk);

    let check = coord
        .submit_stage(
            parent_ok,
            CheckStage::Check,
            WorkerRoleConfig::Check(CheckRoleConfig::new()),
            v_ok,
            budget,
            digest,
        )
        .expect("check");
    drive_to_terminal(&mut coord, check, FinishReport::CompletedOk);

    let receipt = coord.try_commit(parent_ok).expect("commit receipt");
    assert_eq!(receipt.parent, parent_ok);
    assert_eq!(receipt.digest, digest);
    assert_eq!(receipt.execution_mode, ExecutionMode::HostSimulated);
    assert_eq!(receipt.presentation, PresentationKind::CheckCompleted);
    assert!(coord.is_committed(parent_ok));
    assert_eq!(coord.committed_conclusions(), &[parent_ok]);
    assert_eq!(
        coord.try_commit(parent_ok),
        Err(CoordinatorError::CommitRejected(parent_ok))
    );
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
        .submit_check_pipeline(session, v_rej, budget, digest)
        .expect("pipeline rej");
    let e2 = coord
        .submit_stage(
            parent_rej,
            CheckStage::Elaborate,
            WorkerRoleConfig::Compile(CompileRoleConfig::document_default()),
            v_rej,
            budget,
            digest,
        )
        .expect("e2");
    drive_to_terminal(&mut coord, e2, FinishReport::CompletedOk);
    let x2 = coord
        .submit_stage(
            parent_rej,
            CheckStage::Export,
            WorkerRoleConfig::Compile(CompileRoleConfig::document_default()),
            v_rej,
            budget,
            digest,
        )
        .expect("x2");
    drive_to_terminal(&mut coord, x2, FinishReport::CompletedOk);
    let c2 = coord
        .submit_stage(
            parent_rej,
            CheckStage::Check,
            WorkerRoleConfig::Check(CheckRoleConfig::new()),
            v_rej,
            budget,
            digest,
        )
        .expect("c2");
    drive_to_terminal(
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
        coord.try_commit(parent_rej),
        Err(CoordinatorError::StagesIncomplete(parent_rej))
    );
    assert_eq!(coord.committed_conclusions(), &[parent_ok]);

    // 4. Standalone Compile (ok / elaboration error) & Run (ok / non-zero exit) presentations.
    let comp_ok = coord
        .submit_compile(
            session,
            v_ok,
            CompileRoleConfig::document_default(),
            budget,
            digest,
        )
        .expect("compile ok");
    drive_to_terminal(&mut coord, comp_ok, FinishReport::CompletedOk);
    let comp_err = coord
        .submit_compile(
            session,
            v_comp_err,
            CompileRoleConfig::document_default(),
            budget,
            digest,
        )
        .expect("compile err");
    drive_to_terminal(
        &mut coord,
        comp_err,
        FinishReport::SemanticError(SemanticError::ElaborationError),
    );
    let run_ok = coord
        .submit_run(session, v_ok, budget, digest)
        .expect("run ok");
    drive_to_terminal(&mut coord, run_ok, FinishReport::CompletedOk);
    let run_nz = coord
        .submit_run(session, v_run_nz, budget, digest)
        .expect("run nz");
    drive_to_terminal(
        &mut coord,
        run_nz,
        FinishReport::SemanticError(SemanticError::NonZeroExit(7)),
    );

    assert_eq!(
        coord.presentation_for(comp_ok),
        Some(PresentationKind::CompileCompleted)
    );
    assert_eq!(
        coord.presentation_for(comp_err),
        Some(PresentationKind::CompileError)
    );
    assert_eq!(
        coord.presentation_for(run_ok),
        Some(PresentationKind::RunCompleted)
    );
    assert_eq!(
        coord.presentation_for(run_nz),
        Some(PresentationKind::RunNonZeroExit)
    );
    for id in [comp_ok, comp_err, run_ok, run_nz] {
        assert_eq!(
            coord
                .metadata(id)
                .expect("meta")
                .manifest()
                .execution_mode(),
            ExecutionMode::HostSimulated
        );
    }
    assert!(coord.shutdown().is_empty());
}

#[test]
fn shared_coordinator_contract_passes_on_controllable_backend() {
    let clock = ManualClock::new(10);
    run_shared_coordinator_contract(
        ControllableBackend::new(),
        clock,
        JobBudget::new(1, 500),
        |coord, job, report| {
            coord.backend_mut().push_event(BackendEvent::Started(job));
            coord
                .backend_mut()
                .push_event(BackendEvent::Finished { job, report });
            let _ = coord.poll_backend();
        },
    );
}

#[test]
fn compile_cross_role_checker_rejected_presents_as_failed() {
    let clock = ManualClock::new(10);
    let mut coord = CheckingCoordinator::new(ControllableBackend::new(), clock);
    let session = coord.open_session().expect("session");
    let job = coord
        .submit_compile(
            session,
            Versions::new(1, 1, 1),
            CompileRoleConfig::document_default(),
            JobBudget::new(1, 500),
            sample_digest(0x43),
        )
        .expect("submit compile");
    coord.backend_mut().push_event(BackendEvent::Started(job));
    coord.backend_mut().push_event(BackendEvent::Finished {
        job,
        report: FinishReport::SemanticError(SemanticError::CheckerRejected),
    });
    let _ = coord.poll_backend();
    assert_eq!(coord.presentation_for(job), Some(PresentationKind::Failed));
    assert!(coord.shutdown().is_empty());
}

#[cfg(target_os = "linux")]
mod linux_three_workers {
    use std::collections::BTreeSet;
    use std::fs;
    use std::os::unix::fs::{PermissionsExt, symlink};
    use std::path::{Path, PathBuf};
    use std::process::Command;
    use std::sync::atomic::{AtomicUsize, Ordering};
    use std::sync::{Arc, Mutex};
    use std::time::{Duration, Instant};

    use krino_job::{
        BackendJobRequest, BudgetKind, CancelDetail, CgroupPolicy, ExhaustionDetail, FailureReason,
        FinalReportKind, HandoffDir, HostBackend, HostBackendConfig, HostCommandSpec, JobClock,
        JobPhase, OutputLimits, ScratchCleanup, SessionPort, StreamLimit, TeardownScope,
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

    #[test]
    fn shared_coordinator_contract_passes_on_host_backend() {
        let mut handoff = HandoffDir::new("shared-host").expect("handoff");
        let h_root = handoff.path().to_path_buf();
        let export_rel = "shared.export".to_owned();
        let export_full = h_root.join(&export_rel);
        let digest = sample_digest(0x42);
        let d_hex = format_digest_hex(digest);

        let clock = ManualClock::new(10);
        let h_clone = h_root.clone();
        let e_full = export_full.clone();
        let e_rel = export_rel.clone();
        let backend = require_cgroup_backend(&clock, move |req| match req.role.role() {
            WorkerRole::Compile => {
                if req.versions.source == 3 {
                    HostCommandSpec::new(compile_bin())
                        .with_args(["--mode", "elaboration-error"])
                        .with_require_structured_report(true)
                } else {
                    HostCommandSpec::new(compile_bin())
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
                        .with_handoff_root(&h_clone)
                }
            }
            WorkerRole::Run => {
                if req.versions.source == 4 {
                    HostCommandSpec::new(run_bin()).with_args([
                        "--mode",
                        "non-zero",
                        "--exit-code",
                        "7",
                    ])
                } else {
                    HostCommandSpec::new(run_bin())
                        .with_args(["--mode", "ok"])
                        .with_require_structured_report(true)
                }
            }
            WorkerRole::Check => {
                let script = if req.versions.source == 2 {
                    "exit0-reject"
                } else {
                    "accept"
                };
                HostCommandSpec::new(check_bin())
                    .with_args([
                        "--export-in",
                        &e_full.to_string_lossy(),
                        "--script",
                        script,
                        "--assert-no-systemd-env",
                    ])
                    .with_require_structured_report(true)
            }
        });

        run_shared_coordinator_contract(backend, clock, cgroup_budget(), |coord, job, _| {
            drain_until(coord, Duration::from_secs(10), |c| {
                c.terminal(job).is_some()
            });
        });
        handoff.cleanup().expect("handoff cleanup");
    }

    fn run_pipeline_with_check_script(
        script: &str,
        require_structured_on_check_spec: bool,
        expected_parent_terminal: TerminalState,
        expected_parent_presentation: PresentationKind,
        expected_err_substr: Option<&str>,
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
                    "--assert-no-systemd-env",
                ])
                .with_require_structured_report(require_structured_on_check_spec),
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

        if let Some(substr) = expected_err_substr {
            let err = coord
                .backend()
                .record(check)
                .and_then(|r| r.handoff_report.as_ref())
                .and_then(|h| h.protocol_error.as_deref())
                .unwrap_or("");
            assert!(
                err.contains(substr),
                "script '{script}' expected protocol_error containing '{substr}', got '{err}'"
            );
        }

        if expect_commit {
            let receipt = coord.try_commit(parent).expect("commit");
            assert_eq!(receipt.digest, exp_digest);
            assert_eq!(receipt.presentation, PresentationKind::CheckCompleted);
            assert_eq!(coord.committed_conclusions(), &[parent]);
        } else {
            assert!(
                coord.try_commit(parent).is_err(),
                "script '{script}' must never commit"
            );
            assert!(
                coord.committed_conclusions().is_empty(),
                "script '{script}' committed unexpectedly"
            );
        }

        assert_eq!(
            coord.presentation_for(parent),
            Some(expected_parent_presentation),
            "unexpected parent presentation for script '{script}'"
        );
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
    fn host_three_distinct_os_workers_handoff_and_default_check_cwd() {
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
            // Intentionally omit working_dir to verify Check defaults to its own scratch_dir.
            WorkerRole::Check => HostCommandSpec::new(check_bin())
                .with_args([
                    "--export-in",
                    &e_full.to_string_lossy(),
                    "--script",
                    "accept",
                    "--assert-no-systemd-env",
                ])
                .with_require_structured_report(true),
        });

        let mut coord = CheckingCoordinator::new(backend, clock);
        let session = coord.open_session().expect("session");
        let versions = Versions::new(1, 2, 3);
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
        assert!(!Path::new(export_scratch).exists());
        assert!(export_full.exists());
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
        let chk_stdout = check_rec
            .stdout_snapshot
            .as_ref()
            .expect("check stdout")
            .render_with_marker();
        let chk_cwd = parse_kv_from_stdout(&chk_stdout, "CWD").expect("CWD line");
        let chk_scratch = check_rec.scratch_path.as_deref().expect("check scratch");
        assert_eq!(
            chk_cwd, chk_scratch,
            "Check worker with working_dir=None must default to its private scratch_dir"
        );
        let chk_report = check_rec.handoff_report.as_ref().expect("check report");
        assert_eq!(chk_report.final_kind, Some(FinalReportKind::CheckAccepted));
        assert_eq!(chk_report.digest, Some(digest));

        let receipt = coord.try_commit(parent).expect("commit");
        assert_eq!(receipt.digest, digest);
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
    fn check_worker_sideband_verdicts_role_whitelists_and_protocol_violations_never_commit() {
        run_pipeline_with_check_script(
            "accept",
            true,
            TerminalState::Completed(CompletedOutcome::Succeeded(CompletionKind::CheckCommitted)),
            PresentationKind::CheckCompleted,
            None,
            true,
        );
        for rej_script in ["reject", "exit0-reject"] {
            run_pipeline_with_check_script(
                rej_script,
                true,
                TerminalState::Completed(CompletedOutcome::SemanticError(
                    SemanticError::CheckerRejected,
                )),
                PresentationKind::CheckRejected,
                None,
                false,
            );
        }
        for (proto_script, err_substr) in [
            ("missing-report", "missing required"),
            ("malformed-report", "unknown final tag"),
            ("oversized-report", "exceeds maximum"),
            ("unterminated-line", "unterminated"),
            ("fifo-report", "not a regular file"),
            ("bad-digest", "digest mismatch"),
            ("final-ok", "not permitted"),
            ("stage-elaboration", "not permitted"),
        ] {
            run_pipeline_with_check_script(
                proto_script,
                true,
                TerminalState::Failed(FailureReason::ProtocolError),
                PresentationKind::Failed,
                Some(err_substr),
                false,
            );
        }
        // Check role unconditionally requires structured report even if resolver leaves flag false.
        run_pipeline_with_check_script(
            "missing-report",
            false,
            TerminalState::Failed(FailureReason::ProtocolError),
            PresentationKind::Failed,
            Some("missing required"),
            false,
        );
        run_pipeline_with_check_script(
            "crash",
            true,
            TerminalState::Failed(FailureReason::WorkerCrash),
            PresentationKind::Failed,
            None,
            false,
        );

        // Compile role forging `final check_accepted` or disallowed `stage check_rejected`
        // must fail with ProtocolError and Failed presentation (never CheckRejected).
        for (mode, err_substr) in [
            ("check-accepted-forgery", "not permitted"),
            ("stage-check-rejected", "not permitted"),
        ] {
            let digest = sample_digest(0x56);
            let d_hex = format_digest_hex(digest);
            let mode_owned = mode.to_owned();
            let clock = ManualClock::new(10);
            let backend = require_cgroup_backend(&clock, move |_| {
                HostCommandSpec::new(compile_bin())
                    .with_args(["--mode", &mode_owned, "--digest", &d_hex])
                    .with_require_structured_report(true)
            });
            let mut coord = CheckingCoordinator::new(backend, clock);
            let session = coord.open_session().expect("session");
            let versions = Versions::new(1, 1, 1);
            let parent = coord
                .submit_check_pipeline(session, versions, cgroup_budget(), digest)
                .expect("pipeline");
            let elab = coord
                .submit_stage(
                    parent,
                    CheckStage::Elaborate,
                    WorkerRoleConfig::Compile(CompileRoleConfig::document_default()),
                    versions,
                    cgroup_budget(),
                    digest,
                )
                .expect("elab");
            drain_until(&mut coord, Duration::from_secs(10), |c| {
                c.terminal(parent).is_some()
            });
            assert_eq!(
                coord.terminal(elab),
                Some(TerminalState::Failed(FailureReason::ProtocolError))
            );
            assert_eq!(coord.presentation_for(elab), Some(PresentationKind::Failed));
            assert_eq!(
                coord.presentation_for(parent),
                Some(PresentationKind::Failed)
            );
            let err = coord
                .backend()
                .record(elab)
                .and_then(|r| r.handoff_report.as_ref())
                .and_then(|h| h.protocol_error.as_deref())
                .unwrap_or("");
            assert!(
                err.contains(err_substr),
                "mode '{mode}' expected '{err_substr}' in '{err}'"
            );
            assert_eq!(
                coord.take_terminal(parent),
                Some(TerminalState::Failed(FailureReason::ProtocolError))
            );
            assert_eq!(coord.take_terminal(parent), None);
            assert!(coord.committed_conclusions().is_empty());
            assert!(coord.shutdown().is_empty());
        }

        // Run role writing `stage 1 semantic_error check_rejected` -> ProtocolError + Failed.
        let run_clock = ManualClock::new(10);
        let run_backend = require_cgroup_backend(&run_clock, |_| {
            HostCommandSpec::new(run_bin())
                .with_args(["--mode", "stage-check-rejected"])
                .with_require_structured_report(true)
        });
        let mut run_coord = CheckingCoordinator::new(run_backend, run_clock);
        let run_sess = run_coord.open_session().expect("session");
        let run_bad = run_coord
            .submit_run(
                run_sess,
                Versions::new(1, 1, 1),
                cgroup_budget(),
                sample_digest(0x57),
            )
            .expect("submit run");
        drain_until(&mut run_coord, Duration::from_secs(10), |c| {
            c.terminal(run_bad).is_some()
        });
        assert_eq!(
            run_coord.terminal(run_bad),
            Some(TerminalState::Failed(FailureReason::ProtocolError))
        );
        assert_eq!(
            run_coord.presentation_for(run_bad),
            Some(PresentationKind::Failed)
        );
        let run_err = run_coord
            .backend()
            .record(run_bad)
            .and_then(|r| r.handoff_report.as_ref())
            .and_then(|h| h.protocol_error.as_deref())
            .unwrap_or("");
        assert!(
            run_err.contains("not permitted"),
            "Run stage-check-rejected expected 'not permitted', got '{run_err}'"
        );
        assert!(run_coord.shutdown().is_empty());

        // Compile job without structured report exiting 1 presents as CompileError
        // (both standalone and when delegated by a checking pipeline parent).
        let nr_clock = ManualClock::new(10);
        let nr_backend = require_cgroup_backend(&nr_clock, |_| {
            HostCommandSpec::new(compile_bin()).with_args(["--mode", "no-report-exit1"])
        });
        let mut nr_coord = CheckingCoordinator::new(nr_backend, nr_clock);
        let nr_sess = nr_coord.open_session().expect("session");
        let nr_ver = Versions::new(1, 1, 1);
        let nr_dig = sample_digest(0x58);
        let standalone_comp = nr_coord
            .submit_compile(
                nr_sess,
                nr_ver,
                CompileRoleConfig::document_default(),
                cgroup_budget(),
                nr_dig,
            )
            .expect("standalone compile");
        drain_until(&mut nr_coord, Duration::from_secs(10), |c| {
            c.terminal(standalone_comp).is_some()
        });
        assert_eq!(
            nr_coord.terminal(standalone_comp),
            Some(TerminalState::Completed(CompletedOutcome::SemanticError(
                SemanticError::NonZeroExit(1)
            )))
        );
        assert_eq!(
            nr_coord.presentation_for(standalone_comp),
            Some(PresentationKind::CompileError)
        );

        let nr_parent = nr_coord
            .submit_check_pipeline(nr_sess, nr_ver, cgroup_budget(), nr_dig)
            .expect("nr pipeline");
        let nr_elab = nr_coord
            .submit_stage(
                nr_parent,
                CheckStage::Elaborate,
                WorkerRoleConfig::Compile(CompileRoleConfig::document_default()),
                nr_ver,
                cgroup_budget(),
                nr_dig,
            )
            .expect("nr elab");
        drain_until(&mut nr_coord, Duration::from_secs(10), |c| {
            c.terminal(nr_parent).is_some()
        });
        assert_eq!(
            nr_coord.terminal(nr_elab),
            Some(TerminalState::Completed(CompletedOutcome::SemanticError(
                SemanticError::NonZeroExit(1)
            )))
        );
        assert_eq!(
            nr_coord.terminal(nr_parent),
            Some(TerminalState::Completed(CompletedOutcome::SemanticError(
                SemanticError::NonZeroExit(1)
            )))
        );
        assert_eq!(
            nr_coord.presentation_for(nr_elab),
            Some(PresentationKind::CompileError)
        );
        assert_eq!(
            nr_coord.presentation_for(nr_parent),
            Some(PresentationKind::CompileError)
        );
        assert!(nr_coord.committed_conclusions().is_empty());
        assert!(nr_coord.shutdown().is_empty());

        // Signaled worker after writing only a `stage` line yields WorkerCrash (not ProtocolError).
        let crash_clock = ManualClock::new(10);
        let crash_backend = require_cgroup_backend(&crash_clock, |_| {
            HostCommandSpec::new(compile_bin())
                .with_args(["--mode", "stage-then-crash"])
                .with_require_structured_report(true)
        });
        let mut crash_coord = CheckingCoordinator::new(crash_backend, crash_clock);
        let crash_sess = crash_coord.open_session().expect("session");
        let crash_job = crash_coord
            .submit_compile_stages(
                crash_sess,
                Versions::new(1, 1, 1),
                2,
                CompileRoleConfig::document_default(),
                cgroup_budget(),
                sample_digest(0x59),
            )
            .expect("submit stage-then-crash");
        drain_until(&mut crash_coord, Duration::from_secs(10), |c| {
            c.terminal(crash_job).is_some()
        });
        assert_eq!(
            crash_coord.terminal(crash_job),
            Some(TerminalState::Failed(FailureReason::WorkerCrash))
        );
        assert!(crash_coord.shutdown().is_empty());
    }

    #[test]
    fn tampered_export_artifact_after_export_fails_protocol_and_never_commits() {
        let mut handoff = HandoffDir::new("tamper").expect("handoff");
        let h_root = handoff.path().to_path_buf();
        let export_rel = "tampered.export".to_owned();
        let export_full = h_root.join(&export_rel);
        let orig_digest = sample_digest(0x31);
        let orig_hex = format_digest_hex(orig_digest);
        let tampered_hex = format_digest_hex(sample_digest(0x99));

        let clock = ManualClock::new(10);
        let h_clone = h_root.clone();
        let e_full = export_full.clone();
        let e_rel = export_rel.clone();
        let d_hex = orig_hex.clone();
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
                .with_handoff_root(&h_clone),
            WorkerRole::Check => HostCommandSpec::new(check_bin())
                .with_args([
                    "--export-in",
                    &e_full.to_string_lossy(),
                    "--script",
                    "accept",
                    "--assert-no-systemd-env",
                ])
                .with_require_structured_report(true),
            WorkerRole::Run => HostCommandSpec::new(run_bin()),
        });

        let mut coord = CheckingCoordinator::new(backend, clock);
        let session = coord.open_session().expect("session");
        let versions = Versions::new(1, 1, 1);
        let budget = cgroup_budget();
        let parent = coord
            .submit_check_pipeline(session, versions, budget, orig_digest)
            .expect("pipeline");

        let elab = coord
            .submit_stage(
                parent,
                CheckStage::Elaborate,
                WorkerRoleConfig::Compile(CompileRoleConfig::document_default()),
                versions,
                budget,
                orig_digest,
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
                orig_digest,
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

        // Tamper with the exported file on disk between Export and Check.
        fs::write(
            &export_full,
            format!("test-digest={tampered_hex}\ntampered-proof-payload\n"),
        )
        .expect("tamper export file");

        let check = coord
            .submit_stage(
                parent,
                CheckStage::Check,
                WorkerRoleConfig::Check(CheckRoleConfig::new()),
                versions,
                budget,
                orig_digest,
            )
            .expect("check");
        drain_until(&mut coord, Duration::from_secs(10), |c| {
            c.terminal(parent).is_some()
        });
        assert_eq!(
            coord.terminal(check),
            Some(TerminalState::Failed(FailureReason::ProtocolError))
        );
        let tamper_err = coord
            .backend()
            .record(check)
            .and_then(|r| r.handoff_report.as_ref())
            .and_then(|h| h.protocol_error.as_deref())
            .unwrap_or("");
        assert!(
            tamper_err.contains("digest mismatch"),
            "tampered export expected 'digest mismatch', got '{tamper_err}'"
        );
        assert_eq!(
            coord.take_terminal(parent),
            Some(TerminalState::Failed(FailureReason::ProtocolError))
        );
        assert_eq!(coord.take_terminal(parent), None);
        assert!(coord.try_commit(parent).is_err());
        assert!(coord.committed_conclusions().is_empty());
        assert!(coord.shutdown().is_empty());
        handoff.cleanup().expect("cleanup");
    }

    #[test]
    fn export_artifact_missing_symlink_and_oversized_fail_protocol_before_check() {
        for (mode, expected_err) in [
            ("missing-export", "inaccessible"),
            ("symlink-export", "traverses a symlink"),
            ("oversized-export", "exceeds limit"),
        ] {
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
            let exp_err = coord
                .backend()
                .record(export)
                .and_then(|r| r.handoff_report.as_ref())
                .and_then(|h| h.protocol_error.as_deref())
                .unwrap_or("");
            assert!(
                exp_err.contains(expected_err),
                "mode '{mode}' expected '{expected_err}' in '{exp_err}'"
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
                PresentationKind::CompileError,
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
                .env("LEAN_SYSROOT", "/poisoned/sysroot")
                .env("LD_PRELOAD", "/poisoned/lib.so")
                .env("LD_LIBRARY_PATH", "/poisoned/lib")
                .env("LD_AUDIT", "/poisoned/audit.so")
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

        assert_eq!(std::env::var("LEAN_PATH").as_deref(), Ok("/poisoned/olean"));
        assert_eq!(
            std::env::var("LEAN_SYSROOT").as_deref(),
            Ok("/poisoned/sysroot")
        );
        assert_eq!(
            std::env::var("LD_PRELOAD").as_deref(),
            Ok("/poisoned/lib.so")
        );
        assert_eq!(
            std::env::var("LD_LIBRARY_PATH").as_deref(),
            Ok("/poisoned/lib")
        );
        assert_eq!(
            std::env::var("LD_AUDIT").as_deref(),
            Ok("/poisoned/audit.so")
        );

        let mut handoff = HandoffDir::new("clean-env").expect("handoff");
        let digest = sample_digest(0x71);
        let digest_hex = format_digest_hex(digest);
        let export_file = handoff.path().join("sealed.export");
        fs::write(
            &export_file,
            format!("test-digest={digest_hex}\nsealed-proof-bytes\n"),
        )
        .expect("write export");

        for policy in [
            CgroupPolicy::RequireSystemdUserScope,
            CgroupPolicy::ForceFallbackNoCgroup,
        ] {
            let layer_clock = ManualClock::new(10);
            let e2 = export_file.clone();
            let b2 = HostBackend::new(
                layer_clock.fork(),
                HostBackendConfig::new(policy, default_limits()),
                move |_| {
                    // Omit working_dir to also prove default cwd is private scratch_dir.
                    HostCommandSpec::new(check_bin())
                        .with_args([
                            "--export-in",
                            &e2.to_string_lossy(),
                            "--script",
                            "accept",
                            "--assert-no-systemd-env",
                            "--dump-env",
                        ])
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
            let rec = layer.backend().record(chk).expect("check rec");
            let stdout = rec
                .stdout_snapshot
                .as_ref()
                .expect("stdout")
                .render_with_marker();
            for forbidden in [
                "ENV:LEAN_PATH=",
                "ENV:LEAN_SYSROOT=",
                "ENV:LD_PRELOAD=",
                "ENV:LD_LIBRARY_PATH=",
                "ENV:LD_AUDIT=",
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
            assert_eq!(
                parse_kv_from_stdout(&stdout, "CWD").as_deref(),
                rec.scratch_path.as_deref(),
                "default check cwd must be private scratch_dir under {policy:?}"
            );
            assert!(layer.shutdown().is_empty());
        }
        handoff.cleanup().expect("cleanup");
    }

    #[test]
    fn clean_check_prelaunch_rejects_plugins_olean_prefixes_and_deep_dirs_without_spawning() {
        let mut olean_dir = HandoffDir::new("olean-cwd").expect("olean dir");
        let evil_olean = olean_dir.path().join("Fake.olean");
        fs::write(&evil_olean, b"not-allowed").expect("write olean");
        let olean_path = olean_dir.path().to_path_buf();

        let mut deep_dir = HandoffDir::new("deep-cwd").expect("deep dir");
        let nested = deep_dir.path().join("a/b/c/d/e/f");
        fs::create_dir_all(&nested).expect("nested dirs");
        let deep_path = deep_dir.path().to_path_buf();

        let mut sym_dir_cwd = HandoffDir::new("symdir-cwd").expect("symdir");
        symlink(&olean_path, sym_dir_cwd.path().join("ext")).expect("symlink external dir");

        let mut sym_file_cwd = HandoffDir::new("symfile-cwd").expect("symfile");
        symlink(&evil_olean, sym_file_cwd.path().join("benign.txt")).expect("symlink file");

        let mut crowded_dir = HandoffDir::new("crowded-cwd").expect("crowded");
        for i in 0..1030usize {
            fs::write(crowded_dir.path().join(format!("f-{i}.txt")), b"").expect("write file");
        }

        let mut clean_target_dir = HandoffDir::new("clean-target").expect("clean target");
        let mut root_link_holder = HandoffDir::new("root-link-holder").expect("root link holder");
        let root_link = root_link_holder.path().join("root-symlink");
        symlink(clean_target_dir.path(), &root_link).expect("create root symlink");
        let root_link_trailing_slash = PathBuf::from(format!("{}/", root_link.display()));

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
                "LEAN_SYSROOT extra_env",
                HostCommandSpec::new(check_bin())
                    .with_extra_env([("LEAN_SYSROOT", "/some/sysroot")]),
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
                "LD_AUDIT extra_env",
                HostCommandSpec::new(check_bin()).with_extra_env([("LD_AUDIT", "/audit.so")]),
            ),
            (
                ".olean extra_env value",
                HostCommandSpec::new(check_bin()).with_extra_env([("CUSTOM_ARG", "bar.OLEAN")]),
            ),
            (
                ".olean in working_dir",
                HostCommandSpec::new(check_bin()).with_working_dir(&olean_path),
            ),
            (
                "exceeded scan depth in working_dir",
                HostCommandSpec::new(check_bin()).with_working_dir(&deep_path),
            ),
            (
                "symlink to external olean dir in working_dir",
                HostCommandSpec::new(check_bin()).with_working_dir(sym_dir_cwd.path()),
            ),
            (
                "benign-named symlink to olean file in working_dir",
                HostCommandSpec::new(check_bin()).with_working_dir(sym_file_cwd.path()),
            ),
            (
                "exceeded entry count in working_dir",
                HostCommandSpec::new(check_bin()).with_working_dir(crowded_dir.path()),
            ),
            (
                "working_dir itself is a symlink",
                HostCommandSpec::new(check_bin()).with_working_dir(&root_link),
            ),
            (
                "working_dir symlink with trailing slash",
                HostCommandSpec::new(check_bin()).with_working_dir(&root_link_trailing_slash),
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
        deep_dir.cleanup().expect("cleanup");
        sym_dir_cwd.cleanup().expect("cleanup");
        sym_file_cwd.cleanup().expect("cleanup");
        crowded_dir.cleanup().expect("cleanup");
        root_link_holder.cleanup().expect("cleanup");
        clean_target_dir.cleanup().expect("cleanup");
    }

    #[test]
    fn direct_check_worker_self_check_covers_all_five_exit_codes() {
        let mut clean_dir = HandoffDir::new("direct-clean").expect("clean dir");
        let mut olean_dir = HandoffDir::new("direct-olean").expect("olean dir");
        fs::write(olean_dir.path().join("Hidden.olean"), b"x").expect("write olean");
        let mut sym_dir = HandoffDir::new("direct-sym").expect("sym dir");
        let target = clean_dir.path().join("plain.txt");
        fs::write(&target, b"ok").expect("write target");
        symlink(&target, sym_dir.path().join("link.txt")).expect("symlink");
        let mut deep_dir = HandoffDir::new("direct-deep").expect("deep dir");
        fs::create_dir_all(deep_dir.path().join("a/b/c/d/e/f")).expect("deep");

        let base_cmd = |cwd: &Path| {
            let mut c = Command::new(check_bin());
            c.env_clear().env("PATH", "/usr/bin:/bin").current_dir(cwd);
            c
        };

        // Exit 71: forbidden LEAN_PATH and LD_AUDIT.
        for (k, v) in [("LEAN_PATH", "/p"), ("LD_AUDIT", "/a.so")] {
            let st = base_cmd(clean_dir.path())
                .env(k, v)
                .status()
                .expect("spawn 71");
            assert_eq!(st.code(), Some(71), "expected exit 71 for {k}");
        }

        // Exit 72: --assert-no-systemd-env with XDG_RUNTIME_DIR.
        let st72 = base_cmd(clean_dir.path())
            .env("XDG_RUNTIME_DIR", "/run/user/1000")
            .arg("--assert-no-systemd-env")
            .status()
            .expect("spawn 72");
        assert_eq!(st72.code(), Some(72));

        // Exit 73: --plugin argument.
        let st73 = base_cmd(clean_dir.path())
            .args(["--plugin", "evil.so"])
            .status()
            .expect("spawn 73");
        assert_eq!(st73.code(), Some(73));

        // Exit 74: .olean file in current_dir.
        let st74 = base_cmd(olean_dir.path()).status().expect("spawn 74");
        assert_eq!(st74.code(), Some(74));

        // Exit 75: symlink in current_dir and depth overflow.
        let st75_sym = base_cmd(sym_dir.path()).status().expect("spawn 75 sym");
        assert_eq!(st75_sym.code(), Some(75));
        let st75_deep = base_cmd(deep_dir.path()).status().expect("spawn 75 deep");
        assert_eq!(st75_deep.code(), Some(75));

        clean_dir.cleanup().expect("cleanup");
        olean_dir.cleanup().expect("cleanup");
        sym_dir.cleanup().expect("cleanup");
        deep_dir.cleanup().expect("cleanup");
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

        // Check-stage digest binding: passing a different digest to CheckStage::Check
        // than the exported artifact's on-disk digest fails with ProtocolError ("digest mismatch").
        let mut handoff = HandoffDir::new("digest-bind").expect("handoff");
        let h_root = handoff.path().to_path_buf();
        let export_rel = "bound.export".to_owned();
        let export_full = h_root.join(&export_rel);
        let export_digest = sample_digest(0x82);
        let wrong_check_digest = sample_digest(0x83);
        let export_hex = format_digest_hex(export_digest);

        let clock = ManualClock::new(10);
        let h_clone = h_root.clone();
        let e_full = export_full.clone();
        let e_rel = export_rel.clone();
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
                    &export_hex,
                ])
                .with_require_structured_report(true)
                .with_handoff_root(&h_clone),
            WorkerRole::Check => HostCommandSpec::new(check_bin())
                .with_args([
                    "--export-in",
                    &e_full.to_string_lossy(),
                    "--script",
                    "accept",
                    "--assert-no-systemd-env",
                ])
                .with_require_structured_report(true),
            WorkerRole::Run => HostCommandSpec::new(run_bin()),
        });

        let mut coord = CheckingCoordinator::new(backend, clock);
        let session = coord.open_session().expect("session");
        let ver = Versions::new(1, 1, 1);
        let parent = coord
            .submit_check_pipeline(session, ver, cgroup_budget(), export_digest)
            .expect("pipeline");
        let elab = coord
            .submit_stage(
                parent,
                CheckStage::Elaborate,
                WorkerRoleConfig::Compile(CompileRoleConfig::document_default()),
                ver,
                cgroup_budget(),
                export_digest,
            )
            .expect("elab");
        drain_until(&mut coord, Duration::from_secs(10), |c| {
            c.terminal(elab).is_some()
        });
        let export = coord
            .submit_stage(
                parent,
                CheckStage::Export,
                WorkerRoleConfig::Compile(CompileRoleConfig::document_default()),
                ver,
                cgroup_budget(),
                export_digest,
            )
            .expect("export");
        drain_until(&mut coord, Duration::from_secs(10), |c| {
            c.terminal(export).is_some()
        });
        let check = coord
            .submit_stage(
                parent,
                CheckStage::Check,
                WorkerRoleConfig::Check(CheckRoleConfig::new()),
                ver,
                cgroup_budget(),
                wrong_check_digest,
            )
            .expect("check");
        drain_until(&mut coord, Duration::from_secs(10), |c| {
            c.terminal(parent).is_some()
        });
        assert_eq!(
            coord.terminal(check),
            Some(TerminalState::Failed(FailureReason::ProtocolError))
        );
        let err = coord
            .backend()
            .record(check)
            .and_then(|r| r.handoff_report.as_ref())
            .and_then(|h| h.protocol_error.as_deref())
            .unwrap_or("");
        assert!(
            err.contains("digest mismatch"),
            "expected 'digest mismatch', got '{err}'"
        );
        assert_eq!(
            coord.take_terminal(parent),
            Some(TerminalState::Failed(FailureReason::ProtocolError))
        );
        assert_eq!(coord.take_terminal(parent), None);
        assert!(coord.committed_conclusions().is_empty());
        assert!(coord.shutdown().is_empty());
        handoff.cleanup().expect("cleanup");
    }

    struct RestorePermsGuard {
        root: PathBuf,
        subdir: PathBuf,
    }

    impl Drop for RestorePermsGuard {
        fn drop(&mut self) {
            if self.subdir.exists() {
                let _ = fs::set_permissions(&self.subdir, fs::Permissions::from_mode(0o700));
            }
            let _ = fs::remove_dir_all(&self.root);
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
        let _restore_guard = RestorePermsGuard {
            root: PathBuf::from(&failed_path),
            subdir: Path::new(&failed_path).join("locked-subdir"),
        };
        assert!(
            chmod_rec
                .teardown_note
                .as_deref()
                .is_some_and(|n| n.contains("scratch cleanup failed"))
        );
        drop(_restore_guard);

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
