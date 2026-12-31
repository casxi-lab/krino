//! Shared backend contract tests, two-tier compile execution-right tests, and
//! check-role unrepresentability, manifest unforgeability, and external
//! declaration rejection tests.

#![forbid(unsafe_code)]

use krino_job::{
    BackendEvent, BudgetError, BudgetKind, CancelAck, CancelCount, CancelDetail, CancelReason,
    CheckRoleConfig, CompileRoleConfig, CompletedOutcome, CompletionKind, ControllableBackend,
    EventOutcome, ExecRight, ExecutionMode, ExhaustionDetail, FailureReason, FinishReport,
    JobBackend, JobBudget, JobClock, JobId, JobLayer, JobPhase, JobSpec, LayerSubmitError,
    ManualClock, RawRoleDeclaration, RoleDeclarationError, RoleManifest, RunRoleConfig,
    SessionPort, SnapshotDigest, StopCause, SubmitError, TerminalState, Versions, WorkerRole,
    WorkerRoleConfig, parse_role_declaration, validate_role_declaration,
};

fn default_budget() -> JobBudget {
    JobBudget::new(1, 250)
}

fn sample_digest(tag: u8) -> SnapshotDigest {
    SnapshotDigest::new([tag; 32])
}

fn drain_until<B, P>(layer: &mut JobLayer<B, ManualClock>, max_rounds: usize, mut predicate: P)
where
    B: JobBackend,
    P: FnMut(&JobLayer<B, ManualClock>) -> bool,
{
    for _ in 0..max_rounds {
        if predicate(layer) {
            return;
        }
        let _ = layer.poll_backend();
        if predicate(layer) {
            return;
        }
        let _ = layer.wait_one_event();
    }
    assert!(
        predicate(layer),
        "backend did not satisfy expected state within {max_rounds} rounds"
    );
}

fn assert_all_jobs_terminal<B: JobBackend>(layer: &JobLayer<B, ManualClock>) {
    for id in layer.machine().job_ids() {
        assert!(
            layer.machine().is_terminal(id),
            "job {id} was not terminal after shutdown"
        );
    }
}

/// Shared contract check verifying basic single-job completion and
/// `ExecutionMode::HostSimulated` metadata recording for any [`JobBackend`].
pub fn assert_basic_completion_and_host_simulated<B, F>(
    backend: B,
    clock: ManualClock,
    mut drive_completion: F,
) where
    B: JobBackend,
    F: FnMut(&mut B, JobId),
{
    let before_submit = clock.current_ns();
    let mut layer = JobLayer::new(backend, clock);
    let session = layer.open_session().expect("open session");
    let spec = JobSpec::single(session, Versions::new(1, 0, 0));
    let role = WorkerRoleConfig::Compile(CompileRoleConfig::document_default());
    let digest = sample_digest(0x11);

    let job = layer
        .submit_single(spec, role, default_budget(), digest)
        .expect("submit single job");

    let meta = layer.metadata(job).expect("metadata recorded");
    assert_eq!(
        meta.manifest().execution_mode(),
        ExecutionMode::HostSimulated
    );
    assert_eq!(meta.manifest().role(), WorkerRole::Compile);
    assert_eq!(meta.manifest().exec_right(), Some(ExecRight::None));
    assert!(!meta.manifest().may_submit_conclusion());
    assert_eq!(meta.snapshot_digest(), digest);
    assert_eq!(meta.submitted_at_ns(), before_submit);

    drive_completion(layer.backend_mut(), job);
    drain_until(&mut layer, 16, |l| l.terminal(job).is_some());

    let expected = TerminalState::Completed(CompletedOutcome::Succeeded(CompletionKind::Standard));
    assert_eq!(layer.terminal(job), Some(expected));
    assert_eq!(layer.take_terminal(job), Some(expected));
    assert_eq!(layer.take_terminal(job), None);

    assert!(layer.shutdown().is_empty());
    assert!(layer.is_shutdown());
    assert_all_jobs_terminal(&layer);
}

/// Shared contract check verifying queued cancel, cooperative running cancel,
/// and grace-period escalation to forced kill via an injected [`ManualClock`].
pub fn assert_cancel_lifecycle_contract<B, FStart, FFinish, FKill>(
    backend: B,
    clock: ManualClock,
    mut emit_started: FStart,
    mut emit_cancelled: FFinish,
    mut emit_forced_kill: FKill,
) -> JobLayer<B, ManualClock>
where
    B: JobBackend,
    FStart: FnMut(&mut B, JobId),
    FFinish: FnMut(&mut B, JobId),
    FKill: FnMut(&mut B, JobId),
{
    let mut layer = JobLayer::new(backend, clock.clone());
    let session = layer.open_session().expect("open session");
    let role = WorkerRoleConfig::Compile(CompileRoleConfig::document_default());

    let queued_job = layer
        .submit_single(
            JobSpec::single(session, Versions::new(1, 0, 0)),
            role,
            JobBudget::new(1, 200),
            sample_digest(1),
        )
        .expect("submit queued job");
    assert_eq!(
        layer.cancel(queued_job, CancelReason::UserStop),
        CancelAck::Cancelled
    );
    assert_eq!(
        layer.terminal(queued_job),
        Some(TerminalState::Cancelled(CancelDetail {
            reason: CancelReason::UserStop,
            forced: false,
            budget_note: None,
        }))
    );

    let coop_job = layer
        .submit_single(
            JobSpec::single(session, Versions::new(2, 0, 0)),
            role,
            JobBudget::new(1, 200),
            sample_digest(2),
        )
        .expect("submit cooperative job");
    emit_started(layer.backend_mut(), coop_job);
    drain_until(&mut layer, 16, |l| {
        l.machine().phase(coop_job) == Some(JobPhase::Running)
    });
    assert_eq!(
        layer.cancel(coop_job, CancelReason::UserStop),
        CancelAck::Requested
    );
    emit_cancelled(layer.backend_mut(), coop_job);
    drain_until(&mut layer, 16, |l| l.terminal(coop_job).is_some());
    assert_eq!(
        layer.terminal(coop_job),
        Some(TerminalState::Cancelled(CancelDetail {
            reason: CancelReason::UserStop,
            forced: false,
            budget_note: None,
        }))
    );

    let forced_job = layer
        .submit_single(
            JobSpec::single(session, Versions::new(3, 0, 0)),
            role,
            JobBudget::new(1, 200),
            sample_digest(3),
        )
        .expect("submit forced job");
    emit_started(layer.backend_mut(), forced_job);
    drain_until(&mut layer, 16, |l| {
        l.machine().phase(forced_job) == Some(JobPhase::Running)
    });
    assert_eq!(
        layer.cancel(forced_job, CancelReason::UserStop),
        CancelAck::Requested
    );
    clock.advance_ns(199);
    layer.tick_clock();
    assert_eq!(layer.terminal(forced_job), None);

    clock.advance_ns(1);
    layer.tick_clock();
    emit_forced_kill(layer.backend_mut(), forced_job);
    drain_until(&mut layer, 16, |l| l.terminal(forced_job).is_some());
    assert_eq!(
        layer.terminal(forced_job),
        Some(TerminalState::Cancelled(CancelDetail {
            reason: CancelReason::UserStop,
            forced: true,
            budget_note: None,
        }))
    );

    assert!(layer.shutdown().is_empty());
    assert!(layer.is_shutdown());
    assert_all_jobs_terminal(&layer);
    layer
}

/// Shared contract check verifying time-budget expiry and grace escalation via
/// an injected [`ManualClock`] for any [`JobBackend`].
pub fn assert_time_budget_contract<B, FStart, FKill>(
    backend: B,
    clock: ManualClock,
    mut emit_started: FStart,
    mut emit_forced_kill: FKill,
) -> (JobLayer<B, ManualClock>, JobId)
where
    B: JobBackend,
    FStart: FnMut(&mut B, JobId),
    FKill: FnMut(&mut B, JobId),
{
    let mut forked = clock.fork();
    let initial = forked.now_ns();

    let mut layer = JobLayer::new(backend, clock.clone());
    let session = layer.open_session().expect("open session");
    let budget = JobBudget::new(1, 250).with_time_limit_ns(Some(1_000));
    let job = layer
        .submit_single(
            JobSpec::single(session, Versions::new(1, 0, 0)),
            WorkerRoleConfig::Compile(CompileRoleConfig::document_default()),
            budget,
            sample_digest(0x22),
        )
        .expect("submit timed job");
    assert_eq!(layer.next_deadline_ns(), Some(initial + 1_000));

    emit_started(layer.backend_mut(), job);
    drain_until(&mut layer, 16, |l| {
        l.machine().phase(job) == Some(JobPhase::Running)
    });

    clock.advance_ns(999);
    layer.tick_clock();
    assert_eq!(layer.machine().phase(job), Some(JobPhase::Running));

    clock.advance_ns(1);
    assert_eq!(forked.now_ns(), initial + 1_000);
    layer.tick_clock();
    assert_eq!(
        layer.machine().phase(job),
        Some(JobPhase::Stopping {
            cause: StopCause::Budget(BudgetKind::Time),
            grace_expired: false,
        })
    );
    assert_eq!(layer.next_deadline_ns(), Some(initial + 1_250));

    clock.advance_ns(249);
    layer.tick_clock();
    assert_eq!(
        layer.machine().phase(job),
        Some(JobPhase::Stopping {
            cause: StopCause::Budget(BudgetKind::Time),
            grace_expired: false,
        })
    );

    clock.advance_ns(1);
    layer.tick_clock();
    assert_eq!(
        layer.machine().phase(job),
        Some(JobPhase::Stopping {
            cause: StopCause::Budget(BudgetKind::Time),
            grace_expired: true,
        })
    );
    assert_eq!(layer.next_deadline_ns(), None);

    emit_forced_kill(layer.backend_mut(), job);
    drain_until(&mut layer, 16, |l| l.terminal(job).is_some());
    assert_eq!(
        layer.terminal(job),
        Some(TerminalState::ResourceExhausted(ExhaustionDetail {
            kind: BudgetKind::Time,
            forced: true,
        }))
    );

    assert!(layer.shutdown().is_empty());
    assert!(layer.is_shutdown());
    assert_all_jobs_terminal(&layer);
    (layer, job)
}

/// Shared contract check verifying [`SessionPort::advance_versions`] and
/// [`SessionPort::cancel_session`] isolation across sessions for any [`JobBackend`].
pub fn assert_session_port_contract<B, FStart, FFinish>(
    backend: B,
    clock: ManualClock,
    mut emit_started: FStart,
    mut emit_completed: FFinish,
) -> (JobLayer<B, ManualClock>, [JobId; 5])
where
    B: JobBackend,
    FStart: FnMut(&mut B, JobId),
    FFinish: FnMut(&mut B, JobId),
{
    let mut layer = JobLayer::new(backend, clock);
    let session_a = layer.open_session().expect("session a");
    let session_b = layer.open_session().expect("session b");
    let role = WorkerRoleConfig::Run(RunRoleConfig::new());

    let a_v1_queued = layer
        .submit_single(
            JobSpec::single(session_a, Versions::new(1, 0, 0)),
            role,
            default_budget(),
            sample_digest(1),
        )
        .expect("a_v1_queued");
    let a_v1_running = layer
        .submit_single(
            JobSpec::single(session_a, Versions::new(1, 0, 0)),
            role,
            default_budget(),
            sample_digest(2),
        )
        .expect("a_v1_running");
    let a_v2_running = layer
        .submit_single(
            JobSpec::single(session_a, Versions::new(2, 0, 0)),
            role,
            default_budget(),
            sample_digest(3),
        )
        .expect("a_v2_running");
    let b_v1_queued = layer
        .submit_single(
            JobSpec::single(session_b, Versions::new(1, 0, 0)),
            role,
            default_budget(),
            sample_digest(4),
        )
        .expect("b_v1_queued");
    let b_v1_running = layer
        .submit_single(
            JobSpec::single(session_b, Versions::new(1, 0, 0)),
            role,
            default_budget(),
            sample_digest(5),
        )
        .expect("b_v1_running");

    emit_started(layer.backend_mut(), a_v1_running);
    emit_started(layer.backend_mut(), a_v2_running);
    emit_started(layer.backend_mut(), b_v1_running);
    drain_until(&mut layer, 16, |l| {
        l.machine().phase(a_v1_running) == Some(JobPhase::Running)
            && l.machine().phase(a_v2_running) == Some(JobPhase::Running)
            && l.machine().phase(b_v1_running) == Some(JobPhase::Running)
    });

    let superseded = layer.advance_versions(session_a, Versions::new(2, 0, 0));
    assert_eq!(
        superseded,
        CancelCount {
            queued: 1,
            requested: 1,
        }
    );
    assert_eq!(
        layer.terminal(a_v1_queued),
        Some(TerminalState::Cancelled(CancelDetail {
            reason: CancelReason::Superseded,
            forced: false,
            budget_note: None,
        }))
    );
    assert_eq!(layer.terminal(a_v2_running), None);
    assert_eq!(layer.terminal(b_v1_queued), None);
    assert_eq!(layer.terminal(b_v1_running), None);

    let closed = layer.cancel_session(session_a);
    assert_eq!(
        closed,
        CancelCount {
            queued: 0,
            requested: 1,
        }
    );
    assert_eq!(layer.terminal(b_v1_queued), None);
    assert_eq!(layer.terminal(b_v1_running), None);

    emit_started(layer.backend_mut(), b_v1_queued);
    emit_completed(layer.backend_mut(), b_v1_queued);
    emit_completed(layer.backend_mut(), b_v1_running);
    drain_until(&mut layer, 16, |l| {
        l.terminal(b_v1_queued).is_some() && l.terminal(b_v1_running).is_some()
    });
    assert_eq!(
        layer.terminal(b_v1_queued),
        Some(TerminalState::Completed(CompletedOutcome::Succeeded(
            CompletionKind::Standard,
        )))
    );
    assert_eq!(
        layer.terminal(b_v1_running),
        Some(TerminalState::Completed(CompletedOutcome::Succeeded(
            CompletionKind::Standard,
        )))
    );

    assert!(layer.shutdown().is_empty());
    assert!(layer.is_shutdown());
    assert_all_jobs_terminal(&layer);
    (
        layer,
        [
            a_v1_queued,
            a_v1_running,
            a_v2_running,
            b_v1_queued,
            b_v1_running,
        ],
    )
}

#[test]
fn contract_basic_completion_and_host_simulated() {
    let clock = ManualClock::new(50);
    assert_basic_completion_and_host_simulated(
        ControllableBackend::new(),
        clock,
        |backend, job| {
            assert_eq!(backend.submitted().len(), 1);
            assert_eq!(backend.submitted()[0].id, job);
            assert_eq!(backend.submitted()[0].stages, 1);
            backend.push_event(BackendEvent::Started(job));
            backend.push_event(BackendEvent::Finished {
                job,
                report: FinishReport::CompletedOk,
            });
        },
    );
}

#[test]
fn contract_cancel_queued_running_cooperative_and_forced_grace_expiry() {
    let layer = assert_cancel_lifecycle_contract(
        ControllableBackend::new(),
        ManualClock::new(10),
        |backend, job| backend.push_event(BackendEvent::Started(job)),
        |backend, job| {
            backend.push_event(BackendEvent::Finished {
                job,
                report: FinishReport::Cancelled,
            });
        },
        |backend, job| backend.push_event(BackendEvent::ForcedKill(job)),
    );

    assert_eq!(layer.backend().submitted().len(), 3);
    assert_eq!(layer.backend().stopped_queued().len(), 1);
    assert_eq!(layer.backend().cooperative_stops().len(), 2);
    assert_eq!(layer.backend().force_kills().len(), 1);
    assert_eq!(
        layer.backend().force_kills()[0],
        layer.backend().submitted()[2].id
    );
}

#[test]
fn contract_time_budget_expiry_and_forced_kill_via_manual_clock() {
    let (layer, job) = assert_time_budget_contract(
        ControllableBackend::new(),
        ManualClock::new(100),
        |backend, id| backend.push_event(BackendEvent::Started(id)),
        |backend, id| backend.push_event(BackendEvent::ForcedKill(id)),
    );

    assert_eq!(layer.backend().cooperative_stops(), &[job]);
    assert_eq!(layer.backend().force_kills(), &[job]);
}

#[test]
fn contract_session_port_cancel_and_advance_versions_isolation() {
    let (layer, [a_v1_queued, a_v1_running, a_v2_running, _, _]) = assert_session_port_contract(
        ControllableBackend::new(),
        ManualClock::new(0),
        |backend, id| backend.push_event(BackendEvent::Started(id)),
        |backend, id| {
            backend.push_event(BackendEvent::Finished {
                job: id,
                report: FinishReport::CompletedOk,
            });
        },
    );

    assert_eq!(layer.backend().stopped_queued(), &[a_v1_queued]);
    assert_eq!(
        layer.backend().cooperative_stops(),
        &[a_v1_running, a_v2_running]
    );
    assert!(layer.backend().is_shutdown());
}

#[test]
fn compile_document_default_static_needs_exec_right_short_circuits_without_launch() {
    let mut layer = JobLayer::new(ControllableBackend::new(), ManualClock::new(0));
    let session = layer.open_session().expect("open session");
    let role = WorkerRoleConfig::Compile(
        CompileRoleConfig::document_default().with_requires_exec_right(true),
    );
    assert!(role.needs_exec_right_before_start());

    let job = layer
        .submit_single(
            JobSpec::single(session, Versions::new(1, 0, 0)),
            role,
            default_budget(),
            sample_digest(0x33),
        )
        .expect("submit static needs_exec_right");

    assert!(layer.backend().submitted().is_empty());
    assert_eq!(
        layer.terminal(job),
        Some(TerminalState::Completed(CompletedOutcome::NeedsExecRight))
    );
    let manifest = layer.metadata(job).expect("metadata").manifest();
    assert_eq!(
        manifest,
        RoleManifest::from_config(&role, ExecutionMode::HostSimulated)
    );
    assert_eq!(manifest.role(), WorkerRole::Compile);
    assert_eq!(manifest.exec_right(), Some(ExecRight::None));
    assert!(!manifest.may_submit_conclusion());
    assert_eq!(manifest.execution_mode(), ExecutionMode::HostSimulated);
}

#[test]
fn compile_document_default_dynamic_needs_exec_right() {
    let mut layer = JobLayer::new(ControllableBackend::new(), ManualClock::new(0));
    let session = layer.open_session().expect("open session");
    let role = WorkerRoleConfig::Compile(CompileRoleConfig::document_default());
    assert!(!role.needs_exec_right_before_start());

    let job = layer
        .submit_single(
            JobSpec::single(session, Versions::new(1, 0, 0)),
            role,
            default_budget(),
            sample_digest(0x34),
        )
        .expect("submit dynamic needs_exec_right");

    assert_eq!(layer.backend().submitted().len(), 1);
    layer.backend_mut().push_event(BackendEvent::Started(job));
    layer.backend_mut().push_event(BackendEvent::Finished {
        job,
        report: FinishReport::NeedsExecRight,
    });
    assert_eq!(layer.poll_backend(), 2);
    assert_eq!(
        layer.terminal(job),
        Some(TerminalState::Completed(CompletedOutcome::NeedsExecRight))
    );
}

#[test]
fn compile_prior_cancel_wins_over_dynamic_needs_exec_right() {
    let mut layer = JobLayer::new(ControllableBackend::new(), ManualClock::new(0));
    let session = layer.open_session().expect("open session");
    let role = WorkerRoleConfig::Compile(CompileRoleConfig::document_default());

    let job = layer
        .submit_single(
            JobSpec::single(session, Versions::new(1, 0, 0)),
            role,
            default_budget(),
            sample_digest(0x35),
        )
        .expect("submit job");

    layer.backend_mut().push_event(BackendEvent::Started(job));
    assert_eq!(layer.poll_backend(), 1);
    assert_eq!(
        layer.cancel(job, CancelReason::UserStop),
        CancelAck::Requested
    );

    layer.backend_mut().push_event(BackendEvent::Finished {
        job,
        report: FinishReport::NeedsExecRight,
    });
    assert_eq!(layer.poll_backend(), 1);
    assert_eq!(
        layer.terminal(job),
        Some(TerminalState::Cancelled(CancelDetail {
            reason: CancelReason::UserStop,
            forced: false,
            budget_note: None,
        }))
    );
}

#[test]
fn compile_lake_workspace_satisfies_exec_right_and_succeeds() {
    let mut layer = JobLayer::new(ControllableBackend::new(), ManualClock::new(0));
    let session = layer.open_session().expect("open session");
    let role = WorkerRoleConfig::Compile(
        CompileRoleConfig::lake_workspace().with_requires_exec_right(true),
    );
    assert!(!role.needs_exec_right_before_start());

    let job = layer
        .submit_single(
            JobSpec::single(session, Versions::new(1, 0, 0)),
            role,
            default_budget(),
            sample_digest(0x36),
        )
        .expect("submit lake workspace job");

    assert_eq!(layer.backend().submitted().len(), 1);
    assert_eq!(
        layer.backend().submitted()[0].role.exec_right(),
        Some(ExecRight::Workspace)
    );

    layer.backend_mut().push_event(BackendEvent::Started(job));
    layer.backend_mut().push_event(BackendEvent::Finished {
        job,
        report: FinishReport::CompletedOk,
    });
    assert_eq!(layer.poll_backend(), 2);
    assert_eq!(
        layer.terminal(job),
        Some(TerminalState::Completed(CompletedOutcome::Succeeded(
            CompletionKind::Standard,
        )))
    );
}

#[test]
fn checking_parent_compile_child_needs_exec_right_static_and_dynamic() {
    let mut layer = JobLayer::new(ControllableBackend::new(), ManualClock::new(0));
    let session = layer.open_session().expect("open session");
    let versions = Versions::new(1, 0, 0);

    // Case A: static pre-start NeedsExecRight terminates checking parent with 0 launches.
    let parent_static = layer
        .submit_composite(
            JobSpec::check_parent(session, versions, 3),
            WorkerRole::Check,
            default_budget(),
            sample_digest(0x41),
        )
        .expect("submit checking parent");

    let child_static = layer
        .submit_single(
            JobSpec::single(session, versions).with_parent(parent_static),
            WorkerRoleConfig::Compile(
                CompileRoleConfig::document_default().with_requires_exec_right(true),
            ),
            default_budget(),
            sample_digest(0x42),
        )
        .expect("submit static child");

    assert!(layer.backend().submitted().is_empty());
    assert_eq!(
        layer.terminal(child_static),
        Some(TerminalState::Completed(CompletedOutcome::NeedsExecRight))
    );
    assert_eq!(
        layer.terminal(parent_static),
        Some(TerminalState::Completed(CompletedOutcome::NeedsExecRight))
    );
    assert!(layer.committed_conclusions().is_empty());
    assert_eq!(layer.commit_gate(parent_static), EventOutcome::Drop);
    assert_eq!(layer.machine().late_dropped(parent_static), Some(1));
    assert_eq!(
        layer.submit_single(
            JobSpec::single(session, versions).with_parent(parent_static),
            WorkerRoleConfig::Check(CheckRoleConfig::new()),
            default_budget(),
            sample_digest(0x43),
        ),
        Err(LayerSubmitError::Machine(SubmitError::ParentNotActive(
            parent_static,
        )))
    );

    // Case B: dynamic NeedsExecRight terminates checking parent with 0 conclusions.
    let parent_dyn = layer
        .submit_composite(
            JobSpec::check_parent(session, versions, 3),
            WorkerRole::Check,
            default_budget(),
            sample_digest(0x44),
        )
        .expect("submit dynamic checking parent");

    let child_dyn = layer
        .submit_single(
            JobSpec::single(session, versions).with_parent(parent_dyn),
            WorkerRoleConfig::Compile(CompileRoleConfig::document_default()),
            default_budget(),
            sample_digest(0x45),
        )
        .expect("submit dynamic child");

    assert_eq!(layer.backend().submitted().len(), 1);
    layer
        .backend_mut()
        .push_event(BackendEvent::Started(child_dyn));
    layer.backend_mut().push_event(BackendEvent::Finished {
        job: child_dyn,
        report: FinishReport::NeedsExecRight,
    });
    assert_eq!(layer.poll_backend(), 2);
    assert_eq!(
        layer.terminal(parent_dyn),
        Some(TerminalState::Completed(CompletedOutcome::NeedsExecRight))
    );
    assert!(layer.committed_conclusions().is_empty());

    // Case C: full 3-stage checking parent succeeds and commits once.
    let parent_ok = layer
        .submit_composite(
            JobSpec::check_parent(session, versions, 3),
            WorkerRole::Check,
            default_budget(),
            sample_digest(0x46),
        )
        .expect("submit succeeding checking parent");
    let stage_roles = [
        WorkerRoleConfig::Compile(CompileRoleConfig::document_default()),
        WorkerRoleConfig::Compile(CompileRoleConfig::document_default()),
        WorkerRoleConfig::Check(CheckRoleConfig::new()),
    ];
    for (idx, stage_role) in stage_roles.into_iter().enumerate() {
        let stage_job = layer
            .submit_single(
                JobSpec::single(session, versions).with_parent(parent_ok),
                stage_role,
                default_budget(),
                sample_digest(0x50 + idx as u8),
            )
            .expect("submit stage");
        layer
            .backend_mut()
            .push_event(BackendEvent::Started(stage_job));
        layer.backend_mut().push_event(BackendEvent::Finished {
            job: stage_job,
            report: FinishReport::CompletedOk,
        });
        assert_eq!(layer.poll_backend(), 2);
    }
    assert_eq!(layer.commit_gate(parent_ok), EventOutcome::Applied);
    assert_eq!(
        layer.terminal(parent_ok),
        Some(TerminalState::Completed(CompletedOutcome::Succeeded(
            CompletionKind::CheckCommitted,
        )))
    );
    assert_eq!(layer.committed_conclusions(), &[parent_ok]);
}

#[test]
fn role_declaration_parser_accepts_valid_compile_run_and_check() {
    let compile_default = parse_role_declaration("role = compile\n").expect("compile default");
    assert_eq!(
        compile_default,
        WorkerRoleConfig::Compile(CompileRoleConfig::document_default())
    );
    assert!(!compile_default.may_submit_conclusion());
    assert_eq!(compile_default.exec_right(), Some(ExecRight::None));

    let compile_lake = parse_role_declaration(
        "# Lake workspace build\n\nrole = compile\nexec_right = workspace\nrequires_exec_right = true\nmay_submit_conclusion = false\n",
    )
    .expect("compile workspace");
    assert_eq!(
        compile_lake,
        WorkerRoleConfig::Compile(
            CompileRoleConfig::lake_workspace().with_requires_exec_right(true),
        )
    );

    let run_cfg = parse_role_declaration("role = run\nexec_right = none\n").expect("run");
    assert_eq!(run_cfg, WorkerRoleConfig::Run(RunRoleConfig::new()));
    assert!(!run_cfg.may_submit_conclusion());
    assert_eq!(run_cfg.exec_right(), None);

    let check_cfg =
        parse_role_declaration("role = check\nmay_submit_conclusion = true\n").expect("check");
    assert_eq!(check_cfg, WorkerRoleConfig::Check(CheckRoleConfig::new()));
    assert!(check_cfg.may_submit_conclusion());
    assert_eq!(check_cfg.exec_right(), None);

    let check_explicit_none =
        parse_role_declaration("role = check\nexec_right = none\n").expect("check none");
    assert_eq!(
        check_explicit_none,
        WorkerRoleConfig::Check(CheckRoleConfig::new())
    );
}

#[test]
fn role_declaration_parser_rejects_forbidden_and_malformed_declarations() {
    assert_eq!(
        parse_role_declaration("role = check\nexec_right = workspace\n"),
        Err(RoleDeclarationError::CheckExecRightForbidden)
    );
    assert_eq!(
        parse_role_declaration("role = check\nrequires_exec_right = true\n"),
        Err(RoleDeclarationError::CheckExecRightForbidden)
    );
    assert_eq!(
        parse_role_declaration("role = check\nmay_submit_conclusion = false\n"),
        Err(RoleDeclarationError::CheckMustAllowConclusionSubmission)
    );
    assert_eq!(
        parse_role_declaration("role = compile\nmay_submit_conclusion = true\n"),
        Err(RoleDeclarationError::ForbiddenConclusionSubmission(
            WorkerRole::Compile,
        ))
    );
    assert_eq!(
        parse_role_declaration("role = run\nmay_submit_conclusion = true\n"),
        Err(RoleDeclarationError::ForbiddenConclusionSubmission(
            WorkerRole::Run,
        ))
    );
    assert_eq!(
        parse_role_declaration("role = run\nexec_right = workspace\n"),
        Err(RoleDeclarationError::RunExecRightUnsupported)
    );
    assert_eq!(
        parse_role_declaration("role = run\nrequires_exec_right = true\n"),
        Err(RoleDeclarationError::RunExecRightUnsupported)
    );
    assert_eq!(
        parse_role_declaration("role = supervisor\n"),
        Err(RoleDeclarationError::UnknownRole("supervisor".to_owned()))
    );
    assert_eq!(
        parse_role_declaration("role = compile\nexec_right = root\n"),
        Err(RoleDeclarationError::InvalidExecRight("root".to_owned()))
    );
    assert_eq!(
        parse_role_declaration("role = check\nexec_right = root\n"),
        Err(RoleDeclarationError::InvalidExecRight("root".to_owned()))
    );
    assert_eq!(
        parse_role_declaration("exec_right = none\n"),
        Err(RoleDeclarationError::MissingRole)
    );
    assert_eq!(
        parse_role_declaration("role = compile\nrole = compile\n"),
        Err(RoleDeclarationError::DuplicateField("role".to_owned()))
    );
    assert_eq!(
        parse_role_declaration("role = compile\nextra = 1\n"),
        Err(RoleDeclarationError::InvalidField("extra".to_owned()))
    );
    assert_eq!(
        parse_role_declaration("role = compile\nrequires_exec_right = maybe\n"),
        Err(RoleDeclarationError::InvalidBool {
            field: "requires_exec_right".to_owned(),
            value: "maybe".to_owned(),
        })
    );
    assert_eq!(
        parse_role_declaration("missing_equals_sign\n"),
        Err(RoleDeclarationError::MalformedLine(1))
    );
    assert_eq!(
        parse_role_declaration("role = compile\n= bad\n"),
        Err(RoleDeclarationError::MalformedLine(2))
    );

    let direct_raw = RawRoleDeclaration {
        role: "check".to_owned(),
        exec_right: Some("workspace".to_owned()),
        requires_exec_right: false,
        may_submit_conclusion: Some(true),
    };
    assert_eq!(
        validate_role_declaration(&direct_raw),
        Err(RoleDeclarationError::CheckExecRightForbidden)
    );
}

#[test]
fn submit_declared_rejects_check_exec_right_with_zero_jobs_and_zero_submits() {
    let mut layer = JobLayer::new(ControllableBackend::new(), ManualClock::new(0));
    let session = layer.open_session().expect("open session");
    let spec = JobSpec::single(session, Versions::new(1, 0, 0));

    let err = layer
        .submit_declared(
            spec,
            "role = check\nexec_right = workspace\n",
            default_budget(),
            sample_digest(0x61),
        )
        .expect_err("check role requesting exec_right must be rejected");
    assert_eq!(
        err,
        LayerSubmitError::Role(RoleDeclarationError::CheckExecRightForbidden)
    );
    assert!(layer.machine().job_ids().is_empty());
    assert!(layer.backend().submitted().is_empty());

    let valid_check = layer
        .submit_declared(
            spec,
            "role = check\n",
            default_budget(),
            sample_digest(0x62),
        )
        .expect("valid check role declaration");
    assert_eq!(layer.machine().job_ids(), vec![valid_check]);
    assert_eq!(layer.backend().submitted().len(), 1);
    let manifest = layer.metadata(valid_check).expect("metadata").manifest();
    assert_eq!(
        manifest,
        RoleManifest::from_config(
            &WorkerRoleConfig::Check(CheckRoleConfig::new()),
            ExecutionMode::HostSimulated,
        )
    );
    assert_eq!(manifest.role(), WorkerRole::Check);
    assert_eq!(manifest.exec_right(), None);
    assert!(manifest.may_submit_conclusion());
    assert_eq!(manifest.execution_mode(), ExecutionMode::HostSimulated);
}

#[test]
fn job_budget_validation_rejects_zero_parallelism_and_inverted_memory_bounds() {
    let mut layer = JobLayer::new(ControllableBackend::new(), ManualClock::new(0));
    let session = layer.open_session().expect("open session");
    let spec = JobSpec::single(session, Versions::new(1, 0, 0));
    let role = WorkerRoleConfig::Compile(CompileRoleConfig::document_default());

    assert_eq!(
        layer.submit_single(spec, role, JobBudget::new(0, 100), sample_digest(0x71)),
        Err(LayerSubmitError::Budget(BudgetError::ZeroParallelism))
    );
    assert!(layer.machine().job_ids().is_empty());
    assert!(layer.backend().submitted().is_empty());

    let inverted = JobBudget::new(1, 100).with_memory_limits(Some(2048), Some(1024));
    assert_eq!(
        layer.submit_single(spec, role, inverted, sample_digest(0x72)),
        Err(LayerSubmitError::Budget(
            BudgetError::SoftExceedsHardMemory {
                soft: 2048,
                hard: 1024,
            }
        ))
    );
    assert!(layer.machine().job_ids().is_empty());
    assert!(layer.backend().submitted().is_empty());

    let equal_bounds = JobBudget::new(2, 100)
        .with_memory_limits(Some(1024), Some(1024))
        .with_max_output_bytes(Some(4096))
        .with_max_heartbeats(Some(10));
    let job = layer
        .submit_single(spec, role, equal_bounds, sample_digest(0x73))
        .expect("equal soft/hard bounds are valid");
    assert_eq!(layer.backend().submitted().len(), 1);
    assert_eq!(
        layer.metadata(job).expect("metadata").budget(),
        equal_bounds
    );
}

#[test]
fn layer_rejects_mismatched_job_kinds_and_non_check_commit_gate_parents() {
    let clock = ManualClock::new(0);
    let mut layer = JobLayer::new(ControllableBackend::new(), clock.clone());
    let session = layer.open_session().expect("open session");
    let versions = Versions::new(1, 0, 0);
    let compile_role = WorkerRoleConfig::Compile(CompileRoleConfig::document_default());

    assert_eq!(
        layer.submit_single(
            JobSpec::composite(session, versions, 2),
            compile_role,
            default_budget(),
            sample_digest(0x81),
        ),
        Err(LayerSubmitError::WrongJobKind { expected: "single" })
    );
    assert!(layer.machine().job_ids().is_empty());
    assert!(layer.backend().submitted().is_empty());

    assert_eq!(
        layer.submit_composite(
            JobSpec::single(session, versions),
            WorkerRole::Compile,
            default_budget(),
            sample_digest(0x82),
        ),
        Err(LayerSubmitError::WrongJobKind {
            expected: "composite",
        })
    );
    assert!(layer.machine().job_ids().is_empty());

    assert_eq!(
        layer.submit_composite(
            JobSpec::check_parent(session, versions, 3),
            WorkerRole::Compile,
            default_budget(),
            sample_digest(0x83),
        ),
        Err(LayerSubmitError::Role(
            RoleDeclarationError::ForbiddenConclusionSubmission(WorkerRole::Compile),
        ))
    );
    assert_eq!(
        layer.submit_composite(
            JobSpec::check_parent(session, versions, 3),
            WorkerRole::Run,
            default_budget(),
            sample_digest(0x84),
        ),
        Err(LayerSubmitError::Role(
            RoleDeclarationError::ForbiddenConclusionSubmission(WorkerRole::Run),
        ))
    );
    assert!(layer.machine().job_ids().is_empty());
    assert!(layer.backend().submitted().is_empty());

    let timed_budget = JobBudget::new(1, 500).with_time_limit_ns(Some(1_000));
    let job = layer
        .submit_single(
            JobSpec::single(session, versions),
            compile_role,
            timed_budget,
            sample_digest(0x85),
        )
        .expect("submit timed job");
    assert_eq!(layer.next_deadline_ns(), Some(1_000));

    layer.backend_mut().push_event(BackendEvent::Started(job));
    assert_eq!(layer.poll_backend(), 1);

    clock.advance_ns(800);
    layer
        .backend_mut()
        .push_event(BackendEvent::BudgetExceeded {
            job,
            kind: BudgetKind::Time,
        });
    assert_eq!(layer.poll_backend(), 1);
    assert_eq!(layer.backend().cooperative_stops(), &[job]);
    // Time deadline (1_000) was cleared; next deadline is now the grace deadline (800 + 500).
    assert_eq!(layer.next_deadline_ns(), Some(1_300));
    assert!(!layer.wait_one_event());
    assert_eq!(layer.backend().last_wait_deadline(), Some(Some(1_300)));

    clock.advance_ns(300);
    layer.tick_clock();
    assert_eq!(layer.backend().cooperative_stops(), &[job]);
    assert!(layer.backend().force_kills().is_empty());
}

#[test]
fn role_manifest_for_composite_has_no_exec_right_and_gates_conclusions() {
    assert!(CheckRoleConfig::new().strict_clean_env());

    let compile =
        RoleManifest::for_composite(WorkerRole::Compile, false, ExecutionMode::HostSimulated);
    assert_eq!(compile.role(), WorkerRole::Compile);
    assert_eq!(compile.exec_right(), None);
    assert!(!compile.may_submit_conclusion());
    assert_eq!(compile.execution_mode(), ExecutionMode::HostSimulated);

    let compile_gated =
        RoleManifest::for_composite(WorkerRole::Compile, true, ExecutionMode::HostSimulated);
    assert!(!compile_gated.may_submit_conclusion());

    let run = RoleManifest::for_composite(WorkerRole::Run, true, ExecutionMode::HostSimulated);
    assert_eq!(run.role(), WorkerRole::Run);
    assert_eq!(run.exec_right(), None);
    assert!(!run.may_submit_conclusion());
    assert_eq!(run.execution_mode(), ExecutionMode::HostSimulated);

    let check_non_gated =
        RoleManifest::for_composite(WorkerRole::Check, false, ExecutionMode::HostSimulated);
    assert_eq!(check_non_gated.role(), WorkerRole::Check);
    assert_eq!(check_non_gated.exec_right(), None);
    assert!(!check_non_gated.may_submit_conclusion());
    assert_eq!(
        check_non_gated.execution_mode(),
        ExecutionMode::HostSimulated
    );

    let check_gated =
        RoleManifest::for_composite(WorkerRole::Check, true, ExecutionMode::HostSimulated);
    assert_eq!(check_gated.role(), WorkerRole::Check);
    assert_eq!(check_gated.exec_right(), None);
    assert!(check_gated.may_submit_conclusion());
    assert_eq!(check_gated.execution_mode(), ExecutionMode::HostSimulated);
}

#[test]
fn non_compile_or_workspace_compile_needs_exec_right_maps_to_protocol_error() {
    let mut layer = JobLayer::new(ControllableBackend::new(), ManualClock::new(0));
    let session = layer.open_session().expect("open session");
    let versions = Versions::new(1, 0, 0);

    let roles = [
        WorkerRoleConfig::Check(CheckRoleConfig::new()),
        WorkerRoleConfig::Run(RunRoleConfig::new()),
        WorkerRoleConfig::Compile(CompileRoleConfig::lake_workspace()),
    ];
    for (idx, role) in roles.into_iter().enumerate() {
        let job = layer
            .submit_single(
                JobSpec::single(session, versions),
                role,
                default_budget(),
                sample_digest(0x90 + idx as u8),
            )
            .expect("submit job");
        layer.backend_mut().push_event(BackendEvent::Started(job));
        layer.backend_mut().push_event(BackendEvent::Finished {
            job,
            report: FinishReport::NeedsExecRight,
        });
        assert_eq!(layer.poll_backend(), 2);
        assert_eq!(
            layer.terminal(job),
            Some(TerminalState::Failed(FailureReason::ProtocolError))
        );
    }

    let parent = layer
        .submit_composite(
            JobSpec::check_parent(session, versions, 1),
            WorkerRole::Check,
            default_budget(),
            sample_digest(0x94),
        )
        .expect("submit checking parent");
    let check_child = layer
        .submit_single(
            JobSpec::single(session, versions).with_parent(parent),
            WorkerRoleConfig::Check(CheckRoleConfig::new()),
            default_budget(),
            sample_digest(0x95),
        )
        .expect("submit check child");

    layer
        .backend_mut()
        .push_event(BackendEvent::Started(check_child));
    layer.backend_mut().push_event(BackendEvent::Finished {
        job: check_child,
        report: FinishReport::NeedsExecRight,
    });
    assert_eq!(layer.poll_backend(), 2);
    assert_eq!(
        layer.terminal(check_child),
        Some(TerminalState::Failed(FailureReason::ProtocolError))
    );
    assert_eq!(
        layer.terminal(parent),
        Some(TerminalState::Failed(FailureReason::ProtocolError))
    );
    assert!(layer.committed_conclusions().is_empty());
    assert_eq!(layer.commit_gate(parent), EventOutcome::Drop);
}

#[test]
fn stage_done_protocol_errors_immediately_force_kill_worker() {
    let mut layer = JobLayer::new(ControllableBackend::new(), ManualClock::new(0));
    let session = layer.open_session().expect("open session");
    let versions = Versions::new(1, 0, 0);

    // 1. Unauthorized StageDone(NeedsExecRight) on running multi-stage Check worker.
    let unauth = layer
        .submit_single(
            JobSpec::multi_stage(session, versions, 2),
            WorkerRoleConfig::Check(CheckRoleConfig::new()),
            JobBudget::new(1, 250).with_time_limit_ns(Some(5_000)),
            sample_digest(0xa1),
        )
        .expect("submit multi-stage check");
    assert_eq!(layer.backend().submitted()[0].stages, 2);

    layer
        .backend_mut()
        .push_event(BackendEvent::Started(unauth));
    layer.backend_mut().push_event(BackendEvent::StageDone {
        job: unauth,
        stage: 1,
        outcome: CompletedOutcome::NeedsExecRight,
    });
    assert_eq!(layer.poll_backend(), 2);
    assert_eq!(
        layer.terminal(unauth),
        Some(TerminalState::Failed(FailureReason::ProtocolError))
    );
    assert_eq!(layer.backend().force_kills(), &[unauth]);
    assert_eq!(layer.next_deadline_ns(), None);

    // Subsequent ForcedKill is dropped and counted in late_dropped.
    layer
        .backend_mut()
        .push_event(BackendEvent::ForcedKill(unauth));
    assert_eq!(layer.poll_backend(), 1);
    assert_eq!(layer.machine().late_dropped(unauth), Some(1));

    // 2. Out-of-order StageDone on running multi-stage Compile worker.
    let out_of_order = layer
        .submit_single(
            JobSpec::multi_stage(session, versions, 2),
            WorkerRoleConfig::Compile(CompileRoleConfig::document_default()),
            JobBudget::new(1, 250).with_time_limit_ns(Some(5_000)),
            sample_digest(0xa2),
        )
        .expect("submit multi-stage compile");
    assert_eq!(layer.backend().submitted()[1].stages, 2);

    layer
        .backend_mut()
        .push_event(BackendEvent::Started(out_of_order));
    layer.backend_mut().push_event(BackendEvent::StageDone {
        job: out_of_order,
        stage: 2,
        outcome: CompletedOutcome::Succeeded(CompletionKind::Standard),
    });
    assert_eq!(layer.poll_backend(), 2);
    assert_eq!(
        layer.terminal(out_of_order),
        Some(TerminalState::Failed(FailureReason::ProtocolError))
    );
    assert_eq!(layer.backend().force_kills(), &[unauth, out_of_order]);
    assert_eq!(layer.next_deadline_ns(), None);

    layer
        .backend_mut()
        .push_event(BackendEvent::ForcedKill(out_of_order));
    assert_eq!(layer.poll_backend(), 1);
    assert_eq!(layer.machine().late_dropped(out_of_order), Some(1));

    // 3. Duplicate StageDone on running multi-stage Compile worker -> single force_kill.
    let duplicate = layer
        .submit_single(
            JobSpec::multi_stage(session, versions, 2),
            WorkerRoleConfig::Compile(CompileRoleConfig::document_default()),
            JobBudget::new(1, 250).with_time_limit_ns(Some(5_000)),
            sample_digest(0xa3),
        )
        .expect("submit multi-stage duplicate");
    layer
        .backend_mut()
        .push_event(BackendEvent::Started(duplicate));
    layer.backend_mut().push_event(BackendEvent::StageDone {
        job: duplicate,
        stage: 1,
        outcome: CompletedOutcome::Succeeded(CompletionKind::Standard),
    });
    layer.backend_mut().push_event(BackendEvent::StageDone {
        job: duplicate,
        stage: 1,
        outcome: CompletedOutcome::Succeeded(CompletionKind::Standard),
    });
    assert_eq!(layer.poll_backend(), 3);
    assert_eq!(
        layer.terminal(duplicate),
        Some(TerminalState::Failed(FailureReason::ProtocolError))
    );
    assert_eq!(
        layer.backend().force_kills(),
        &[unauth, out_of_order, duplicate]
    );

    // 4. Overflow StageDone on running multi-stage Compile worker -> single force_kill.
    let overflow = layer
        .submit_single(
            JobSpec::multi_stage(session, versions, 1),
            WorkerRoleConfig::Compile(CompileRoleConfig::document_default()),
            JobBudget::new(1, 250).with_time_limit_ns(Some(5_000)),
            sample_digest(0xa4),
        )
        .expect("submit multi-stage overflow");
    layer
        .backend_mut()
        .push_event(BackendEvent::Started(overflow));
    layer.backend_mut().push_event(BackendEvent::StageDone {
        job: overflow,
        stage: 1,
        outcome: CompletedOutcome::Succeeded(CompletionKind::Standard),
    });
    layer.backend_mut().push_event(BackendEvent::StageDone {
        job: overflow,
        stage: 2,
        outcome: CompletedOutcome::Succeeded(CompletionKind::Standard),
    });
    assert_eq!(layer.poll_backend(), 3);
    assert_eq!(
        layer.terminal(overflow),
        Some(TerminalState::Failed(FailureReason::ProtocolError))
    );
    assert_eq!(
        layer.backend().force_kills(),
        &[unauth, out_of_order, duplicate, overflow]
    );
    assert_eq!(layer.backend().force_kills().len(), 4);
}

#[test]
fn checking_parent_requires_leaf_check_child_before_exhausting_slots() {
    let mut layer = JobLayer::new(ControllableBackend::new(), ManualClock::new(0));
    let session = layer.open_session().expect("open session");
    let versions = Versions::new(1, 0, 0);
    let compile_role = WorkerRoleConfig::Compile(CompileRoleConfig::document_default());
    let run_role = WorkerRoleConfig::Run(RunRoleConfig::new());
    let check_role = WorkerRoleConfig::Check(CheckRoleConfig::new());

    // Parent expecting 1 child rejects Compile, Run, and composite children.
    let parent1 = layer
        .submit_composite(
            JobSpec::check_parent(session, versions, 1),
            WorkerRole::Check,
            default_budget(),
            sample_digest(0xa4),
        )
        .expect("parent1");

    assert_eq!(
        layer.submit_single(
            JobSpec::single(session, versions).with_parent(parent1),
            compile_role,
            default_budget(),
            sample_digest(0xa5),
        ),
        Err(LayerSubmitError::MissingCheckChild(parent1))
    );
    assert_eq!(
        layer.submit_single(
            JobSpec::single(session, versions).with_parent(parent1),
            run_role,
            default_budget(),
            sample_digest(0xa6),
        ),
        Err(LayerSubmitError::MissingCheckChild(parent1))
    );
    assert_eq!(
        layer.submit_composite(
            JobSpec::composite(session, versions, 1).with_parent(parent1),
            WorkerRole::Check,
            default_budget(),
            sample_digest(0xa7),
        ),
        Err(LayerSubmitError::MissingCheckChild(parent1))
    );
    assert_eq!(layer.machine().children(parent1), Some([].as_slice()));
    assert!(layer.backend().submitted().is_empty());
    assert!(layer.committed_conclusions().is_empty());
    assert_eq!(layer.commit_gate(parent1), EventOutcome::Drop);

    let check1 = layer
        .submit_single(
            JobSpec::single(session, versions).with_parent(parent1),
            check_role,
            default_budget(),
            sample_digest(0xa8),
        )
        .expect("leaf check child accepted");
    layer
        .backend_mut()
        .push_event(BackendEvent::Started(check1));
    layer.backend_mut().push_event(BackendEvent::Finished {
        job: check1,
        report: FinishReport::CompletedOk,
    });
    assert_eq!(layer.poll_backend(), 2);
    assert_eq!(layer.commit_gate(parent1), EventOutcome::Applied);
    assert_eq!(layer.committed_conclusions(), &[parent1]);

    // Parent expecting 2 children accepts Compile first, then rejects non-Check in slot 2.
    let parent2 = layer
        .submit_composite(
            JobSpec::check_parent(session, versions, 2),
            WorkerRole::Check,
            default_budget(),
            sample_digest(0xa9),
        )
        .expect("parent2");
    let first = layer
        .submit_single(
            JobSpec::single(session, versions).with_parent(parent2),
            compile_role,
            default_budget(),
            sample_digest(0xaa),
        )
        .expect("compile first child");
    assert_eq!(layer.backend().submitted().len(), 2);

    assert_eq!(
        layer.submit_single(
            JobSpec::single(session, versions).with_parent(parent2),
            compile_role,
            default_budget(),
            sample_digest(0xab),
        ),
        Err(LayerSubmitError::MissingCheckChild(parent2))
    );
    assert_eq!(
        layer.submit_single(
            JobSpec::single(session, versions).with_parent(parent2),
            run_role,
            default_budget(),
            sample_digest(0xac),
        ),
        Err(LayerSubmitError::MissingCheckChild(parent2))
    );
    assert_eq!(
        layer.submit_composite(
            JobSpec::composite(session, versions, 1).with_parent(parent2),
            WorkerRole::Compile,
            default_budget(),
            sample_digest(0xad),
        ),
        Err(LayerSubmitError::MissingCheckChild(parent2))
    );
    assert_eq!(layer.machine().children(parent2), Some([first].as_slice()));
    assert_eq!(layer.backend().submitted().len(), 2);

    layer.backend_mut().push_event(BackendEvent::Started(first));
    layer.backend_mut().push_event(BackendEvent::Finished {
        job: first,
        report: FinishReport::CompletedOk,
    });
    assert_eq!(layer.poll_backend(), 2);

    let second = layer
        .submit_single(
            JobSpec::single(session, versions).with_parent(parent2),
            check_role,
            default_budget(),
            sample_digest(0xae),
        )
        .expect("leaf check second child");
    layer
        .backend_mut()
        .push_event(BackendEvent::Started(second));
    layer.backend_mut().push_event(BackendEvent::Finished {
        job: second,
        report: FinishReport::CompletedOk,
    });
    assert_eq!(layer.poll_backend(), 2);
    assert_eq!(layer.commit_gate(parent2), EventOutcome::Applied);
    assert_eq!(layer.committed_conclusions(), &[parent1, parent2]);
}

#[test]
fn needs_exec_right_role_event_phase_matrix() {
    #[derive(Clone, Copy)]
    enum PhaseKind {
        Running,
        StoppingCancel,
        StoppingBudget,
    }

    #[derive(Clone, Copy)]
    enum EventKind {
        Finished,
        StageDone,
    }

    let roles = [
        (
            WorkerRoleConfig::Compile(CompileRoleConfig::document_default()),
            true,
        ),
        (
            WorkerRoleConfig::Compile(CompileRoleConfig::lake_workspace()),
            false,
        ),
        (WorkerRoleConfig::Run(RunRoleConfig::new()), false),
        (WorkerRoleConfig::Check(CheckRoleConfig::new()), false),
    ];

    for (role_idx, (role, may_report)) in roles.into_iter().enumerate() {
        for event_kind in [EventKind::Finished, EventKind::StageDone] {
            for phase_kind in [
                PhaseKind::Running,
                PhaseKind::StoppingCancel,
                PhaseKind::StoppingBudget,
            ] {
                let mut layer = JobLayer::new(ControllableBackend::new(), ManualClock::new(0));
                let session = layer.open_session().expect("session");
                let versions = Versions::new(1, 0, 0);
                let spec = match event_kind {
                    EventKind::Finished => JobSpec::single(session, versions),
                    EventKind::StageDone => JobSpec::multi_stage(session, versions, 2),
                };
                let job = layer
                    .submit_single(spec, role, default_budget(), sample_digest(role_idx as u8))
                    .expect("submit matrix job");

                layer.backend_mut().push_event(BackendEvent::Started(job));
                assert_eq!(layer.poll_backend(), 1);

                match phase_kind {
                    PhaseKind::Running => {}
                    PhaseKind::StoppingCancel => {
                        assert_eq!(
                            layer.cancel(job, CancelReason::UserStop),
                            CancelAck::Requested
                        );
                    }
                    PhaseKind::StoppingBudget => {
                        layer
                            .backend_mut()
                            .push_event(BackendEvent::BudgetExceeded {
                                job,
                                kind: BudgetKind::Memory,
                            });
                        assert_eq!(layer.poll_backend(), 1);
                    }
                }

                match event_kind {
                    EventKind::Finished => {
                        layer.backend_mut().push_event(BackendEvent::Finished {
                            job,
                            report: FinishReport::NeedsExecRight,
                        });
                        assert_eq!(layer.poll_backend(), 1);
                        let expected = match phase_kind {
                            PhaseKind::Running if may_report => {
                                TerminalState::Completed(CompletedOutcome::NeedsExecRight)
                            }
                            PhaseKind::Running => {
                                TerminalState::Failed(FailureReason::ProtocolError)
                            }
                            PhaseKind::StoppingCancel => TerminalState::Cancelled(CancelDetail {
                                reason: CancelReason::UserStop,
                                forced: false,
                                budget_note: None,
                            }),
                            PhaseKind::StoppingBudget => {
                                TerminalState::ResourceExhausted(ExhaustionDetail {
                                    kind: BudgetKind::Memory,
                                    forced: false,
                                })
                            }
                        };
                        assert_eq!(layer.terminal(job), Some(expected));
                    }
                    EventKind::StageDone => {
                        layer.backend_mut().push_event(BackendEvent::StageDone {
                            job,
                            stage: 1,
                            outcome: CompletedOutcome::NeedsExecRight,
                        });
                        assert_eq!(layer.poll_backend(), 1);

                        match phase_kind {
                            PhaseKind::Running if may_report => {
                                assert_eq!(layer.machine().phase(job), Some(JobPhase::Running));
                                assert!(layer.backend().force_kills().is_empty());
                                layer.backend_mut().push_event(BackendEvent::StageDone {
                                    job,
                                    stage: 2,
                                    outcome: CompletedOutcome::Succeeded(CompletionKind::Standard),
                                });
                                layer.backend_mut().push_event(BackendEvent::Finished {
                                    job,
                                    report: FinishReport::CompletedOk,
                                });
                                assert_eq!(layer.poll_backend(), 2);
                                assert_eq!(
                                    layer.terminal(job),
                                    Some(TerminalState::Completed(
                                        CompletedOutcome::NeedsExecRight
                                    ))
                                );
                            }
                            PhaseKind::Running => {
                                assert_eq!(
                                    layer.terminal(job),
                                    Some(TerminalState::Failed(FailureReason::ProtocolError))
                                );
                                assert_eq!(layer.backend().force_kills(), &[job]);
                            }
                            PhaseKind::StoppingCancel => {
                                assert!(layer.backend().force_kills().is_empty());
                                layer.backend_mut().push_event(BackendEvent::Finished {
                                    job,
                                    report: FinishReport::Cancelled,
                                });
                                assert_eq!(layer.poll_backend(), 1);
                                assert_eq!(
                                    layer.terminal(job),
                                    Some(TerminalState::Cancelled(CancelDetail {
                                        reason: CancelReason::UserStop,
                                        forced: false,
                                        budget_note: None,
                                    }))
                                );
                            }
                            PhaseKind::StoppingBudget => {
                                assert!(layer.backend().force_kills().is_empty());
                                layer.backend_mut().push_event(BackendEvent::Finished {
                                    job,
                                    report: FinishReport::BudgetStop(BudgetKind::Memory),
                                });
                                assert_eq!(layer.poll_backend(), 1);
                                assert_eq!(
                                    layer.terminal(job),
                                    Some(TerminalState::ResourceExhausted(ExhaustionDetail {
                                        kind: BudgetKind::Memory,
                                        forced: false,
                                    }))
                                );
                            }
                        }
                    }
                }
            }
        }
    }
}

#[test]
fn composite_parent_time_budget_grace_escalation_and_shutdown() {
    let clock = ManualClock::new(0);
    let mut layer = JobLayer::new(ControllableBackend::new(), clock.clone());
    let session = layer.open_session().expect("open session");
    let versions = Versions::new(1, 0, 0);
    let compile_role = WorkerRoleConfig::Compile(CompileRoleConfig::document_default());

    // Subcase A: parent time budget expiry -> child cancel -> parent grace expiry via tick_clock.
    let parent_tick = layer
        .submit_composite(
            JobSpec::composite(session, versions, 1),
            WorkerRole::Compile,
            JobBudget::new(1, 300).with_time_limit_ns(Some(1_000)),
            sample_digest(0xb1),
        )
        .expect("submit parent_tick");
    let child_tick = layer
        .submit_single(
            JobSpec::single(session, versions).with_parent(parent_tick),
            compile_role,
            JobBudget::new(1, 10_000),
            sample_digest(0xb2),
        )
        .expect("submit child_tick");
    layer
        .backend_mut()
        .push_event(BackendEvent::Started(child_tick));
    assert_eq!(layer.poll_backend(), 1);

    clock.advance_ns(1_000);
    layer.tick_clock();
    assert_eq!(layer.backend().cooperative_stops(), &[child_tick]);
    assert!(layer.backend().force_kills().is_empty());
    assert_eq!(layer.next_deadline_ns(), Some(1_300));

    clock.advance_ns(300);
    layer.tick_clock();
    assert_eq!(layer.backend().force_kills(), &[child_tick]);
    assert_eq!(layer.next_deadline_ns(), None);

    layer
        .backend_mut()
        .push_event(BackendEvent::ForcedKill(child_tick));
    assert_eq!(layer.poll_backend(), 1);
    assert_eq!(
        layer.terminal(parent_tick),
        Some(TerminalState::ResourceExhausted(ExhaustionDetail {
            kind: BudgetKind::Time,
            forced: true,
        }))
    );

    // Subcase B: early BackendEvent::GraceExpired on composite parent escalates ForceKillChild
    // and clears parent's grace deadline so next_deadline_ns() becomes None.
    let parent_early = layer
        .submit_composite(
            JobSpec::composite(session, versions, 1),
            WorkerRole::Compile,
            JobBudget::new(1, 300).with_time_limit_ns(Some(1_000)),
            sample_digest(0xb3),
        )
        .expect("submit parent_early");
    let child_early = layer
        .submit_single(
            JobSpec::single(session, versions).with_parent(parent_early),
            compile_role,
            JobBudget::new(1, 10_000),
            sample_digest(0xb4),
        )
        .expect("submit child_early");
    layer
        .backend_mut()
        .push_event(BackendEvent::Started(child_early));
    assert_eq!(layer.poll_backend(), 1);

    clock.advance_ns(1_000);
    layer.tick_clock();
    assert_eq!(
        layer.backend().cooperative_stops(),
        &[child_tick, child_early]
    );
    assert_eq!(layer.next_deadline_ns(), Some(2_600));

    layer
        .backend_mut()
        .push_event(BackendEvent::GraceExpired(parent_early));
    assert_eq!(layer.poll_backend(), 1);
    assert_eq!(layer.backend().force_kills(), &[child_tick, child_early]);
    assert_eq!(layer.next_deadline_ns(), None);
    assert!(!layer.wait_one_event());
    assert_eq!(layer.backend().last_wait_deadline(), Some(None));

    clock.advance_ns(300);
    layer.tick_clock();
    assert_eq!(layer.backend().force_kills(), &[child_tick, child_early]);

    layer
        .backend_mut()
        .push_event(BackendEvent::ForcedKill(child_early));
    assert_eq!(layer.poll_backend(), 1);
    assert_eq!(
        layer.terminal(parent_early),
        Some(TerminalState::ResourceExhausted(ExhaustionDetail {
            kind: BudgetKind::Time,
            forced: true,
        }))
    );

    // Subcase C: shutdown() drives Queued, Running, Stopping(Budget), and AwaitingCommitGate
    // jobs all to terminal states.
    let queued_job = layer
        .submit_single(
            JobSpec::single(session, versions),
            compile_role,
            default_budget(),
            sample_digest(0xb5),
        )
        .expect("queued_job");
    let running_job = layer
        .submit_single(
            JobSpec::single(session, versions),
            compile_role,
            default_budget(),
            sample_digest(0xb6),
        )
        .expect("running_job");
    let budget_job = layer
        .submit_single(
            JobSpec::single(session, versions),
            compile_role,
            JobBudget::new(1, 5_000),
            sample_digest(0xb7),
        )
        .expect("budget_job");
    let awaiting_parent = layer
        .submit_composite(
            JobSpec::check_parent(session, versions, 1),
            WorkerRole::Check,
            default_budget(),
            sample_digest(0xb8),
        )
        .expect("awaiting_parent");
    let awaiting_child = layer
        .submit_single(
            JobSpec::single(session, versions).with_parent(awaiting_parent),
            WorkerRoleConfig::Check(CheckRoleConfig::new()),
            default_budget(),
            sample_digest(0xb9),
        )
        .expect("awaiting_child");

    layer
        .backend_mut()
        .push_event(BackendEvent::Started(running_job));
    layer
        .backend_mut()
        .push_event(BackendEvent::Started(budget_job));
    layer
        .backend_mut()
        .push_event(BackendEvent::BudgetExceeded {
            job: budget_job,
            kind: BudgetKind::Memory,
        });
    layer
        .backend_mut()
        .push_event(BackendEvent::Started(awaiting_child));
    layer.backend_mut().push_event(BackendEvent::Finished {
        job: awaiting_child,
        report: FinishReport::CompletedOk,
    });
    assert_eq!(layer.poll_backend(), 5);
    assert_eq!(
        layer.machine().phase(awaiting_parent),
        Some(JobPhase::AwaitingCommitGate)
    );

    assert!(layer.shutdown().is_empty());
    assert!(layer.is_shutdown());
    assert!(layer.backend().is_shutdown());
    assert_all_jobs_terminal(&layer);
    assert_eq!(
        layer.terminal(queued_job),
        Some(TerminalState::Cancelled(CancelDetail {
            reason: CancelReason::SessionClosed,
            forced: false,
            budget_note: None,
        }))
    );
    assert_eq!(
        layer.terminal(running_job),
        Some(TerminalState::Cancelled(CancelDetail {
            reason: CancelReason::SessionClosed,
            forced: true,
            budget_note: None,
        }))
    );
    assert_eq!(
        layer.terminal(budget_job),
        Some(TerminalState::Cancelled(CancelDetail {
            reason: CancelReason::SessionClosed,
            forced: true,
            budget_note: Some(BudgetKind::Memory),
        }))
    );
    assert_eq!(
        layer.terminal(awaiting_parent),
        Some(TerminalState::Cancelled(CancelDetail {
            reason: CancelReason::SessionClosed,
            forced: false,
            budget_note: None,
        }))
    );
    assert!(layer.committed_conclusions().is_empty());
    assert_eq!(layer.commit_gate(awaiting_parent), EventOutcome::Drop);
}

#[test]
fn shutdown_rejects_further_submissions_and_terminates_active_jobs() {
    let mut layer = JobLayer::new(ControllableBackend::new(), ManualClock::new(0));
    let session = layer.open_session().expect("open session");
    let versions = Versions::new(1, 0, 0);
    let compile_role = WorkerRoleConfig::Compile(CompileRoleConfig::document_default());

    let queued = layer
        .submit_single(
            JobSpec::single(session, versions),
            compile_role,
            default_budget(),
            sample_digest(0xba),
        )
        .expect("queued");
    let running = layer
        .submit_single(
            JobSpec::single(session, versions),
            compile_role,
            default_budget(),
            sample_digest(0xbb),
        )
        .expect("running");
    layer
        .backend_mut()
        .push_event(BackendEvent::Started(running));
    assert_eq!(layer.poll_backend(), 1);

    assert!(layer.shutdown().is_empty());
    assert!(layer.is_shutdown());
    assert!(layer.backend().is_shutdown());
    assert_all_jobs_terminal(&layer);
    assert_eq!(
        layer.terminal(queued),
        Some(TerminalState::Cancelled(CancelDetail {
            reason: CancelReason::SessionClosed,
            forced: false,
            budget_note: None,
        }))
    );
    assert_eq!(
        layer.terminal(running),
        Some(TerminalState::Cancelled(CancelDetail {
            reason: CancelReason::SessionClosed,
            forced: true,
            budget_note: None,
        }))
    );

    let jobs_before = layer.machine().job_ids();
    let submits_before = layer.backend().submitted().len();

    assert_eq!(
        layer.submit_single(
            JobSpec::single(session, versions),
            compile_role,
            default_budget(),
            sample_digest(0xbc),
        ),
        Err(LayerSubmitError::LayerShutdown)
    );
    assert_eq!(
        layer.submit_declared(
            JobSpec::single(session, versions),
            "role = check\n",
            default_budget(),
            sample_digest(0xbd),
        ),
        Err(LayerSubmitError::LayerShutdown)
    );
    assert_eq!(
        layer.submit_composite(
            JobSpec::composite(session, versions, 1),
            WorkerRole::Compile,
            default_budget(),
            sample_digest(0xbe),
        ),
        Err(LayerSubmitError::LayerShutdown)
    );
    assert_eq!(layer.machine().job_ids(), jobs_before);
    assert_eq!(layer.backend().submitted().len(), submits_before);
}

#[test]
fn misbehaving_backend_cannot_override_cancel_or_terminal() {
    let mut layer = JobLayer::new(ControllableBackend::new(), ManualClock::new(0));
    let session = layer.open_session().expect("open session");
    let versions = Versions::new(1, 0, 0);
    let role = WorkerRoleConfig::Compile(CompileRoleConfig::document_default());

    let queued = layer
        .submit_single(
            JobSpec::single(session, versions),
            role,
            default_budget(),
            sample_digest(0xc1),
        )
        .expect("submit queued");
    assert_eq!(
        layer.cancel(queued, CancelReason::UserStop),
        CancelAck::Cancelled
    );
    assert_eq!(layer.backend().stopped_queued(), &[queued]);

    layer
        .backend_mut()
        .push_event(BackendEvent::Started(queued));
    layer.backend_mut().push_event(BackendEvent::Finished {
        job: queued,
        report: FinishReport::CompletedOk,
    });
    assert_eq!(layer.poll_backend(), 2);
    assert_eq!(
        layer.terminal(queued),
        Some(TerminalState::Cancelled(CancelDetail {
            reason: CancelReason::UserStop,
            forced: false,
            budget_note: None,
        }))
    );
    assert_eq!(layer.machine().late_dropped(queued), Some(2));

    let running = layer
        .submit_single(
            JobSpec::single(session, versions),
            role,
            default_budget(),
            sample_digest(0xc2),
        )
        .expect("submit running");
    layer
        .backend_mut()
        .push_event(BackendEvent::Started(running));
    assert_eq!(layer.poll_backend(), 1);
    assert_eq!(
        layer.cancel(running, CancelReason::UserStop),
        CancelAck::Requested
    );
    assert_eq!(layer.backend().cooperative_stops(), &[running]);

    layer.backend_mut().push_event(BackendEvent::Finished {
        job: running,
        report: FinishReport::CompletedOk,
    });
    layer.backend_mut().push_event(BackendEvent::Finished {
        job: running,
        report: FinishReport::CompletedOk,
    });
    assert_eq!(layer.poll_backend(), 2);
    assert_eq!(
        layer.terminal(running),
        Some(TerminalState::Cancelled(CancelDetail {
            reason: CancelReason::UserStop,
            forced: false,
            budget_note: None,
        }))
    );
    assert_eq!(layer.machine().late_dropped(running), Some(1));
}

#[test]
fn unknown_and_composite_targeted_backend_events_are_safe() {
    let mut layer = JobLayer::new(ControllableBackend::new(), ManualClock::new(0));
    let unknown = JobId::new(999_999).expect("non-zero unknown id");

    for event in [
        BackendEvent::Started(unknown),
        BackendEvent::StageDone {
            job: unknown,
            stage: 1,
            outcome: CompletedOutcome::NeedsExecRight,
        },
        BackendEvent::BudgetExceeded {
            job: unknown,
            kind: BudgetKind::Time,
        },
        BackendEvent::GraceExpired(unknown),
        BackendEvent::ForcedKill(unknown),
        BackendEvent::KernelOomKilled(unknown),
        BackendEvent::Finished {
            job: unknown,
            report: FinishReport::CompletedOk,
        },
        BackendEvent::Finished {
            job: unknown,
            report: FinishReport::NeedsExecRight,
        },
        BackendEvent::LateMessage(unknown),
    ] {
        layer.backend_mut().push_event(event);
    }
    assert_eq!(layer.poll_backend(), 9);
    assert!(layer.machine().job_ids().is_empty());
    assert!(layer.backend().force_kills().is_empty());

    let session = layer.open_session().expect("session");
    let parent = layer
        .submit_composite(
            JobSpec::composite(session, Versions::new(1, 0, 0), 1),
            WorkerRole::Compile,
            default_budget(),
            sample_digest(0xd1),
        )
        .expect("composite parent");

    layer
        .backend_mut()
        .push_event(BackendEvent::Started(parent));
    layer.backend_mut().push_event(BackendEvent::Finished {
        job: parent,
        report: FinishReport::CompletedOk,
    });
    layer.backend_mut().push_event(BackendEvent::Finished {
        job: parent,
        report: FinishReport::NeedsExecRight,
    });
    assert_eq!(layer.poll_backend(), 3);
    assert_eq!(layer.machine().phase(parent), Some(JobPhase::Running));
    assert_eq!(layer.terminal(parent), None);
    assert!(layer.backend().force_kills().is_empty());
}

#[test]
fn checking_parent_version_binding_mismatch_and_composite_slot_one() {
    let mut layer = JobLayer::new(ControllableBackend::new(), ManualClock::new(0));
    let session = layer.open_session().expect("session");
    let other_session = layer.open_session().expect("other session");
    let v1 = Versions::new(1, 0, 0);
    let v2 = Versions::new(2, 0, 0);
    let check_role = WorkerRoleConfig::Check(CheckRoleConfig::new());
    let compile_role = WorkerRoleConfig::Compile(CompileRoleConfig::document_default());

    // 1. Stale-version Check child under a checking parent is rejected with VersionMismatch.
    let parent_ver = layer
        .submit_composite(
            JobSpec::check_parent(session, v2, 1),
            WorkerRole::Check,
            default_budget(),
            sample_digest(0xe1),
        )
        .expect("checking parent v2");
    assert_eq!(
        layer.submit_single(
            JobSpec::single(session, v1).with_parent(parent_ver),
            check_role,
            default_budget(),
            sample_digest(0xe2),
        ),
        Err(LayerSubmitError::VersionMismatch {
            parent: parent_ver,
            parent_versions: v2,
            child_versions: v1,
        })
    );
    assert_eq!(layer.machine().children(parent_ver), Some([].as_slice()));
    assert!(layer.backend().submitted().is_empty());
    assert!(layer.committed_conclusions().is_empty());

    // 2. Session-mismatched child rejected by JobMachine leaves parent child count intact.
    assert_eq!(
        layer.submit_single(
            JobSpec::single(other_session, v2).with_parent(parent_ver),
            check_role,
            default_budget(),
            sample_digest(0xe3),
        ),
        Err(LayerSubmitError::Machine(SubmitError::SessionMismatch {
            parent_session: session,
            child_session: other_session,
        }))
    );
    assert_eq!(layer.machine().children(parent_ver), Some([].as_slice()));
    assert!(layer.backend().submitted().is_empty());

    let valid_check = layer
        .submit_single(
            JobSpec::single(session, v2).with_parent(parent_ver),
            check_role,
            default_budget(),
            sample_digest(0xe4),
        )
        .expect("valid check child after rejected attempts");
    layer
        .backend_mut()
        .push_event(BackendEvent::Started(valid_check));
    layer.backend_mut().push_event(BackendEvent::Finished {
        job: valid_check,
        report: FinishReport::CompletedOk,
    });
    assert_eq!(layer.poll_backend(), 2);
    assert_eq!(layer.commit_gate(parent_ver), EventOutcome::Applied);
    assert_eq!(layer.committed_conclusions(), &[parent_ver]);

    // 3. 2-child checking parent with a composite child in slot 1 rejects Compile in slot 2
    //    and accepts a leaf Check child in slot 2.
    let parent_comp = layer
        .submit_composite(
            JobSpec::check_parent(session, v1, 2),
            WorkerRole::Check,
            default_budget(),
            sample_digest(0xe5),
        )
        .expect("2-child checking parent");
    let sub_comp = layer
        .submit_composite(
            JobSpec::composite(session, v1, 1).with_parent(parent_comp),
            WorkerRole::Compile,
            default_budget(),
            sample_digest(0xe6),
        )
        .expect("composite child in slot 1");

    assert_eq!(
        layer.submit_single(
            JobSpec::single(session, v1).with_parent(parent_comp),
            compile_role,
            default_budget(),
            sample_digest(0xe7),
        ),
        Err(LayerSubmitError::MissingCheckChild(parent_comp))
    );
    assert_eq!(
        layer.machine().children(parent_comp),
        Some([sub_comp].as_slice())
    );

    let sub_leaf = layer
        .submit_single(
            JobSpec::single(session, v1).with_parent(sub_comp),
            compile_role,
            default_budget(),
            sample_digest(0xe8),
        )
        .expect("leaf under sub_comp");
    let final_check = layer
        .submit_single(
            JobSpec::single(session, v1).with_parent(parent_comp),
            check_role,
            default_budget(),
            sample_digest(0xe9),
        )
        .expect("leaf check in slot 2");

    for id in [sub_leaf, final_check] {
        layer.backend_mut().push_event(BackendEvent::Started(id));
        layer.backend_mut().push_event(BackendEvent::Finished {
            job: id,
            report: FinishReport::CompletedOk,
        });
    }
    assert_eq!(layer.poll_backend(), 4);
    assert_eq!(layer.commit_gate(parent_comp), EventOutcome::Applied);
    assert_eq!(layer.committed_conclusions(), &[parent_ver, parent_comp]);
}

#[test]
fn unexpected_running_forced_kill_and_non_converging_shutdown_return() {
    #[derive(Default)]
    struct NonConvergingBackend {
        events: std::collections::VecDeque<BackendEvent>,
    }

    impl JobBackend for NonConvergingBackend {
        fn execution_mode(&self) -> ExecutionMode {
            ExecutionMode::HostSimulated
        }
        fn submit(&mut self, _request: krino_job::BackendJobRequest) {}
        fn request_cooperative_stop(&mut self, _id: JobId) {}
        fn force_kill(&mut self, _id: JobId) {}
        fn stop_queued(&mut self, _id: JobId) {}
        fn try_next_event(&mut self) -> Option<BackendEvent> {
            self.events.pop_front()
        }
        fn wait_next_event(&mut self, _deadline_ns: Option<u64>) -> Option<BackendEvent> {
            self.events.pop_front()
        }
        fn shutdown(&mut self) {}
    }

    let mut layer = JobLayer::new(NonConvergingBackend::default(), ManualClock::new(0));
    let session = layer.open_session().expect("session");
    let job = layer
        .submit_single(
            JobSpec::single(session, Versions::new(1, 0, 0)),
            WorkerRoleConfig::Compile(CompileRoleConfig::document_default()),
            default_budget(),
            sample_digest(0xf1),
        )
        .expect("submit running job");

    layer
        .backend_mut()
        .events
        .push_back(BackendEvent::Started(job));
    layer
        .backend_mut()
        .events
        .push_back(BackendEvent::ForcedKill(job));
    assert_eq!(layer.poll_backend(), 2);
    // Unexpected ForcedKill while Running is dropped; job remains Running.
    assert_eq!(layer.machine().phase(job), Some(JobPhase::Running));
    assert_eq!(layer.terminal(job), None);

    // Non-converging backend leaves `job` non-terminal after shutdown(), which shutdown() reports.
    let remaining = layer.shutdown();
    assert!(layer.is_shutdown());
    assert_eq!(remaining, vec![job]);
}
