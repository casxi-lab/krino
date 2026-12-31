//! Integration tests for [`QuotaBackend`], [`InteractiveElabSession`],
//! [`HostElabTransport`], and the mock `krino-worker-elab-session` worker.
//!
//! Includes portable deterministic tests on [`ControllableBackend`] and
//! [`ManualClock`] as well as Linux `HostBackend` tests under unprivileged
//! cgroup v2 (`CgroupPolicy::RequireSystemdUserScope`).

#![forbid(unsafe_code)]

use std::fs;
#[cfg(unix)]
use std::os::unix::fs::PermissionsExt;
#[cfg(unix)]
use std::path::{Path, PathBuf};
#[cfg(unix)]
use std::process::Command;

use krino_job::{
    BackendEvent, BackendJobRequest, BudgetKind, CancelAck, CancelDetail, CancelReason,
    CompileRoleConfig, CompletedOutcome, CompletionKind, ControllableBackend, ElabRequest,
    ElabRequestId, ElabRequestOutcome, ElabResponse, ElabResponseKind, ElabSessionConfig,
    ElabSessionError, ElabSessionNotice, ElabTransport, ExhaustionDetail, FailureReason,
    FinishReport, HostElabTransport, InMemoryElabTransport, InteractiveElabSession, JobBackend,
    JobBudget, JobId, JobLayer, JobPhase, JobSpec, MAX_ELAB_IN_FLIGHT_REQUESTS,
    MAX_ELAB_REQUEST_PAYLOAD_BYTES, MAX_ELAB_RESPONSE_BYTES, MAX_ELAB_RESPONSES_PER_POLL,
    MAX_ELAB_SCAN_ENTRIES, ManualClock, QuotaBackend, QuotaConfig, QuotaError, RestartReason,
    RunRoleConfig, SessionCloseReason, SessionId, SessionPort, SnapshotDigest, TerminalState,
    Versions, WorkerRoleConfig,
};

#[cfg(unix)]
struct ModeGuard {
    path: PathBuf,
    restore: u32,
}

#[cfg(unix)]
impl ModeGuard {
    fn set(path: &Path, mode: u32, restore: u32) -> Self {
        fs::set_permissions(path, fs::Permissions::from_mode(mode)).expect("set_permissions");
        Self {
            path: path.to_path_buf(),
            restore,
        }
    }
}

#[cfg(unix)]
impl Drop for ModeGuard {
    fn drop(&mut self) {
        let _ = fs::set_permissions(&self.path, fs::Permissions::from_mode(self.restore));
    }
}

fn sample_digest(tag: u8) -> SnapshotDigest {
    SnapshotDigest::new([tag; 32])
}

#[test]
fn quota_config_rejects_zero() {
    assert_eq!(QuotaConfig::new(0), Err(QuotaError::ZeroQuota));
    assert_eq!(QuotaConfig::new(2).expect("valid quota").max_live(), 2);
}

#[test]
fn portable_quota_parallel_two_enforces_lower_and_upper_bounds() {
    let clock = ManualClock::new(0);
    let backend = QuotaBackend::new(
        ControllableBackend::new(),
        QuotaConfig::new(2).expect("quota 2"),
    );
    let mut layer = JobLayer::new(backend, clock);
    let session = layer.open_session().expect("session");
    let role = WorkerRoleConfig::Run(RunRoleConfig::new());
    let budget = JobBudget::new(1, 500);

    let mut jobs = Vec::new();
    for i in 0..6u8 {
        let id = layer
            .submit_single(
                JobSpec::single(session, Versions::new(1, 0, 0)),
                role,
                budget,
                sample_digest(i),
            )
            .expect("submit");
        jobs.push(id);
    }

    assert_eq!(layer.backend().live_count(), 2);
    assert_eq!(layer.backend().queued_count(), 4);
    assert_eq!(layer.backend().max_observed_live(), 2);
    assert_eq!(layer.backend().inner().submitted().len(), 2);
    assert!(layer.backend().is_live(jobs[0]));
    assert!(layer.backend().is_live(jobs[1]));
    for &id in &jobs[2..] {
        assert!(layer.backend().is_queued(id));
    }

    // Complete jobs one by one and confirm backfilling maintains live == 2 until drained.
    for (idx, &job) in jobs.iter().enumerate() {
        assert!(layer.backend().is_live(job));
        assert!(layer.backend().live_count() <= 2);
        layer
            .backend_mut()
            .inner_mut()
            .push_event(BackendEvent::Started(job));
        layer
            .backend_mut()
            .inner_mut()
            .push_event(BackendEvent::Finished {
                job,
                report: FinishReport::CompletedOk,
            });
        layer.poll_backend();
        assert_eq!(
            layer.terminal(job),
            Some(TerminalState::Completed(CompletedOutcome::Succeeded(
                CompletionKind::Standard
            )))
        );
        let remaining = jobs.len() - idx - 1;
        assert_eq!(layer.backend().live_count(), remaining.min(2));
        assert_eq!(layer.backend().queued_count(), remaining.saturating_sub(2));
        assert!(layer.backend().live_count() <= 2);
    }

    assert_eq!(layer.backend().max_observed_live(), 2);
    assert_eq!(layer.backend().live_count(), 0);
    assert_eq!(layer.backend().queued_count(), 0);
    assert_eq!(layer.backend().inner().submitted().len(), 6);
    assert!(layer.shutdown().is_empty());
}

#[test]
fn portable_quota_cancel_supersede_time_limit_and_shutdown_spawn_zero_queued_jobs() {
    let clock = ManualClock::new(100);
    let backend = QuotaBackend::new(
        ControllableBackend::new(),
        QuotaConfig::new(1).expect("quota 1"),
    );
    let mut layer = JobLayer::new(backend, clock.clone());
    let blocker_session = layer.open_session().expect("blocker session");
    let work_session = layer.open_session().expect("work session");
    let role = WorkerRoleConfig::Compile(CompileRoleConfig::document_default());

    let blocker = layer
        .submit_single(
            JobSpec::single(blocker_session, Versions::new(1, 1, 1)),
            role,
            JobBudget::new(1, 200),
            sample_digest(0x01),
        )
        .expect("blocker");
    layer
        .backend_mut()
        .inner_mut()
        .push_event(BackendEvent::Started(blocker));
    layer.poll_backend();

    let q1 = layer
        .submit_single(
            JobSpec::single(work_session, Versions::new(1, 1, 1)),
            role,
            JobBudget::new(1, 200),
            sample_digest(0x02),
        )
        .expect("q1");
    let q2 = layer
        .submit_single(
            JobSpec::single(work_session, Versions::new(1, 1, 1)),
            role,
            JobBudget::new(1, 200),
            sample_digest(0x03),
        )
        .expect("q2");
    let q3 = layer
        .submit_single(
            JobSpec::single(work_session, Versions::new(2, 1, 1)),
            role,
            JobBudget::new(1, 200).with_time_limit_ns(Some(500)),
            sample_digest(0x04),
        )
        .expect("q3");

    assert_eq!(layer.backend().live_count(), 1);
    assert_eq!(layer.backend().queued_count(), 3);
    assert_eq!(layer.backend().inner().submitted().len(), 1);

    // 1. Cancel q1 while queued -> zero inner spawns.
    assert_eq!(
        layer.cancel(q1, CancelReason::UserStop),
        CancelAck::Cancelled
    );
    assert_eq!(
        layer.terminal(q1),
        Some(TerminalState::Cancelled(CancelDetail {
            reason: CancelReason::UserStop,
            forced: false,
            budget_note: None,
        }))
    );
    assert!(!layer.backend().is_queued(q1));
    assert_eq!(layer.backend().queued_count(), 2);

    // 2. Supersede q2 via version advance -> zero inner spawns.
    let superseded = layer.advance_versions(work_session, Versions::new(2, 1, 1));
    assert_eq!(superseded.queued, 1);
    assert_eq!(superseded.requested, 0);
    assert_eq!(
        layer.terminal(q2),
        Some(TerminalState::Cancelled(CancelDetail {
            reason: CancelReason::Superseded,
            forced: false,
            budget_note: None,
        }))
    );
    assert!(!layer.backend().is_queued(q2));
    assert_eq!(layer.backend().queued_count(), 1);

    // 3. Submission-based time limit expires q3 while queued -> zero inner spawns.
    clock.advance_ns(500);
    layer.tick_clock();
    assert_eq!(
        layer.terminal(q3),
        Some(TerminalState::ResourceExhausted(ExhaustionDetail {
            kind: BudgetKind::Time,
            forced: false,
        }))
    );
    assert!(!layer.backend().is_queued(q3));
    assert_eq!(layer.backend().queued_count(), 0);
    assert_eq!(layer.backend().inner().submitted().len(), 1);

    // 4. Queued jobs during shutdown converge cleanly with zero inner spawns.
    let q4 = layer
        .submit_single(
            JobSpec::single(work_session, Versions::new(2, 1, 1)),
            role,
            JobBudget::new(1, 200),
            sample_digest(0x05),
        )
        .expect("q4");
    assert!(layer.backend().is_queued(q4));
    assert!(layer.shutdown().is_empty());
    assert!(layer.terminal(blocker).is_some());
    assert!(layer.terminal(q4).is_some());
    assert_eq!(layer.backend().inner().submitted().len(), 1);
}

#[test]
fn portable_interactive_session_full_lifecycle_version_policy_hang_and_crash() {
    let clock = ManualClock::new(1_000);
    let mut layer = JobLayer::new(ControllableBackend::new(), clock.clone());
    let user_session = layer.open_session().expect("user session");
    let config = ElabSessionConfig::new(JobBudget::new(1, 500), 200, 1, sample_digest(0x10));

    let mut session = InteractiveElabSession::open(
        &mut layer,
        user_session,
        Versions::new(1, 1, 1),
        config,
        InMemoryElabTransport::new(),
    )
    .expect("open session");
    assert_ne!(session.user_session(), session.worker_session());
    let w1 = session.current_worker_job().expect("worker 1");
    layer.backend_mut().push_event(BackendEvent::Started(w1));
    layer.poll_backend();

    // 1. Multiple requests reuse the same worker with zero job terminals.
    for seq in 1..=3u64 {
        let req_id = session
            .submit_request(&mut layer, format!("elaborate:{seq}"))
            .expect("submit req");
        session.transport_mut().push_response(ElabResponse {
            id: req_id,
            source_version: 1,
            kind: ElabResponseKind::Ok {
                payload: format!("ok:{seq}"),
                worker_pid: Some(4242),
                incremental_seq: seq,
            },
        });
        session.poll(&mut layer).expect("poll");
        assert_eq!(
            session.take_request_outcome(req_id),
            Some(ElabRequestOutcome::Completed {
                source_version: 1,
                payload: format!("ok:{seq}"),
                worker_pid: Some(4242),
                incremental_seq: seq,
            })
        );
    }
    assert!(session.terminated_workers().is_empty());

    // 2. Per-request cancel resolves Cancelled while keeping worker alive.
    let slow_id = session.submit_request(&mut layer, "slow").expect("slow");
    session
        .cancel_request(&mut layer, slow_id)
        .expect("cancel slow");
    assert!(session.transport().sent_cancels().contains(&slow_id));
    session.transport_mut().push_response(ElabResponse {
        id: slow_id,
        source_version: 1,
        kind: ElabResponseKind::Cancelled,
    });
    session.poll(&mut layer).expect("poll cancel");
    assert_eq!(
        session.take_request_outcome(slow_id),
        Some(ElabRequestOutcome::Cancelled)
    );
    assert_eq!(session.current_worker_job(), Some(w1));
    assert!(session.terminated_workers().is_empty());

    // 3. Source-only version advance supersedes user_session job and stale request,
    //    drops late stale response, and keeps worker w1 alive.
    let normal_job = layer
        .submit_single(
            JobSpec::single(user_session, Versions::new(1, 1, 1)),
            WorkerRoleConfig::Run(RunRoleConfig::new()),
            JobBudget::new(1, 500),
            sample_digest(0x20),
        )
        .expect("normal job");
    let stale_req = session
        .submit_request(&mut layer, "delay-stale-after-cancel")
        .expect("stale req");
    let counts = session
        .advance_versions(&mut layer, Versions::new(2, 1, 1))
        .expect("source advance");
    assert_eq!(counts.queued, 1);
    assert_eq!(
        layer.terminal(normal_job),
        Some(TerminalState::Cancelled(CancelDetail {
            reason: CancelReason::Superseded,
            forced: false,
            budget_note: None,
        }))
    );
    assert_eq!(session.current_worker_job(), Some(w1));
    session.transport_mut().push_response(ElabResponse {
        id: stale_req,
        source_version: 1,
        kind: ElabResponseKind::Ok {
            payload: "stale".to_owned(),
            worker_pid: Some(4242),
            incremental_seq: 4,
        },
    });
    session.poll(&mut layer).expect("poll stale");
    assert_eq!(
        session.take_request_outcome(stale_req),
        Some(ElabRequestOutcome::Superseded)
    );
    assert_eq!(
        session.drain_notices(),
        vec![ElabSessionNotice::StaleResponseDropped {
            request: stale_req,
            response_source_version: 1,
            current_source_version: 2,
        }]
    );

    // 4. Env change recycles worker after exact single terminal.
    session
        .advance_versions(&mut layer, Versions::new(2, 2, 1))
        .expect("env advance");
    assert_eq!(session.current_worker_job(), None);
    assert_eq!(
        session.submit_request(&mut layer, "blocked"),
        Err(ElabSessionError::Restarting)
    );
    layer.backend_mut().push_event(BackendEvent::Finished {
        job: w1,
        report: FinishReport::CompletedOk,
    });
    layer.poll_backend();
    session.poll(&mut layer).expect("poll env restart");
    let w2 = session.current_worker_job().expect("worker 2");
    assert_ne!(w2, w1);
    assert_eq!(layer.take_terminal(w1), None);
    assert_eq!(session.terminated_workers().len(), 1);
    assert_eq!(session.terminated_workers()[0].0, w1);
    assert_eq!(
        session.drain_notices(),
        vec![ElabSessionNotice::IncrementalStateLost {
            old_job: w1,
            new_job: Some(w2),
            reason: RestartReason::EnvOrSettingsChanged,
            restart_count: 0,
        }]
    );

    // 5. Settings change also recycles worker after exact single terminal.
    layer.backend_mut().push_event(BackendEvent::Started(w2));
    layer.poll_backend();
    session
        .advance_versions(&mut layer, Versions::new(2, 2, 2))
        .expect("settings advance");
    layer.backend_mut().push_event(BackendEvent::Finished {
        job: w2,
        report: FinishReport::CompletedOk,
    });
    layer.poll_backend();
    session.poll(&mut layer).expect("poll settings restart");
    let w3 = session.current_worker_job().expect("worker 3");
    assert_ne!(w3, w2);
    assert_eq!(
        session.drain_notices(),
        vec![ElabSessionNotice::IncrementalStateLost {
            old_job: w2,
            new_job: Some(w3),
            reason: RestartReason::EnvOrSettingsChanged,
            restart_count: 0,
        }]
    );

    // 6. Hung request force-kill -> automatic restart (1 of max_restarts=1).
    layer.backend_mut().push_event(BackendEvent::Started(w3));
    layer.poll_backend();
    let hang1 = session.submit_request(&mut layer, "hang").expect("hang1");
    session
        .cancel_request(&mut layer, hang1)
        .expect("cancel hang1");
    clock.advance_ns(200);
    session.poll(&mut layer).expect("poll hang1 deadline");
    assert_eq!(
        session.take_request_outcome(hang1),
        Some(ElabRequestOutcome::Cancelled)
    );
    clock.advance_ns(500);
    layer.tick_clock();
    assert!(layer.backend().force_kills().contains(&w3));
    layer.backend_mut().push_event(BackendEvent::ForcedKill(w3));
    layer.poll_backend();
    session.poll(&mut layer).expect("poll hang1 restart");
    let w4 = session.current_worker_job().expect("worker 4");
    assert_eq!(session.hang_restart_count(), 1);
    assert!(session.terminated_workers()[2].1.is_forced());
    assert_eq!(
        session.drain_notices(),
        vec![ElabSessionNotice::IncrementalStateLost {
            old_job: w3,
            new_job: Some(w4),
            reason: RestartReason::HungRequest,
            restart_count: 1,
        }]
    );

    // 7. Second hung request hits max_restarts cap -> closes without spawning w5.
    layer.backend_mut().push_event(BackendEvent::Started(w4));
    layer.poll_backend();
    let hang2 = session.submit_request(&mut layer, "hang").expect("hang2");
    session
        .cancel_request(&mut layer, hang2)
        .expect("cancel hang2");
    clock.advance_ns(200);
    session.poll(&mut layer).expect("poll hang2 deadline");
    clock.advance_ns(500);
    layer.tick_clock();
    layer.backend_mut().push_event(BackendEvent::ForcedKill(w4));
    layer.poll_backend();
    session.poll(&mut layer).expect("poll hang2 close");
    assert!(session.is_closed());
    assert_eq!(
        session.close_reason(),
        Some(SessionCloseReason::RestartLimitExceeded)
    );
    assert_eq!(session.current_worker_job(), None);
    assert_eq!(
        session.drain_notices(),
        vec![
            ElabSessionNotice::IncrementalStateLost {
                old_job: w4,
                new_job: None,
                reason: RestartReason::HungRequest,
                restart_count: 1,
            },
            ElabSessionNotice::SessionClosed {
                reason: SessionCloseReason::RestartLimitExceeded,
            },
        ]
    );
    assert_eq!(
        session.submit_request(&mut layer, "after-close"),
        Err(ElabSessionError::Closed(
            SessionCloseReason::RestartLimitExceeded
        ))
    );

    // 8. Fatal worker crash closes immediately with zero restarts.
    let mut crash_session = InteractiveElabSession::open(
        &mut layer,
        user_session,
        Versions::new(1, 1, 1),
        config,
        InMemoryElabTransport::new(),
    )
    .expect("open crash session");
    let wc = crash_session.current_worker_job().expect("wc");
    layer.backend_mut().push_event(BackendEvent::Started(wc));
    layer.poll_backend();
    let in_flight = crash_session
        .submit_request(&mut layer, "crash")
        .expect("crash req");
    layer.backend_mut().push_event(BackendEvent::Finished {
        job: wc,
        report: FinishReport::Failed(FailureReason::WorkerCrash),
    });
    layer.poll_backend();
    crash_session.poll(&mut layer).expect("poll crash");
    assert!(crash_session.is_closed());
    assert_eq!(
        crash_session.close_reason(),
        Some(SessionCloseReason::FatalWorkerExit(TerminalState::Failed(
            FailureReason::WorkerCrash
        )))
    );
    assert!(matches!(
        crash_session.take_request_outcome(in_flight),
        Some(ElabRequestOutcome::Failed(_))
    ));
    assert_eq!(crash_session.terminated_workers().len(), 1);

    // 9. User close stops cleanly with zero restarts.
    let mut close_session = InteractiveElabSession::open(
        &mut layer,
        user_session,
        Versions::new(1, 1, 1),
        config,
        InMemoryElabTransport::new(),
    )
    .expect("open close session");
    let wu = close_session.current_worker_job().expect("wu");
    layer.backend_mut().push_event(BackendEvent::Started(wu));
    layer.poll_backend();
    close_session.close(&mut layer);
    layer.backend_mut().push_event(BackendEvent::Finished {
        job: wu,
        report: FinishReport::CompletedOk,
    });
    layer.poll_backend();
    close_session.poll(&mut layer).expect("poll close");
    assert_eq!(
        close_session.close_reason(),
        Some(SessionCloseReason::UserStopped)
    );
    assert_eq!(close_session.terminated_workers().len(), 1);
    assert_eq!(
        close_session.terminated_workers()[0].1,
        TerminalState::Cancelled(CancelDetail {
            reason: CancelReason::UserStop,
            forced: false,
            budget_note: None,
        })
    );
    assert!(layer.shutdown().is_empty());
}

#[test]
fn host_elab_transport_rejects_bad_payload_symlink_oversized_and_fifo_without_blocking() {
    let mut transport = HostElabTransport::new("safety").expect("transport");
    let job = JobId::new(7).expect("job id");
    transport.begin_incarnation(job).expect("begin");
    let inc_dir = transport.active_dir().expect("active dir").to_path_buf();

    // Newline / CR / NUL payloads rejected cleanly.
    for bad in ["line1\nline2", "has\rcr", "has\0nul"] {
        let req = ElabRequest {
            id: ElabRequestId::new(1).expect("id"),
            source_version: 1,
            payload: bad.to_owned(),
        };
        assert!(transport.send_request(&req).is_err());
    }

    // Oversized (>64 KiB) response file rejected and deleted immediately.
    let big_path = inc_dir.join("resp-998.txt");
    let big_len = usize::try_from(MAX_ELAB_RESPONSE_BYTES).expect("fits usize") + 1;
    fs::write(&big_path, vec![b'x'; big_len]).expect("write oversized");
    let res = transport.poll_responses().expect("poll oversized");
    assert_eq!(res.len(), 1);
    assert!(matches!(res[0].kind, ElabResponseKind::ProtocolError(_)));
    assert!(!big_path.exists());

    #[cfg(unix)]
    {
        // Symlink response rejected without following and deleted immediately.
        let target = transport.root().join("target.txt");
        fs::write(&target, b"id=997\nsource=1\nstatus=ok\n").expect("write target");
        let sym_path = inc_dir.join("resp-997.txt");
        std::os::unix::fs::symlink(&target, &sym_path).expect("symlink");
        let sym_res = transport.poll_responses().expect("poll symlink");
        assert_eq!(sym_res.len(), 1);
        assert!(matches!(
            sym_res[0].kind,
            ElabResponseKind::ProtocolError(_)
        ));
        assert!(!sym_path.exists());

        // FIFO response rejected immediately without blocking and deleted.
        let fifo_path = inc_dir.join("resp-999.txt");
        let status = Command::new("mkfifo")
            .arg(&fifo_path)
            .status()
            .expect("mkfifo available");
        assert!(status.success(), "mkfifo failed");
        let fifo_res = transport.poll_responses().expect("poll fifo");
        assert_eq!(fifo_res.len(), 1);
        assert!(matches!(
            fifo_res[0].kind,
            ElabResponseKind::ProtocolError(_)
        ));
        assert!(!fifo_path.exists());
    }

    transport.finish_incarnation(job);
    assert!(!inc_dir.exists());
    transport.cleanup().expect("cleanup");
    assert!(!transport.root().exists());
}

#[test]
fn portable_quota_stop_queued_does_not_backfill_during_batch_shutdown_or_advance() {
    let role = WorkerRoleConfig::Compile(CompileRoleConfig::document_default());
    let budget = JobBudget::new(1, 200);

    // Case 1: layer.shutdown() while slot-holder is live in inner (not yet Started) + 3 queued.
    {
        let mut layer = JobLayer::new(
            QuotaBackend::new(
                ControllableBackend::new(),
                QuotaConfig::new(1).expect("quota 1"),
            ),
            ManualClock::new(0),
        );
        let session = layer.open_session().expect("session");
        for i in 0..4u8 {
            let _ = layer
                .submit_single(
                    JobSpec::single(session, Versions::new(1, 0, 0)),
                    role,
                    budget,
                    sample_digest(i),
                )
                .expect("submit");
        }
        assert_eq!(layer.backend().inner().submitted().len(), 1);
        assert_eq!(layer.backend().queued_count(), 3);
        assert!(layer.shutdown().is_empty());
        assert_eq!(layer.backend().inner().submitted().len(), 1);
    }

    // Case 2: layer.advance_versions() while slot-holder is live in inner (not yet Started) + 3 queued.
    {
        let mut layer = JobLayer::new(
            QuotaBackend::new(
                ControllableBackend::new(),
                QuotaConfig::new(1).expect("quota 1"),
            ),
            ManualClock::new(0),
        );
        let session = layer.open_session().expect("session");
        for i in 0..4u8 {
            let _ = layer
                .submit_single(
                    JobSpec::single(session, Versions::new(1, 0, 0)),
                    role,
                    budget,
                    sample_digest(i),
                )
                .expect("submit");
        }
        assert_eq!(layer.backend().inner().submitted().len(), 1);
        let counts = layer.advance_versions(session, Versions::new(2, 0, 0));
        assert_eq!(counts.queued, 4);
        assert_eq!(counts.requested, 0);
        assert_eq!(layer.backend().inner().submitted().len(), 1);
        assert_eq!(layer.backend().queued_count(), 0);
        assert!(layer.shutdown().is_empty());
    }
}

#[test]
fn portable_invalid_caller_request_preserves_running_session() {
    let clock = ManualClock::new(0);
    let mut layer = JobLayer::new(ControllableBackend::new(), clock);
    let user_session = layer.open_session().expect("user session");
    let cfg = ElabSessionConfig::new(JobBudget::new(1, 500), 200, 1, sample_digest(0x70));
    let mut session = InteractiveElabSession::open(
        &mut layer,
        user_session,
        Versions::new(1, 1, 1),
        cfg,
        InMemoryElabTransport::new(),
    )
    .expect("open");
    let w1 = session.current_worker_job().expect("w1");
    layer.backend_mut().push_event(BackendEvent::Started(w1));
    layer.poll_backend();

    let oversized = "a".repeat(MAX_ELAB_REQUEST_PAYLOAD_BYTES + 1);
    for bad in ["line1\nline2", "has\rcr", "has\0nul", oversized.as_str()] {
        assert!(matches!(
            session.submit_request(&mut layer, bad),
            Err(ElabSessionError::InvalidRequest(_))
        ));
    }
    assert_eq!(session.current_worker_job(), Some(w1));
    assert!(!session.is_closed());
    assert!(session.transport().sent_requests().is_empty());

    // Subsequent valid request still succeeds on the same active worker.
    let ok_id = session
        .submit_request(&mut layer, "elaborate:after-invalid")
        .expect("valid request");
    session.transport_mut().push_response(ElabResponse {
        id: ok_id,
        source_version: 1,
        kind: ElabResponseKind::Ok {
            payload: "ok".to_owned(),
            worker_pid: None,
            incremental_seq: 1,
        },
    });
    session.poll(&mut layer).expect("poll");
    assert!(matches!(
        session.take_request_outcome(ok_id),
        Some(ElabRequestOutcome::Completed { .. })
    ));
    assert!(layer.shutdown().is_empty());
}

#[test]
fn portable_queued_worker_defers_cancel_grace_until_running() {
    let clock = ManualClock::new(1_000);
    let backend = QuotaBackend::new(
        ControllableBackend::new(),
        QuotaConfig::new(1).expect("quota 1"),
    );
    let mut layer = JobLayer::new(backend, clock.clone());
    let blocker_session = layer.open_session().expect("blocker session");
    let user_session = layer.open_session().expect("user session");

    let blocker = layer
        .submit_single(
            JobSpec::single(blocker_session, Versions::new(1, 1, 1)),
            WorkerRoleConfig::Run(RunRoleConfig::new()),
            JobBudget::new(1, 500),
            sample_digest(0x71),
        )
        .expect("blocker");
    layer
        .backend_mut()
        .inner_mut()
        .push_event(BackendEvent::Started(blocker));
    layer.poll_backend();
    assert_eq!(layer.machine().phase(blocker), Some(JobPhase::Running));

    // Interactive session worker starts queued behind the blocker.
    let cfg = ElabSessionConfig::new(JobBudget::new(1, 500), 200, 1, sample_digest(0x72));
    let mut session = InteractiveElabSession::open(
        &mut layer,
        user_session,
        Versions::new(1, 1, 1),
        cfg,
        InMemoryElabTransport::new(),
    )
    .expect("open");
    let w1 = session.current_worker_job().expect("w1");
    assert_eq!(layer.machine().phase(w1), Some(JobPhase::Queued));

    // Test both user cancel_request and source-only advance_versions while queued.
    let r_user = session
        .submit_request(&mut layer, "slow-u")
        .expect("r_user");
    let r_sup = session.submit_request(&mut layer, "slow-s").expect("r_sup");
    session
        .cancel_request(&mut layer, r_user)
        .expect("cancel r_user");
    session
        .advance_versions(&mut layer, Versions::new(2, 1, 1))
        .expect("source advance");
    assert_eq!(session.next_cancel_deadline_ns(), None);

    // Advancing clock well past request_cancel_grace_ns * 3 while queued must NOT restart worker.
    clock.advance_ns(200 * 3);
    session.poll(&mut layer).expect("poll while queued");
    assert_eq!(session.current_worker_job(), Some(w1));
    assert_eq!(session.hang_restart_count(), 0);
    assert!(session.terminated_workers().is_empty());
    assert_eq!(layer.machine().phase(w1), Some(JobPhase::Queued));

    // Let blocker finish so w1 dispatches and starts Running.
    layer
        .backend_mut()
        .inner_mut()
        .push_event(BackendEvent::Finished {
            job: blocker,
            report: FinishReport::CompletedOk,
        });
    layer.poll_backend();
    layer
        .backend_mut()
        .inner_mut()
        .push_event(BackendEvent::Started(w1));
    layer.poll_backend();
    assert_eq!(layer.machine().phase(w1), Some(JobPhase::Running));

    // First poll while Running arms the deadline (now + 200) without expiring immediately.
    session.poll(&mut layer).expect("poll arms grace");
    assert_eq!(
        session.next_cancel_deadline_ns(),
        Some(clock.current_ns() + 200)
    );
    assert_eq!(session.current_worker_job(), Some(w1));

    // Advancing by request_cancel_grace_ns now expires and triggers HungRequest restart.
    clock.advance_ns(200);
    session.poll(&mut layer).expect("poll expires grace");
    assert_eq!(session.current_worker_job(), None);
    assert_eq!(
        session.take_request_outcome(r_user),
        Some(ElabRequestOutcome::Cancelled)
    );
    assert_eq!(
        session.take_request_outcome(r_sup),
        Some(ElabRequestOutcome::Superseded)
    );
    assert!(layer.shutdown().is_empty());
}

#[test]
fn portable_response_framing_and_state_loopholes_trigger_protocol_error() {
    let cfg = ElabSessionConfig::new(JobBudget::new(1, 500), 200, 2, sample_digest(0x73));

    // (a) InFlight Ok with wrong source_version -> ProtocolError.
    {
        let mut layer = JobLayer::new(ControllableBackend::new(), ManualClock::new(0));
        let us = layer.open_session().expect("us");
        let mut session = InteractiveElabSession::open(
            &mut layer,
            us,
            Versions::new(1, 1, 1),
            cfg,
            InMemoryElabTransport::new(),
        )
        .expect("open");
        let w = session.current_worker_job().expect("w");
        layer.backend_mut().push_event(BackendEvent::Started(w));
        layer.poll_backend();
        let req = session.submit_request(&mut layer, "elab").expect("req");
        session.transport_mut().push_response(ElabResponse {
            id: req,
            source_version: 99,
            kind: ElabResponseKind::Ok {
                payload: "bad".to_owned(),
                worker_pid: None,
                incremental_seq: 1,
            },
        });
        session.poll(&mut layer).expect("poll");
        assert!(matches!(
            session.take_request_outcome(req),
            Some(ElabRequestOutcome::Failed(_))
        ));
        layer.backend_mut().push_event(BackendEvent::Finished {
            job: w,
            report: FinishReport::CompletedOk,
        });
        layer.poll_backend();
        session.poll(&mut layer).expect("poll close");
        assert_eq!(
            session.close_reason(),
            Some(SessionCloseReason::ProtocolError)
        );
        assert_eq!(session.terminated_workers().len(), 1);
    }

    // (b) InFlight unsolicited Cancelled -> ProtocolError.
    {
        let mut layer = JobLayer::new(ControllableBackend::new(), ManualClock::new(0));
        let us = layer.open_session().expect("us");
        let mut session = InteractiveElabSession::open(
            &mut layer,
            us,
            Versions::new(1, 1, 1),
            cfg,
            InMemoryElabTransport::new(),
        )
        .expect("open");
        let w = session.current_worker_job().expect("w");
        layer.backend_mut().push_event(BackendEvent::Started(w));
        layer.poll_backend();
        let req = session.submit_request(&mut layer, "elab").expect("req");
        session.transport_mut().push_response(ElabResponse {
            id: req,
            source_version: 1,
            kind: ElabResponseKind::Cancelled,
        });
        session.poll(&mut layer).expect("poll");
        assert!(matches!(
            session.take_request_outcome(req),
            Some(ElabRequestOutcome::Failed(_))
        ));
        layer.backend_mut().push_event(BackendEvent::Finished {
            job: w,
            report: FinishReport::CompletedOk,
        });
        layer.poll_backend();
        session.poll(&mut layer).expect("poll close");
        assert_eq!(
            session.close_reason(),
            Some(SessionCloseReason::ProtocolError)
        );
    }

    // (c) resp-5.txt with body id=6 -> ProtocolError; (d) missing trailing '\n' -> ProtocolError.
    {
        let mut transport = HostElabTransport::new("framing").expect("transport");
        let job = JobId::new(1).expect("id");
        transport.begin_incarnation(job).expect("begin");
        let inc_dir = transport.active_dir().expect("dir").to_path_buf();

        fs::write(
            inc_dir.join("resp-5.txt"),
            b"id=6\nsource=1\nstatus=ok\npayload=x\n",
        )
        .expect("write mismatch");
        let r1 = transport.poll_responses().expect("poll mismatch");
        assert_eq!(r1.len(), 1);
        assert!(matches!(
            &r1[0].kind,
            ElabResponseKind::ProtocolError(msg) if msg.contains("filename id")
        ));

        fs::write(
            inc_dir.join("resp-7.txt"),
            b"id=7\nsource=1\nstatus=ok\npayload=no-newline",
        )
        .expect("write unterminated");
        let r2 = transport.poll_responses().expect("poll unterminated");
        assert_eq!(r2.len(), 1);
        assert!(matches!(
            &r2[0].kind,
            ElabResponseKind::ProtocolError(msg) if msg.contains("trailing newline")
        ));

        transport.finish_incarnation(job);
        transport.cleanup().expect("cleanup");
    }
}

#[test]
fn portable_advance_versions_during_restarting_and_partial_regression_merge() {
    let mut layer = JobLayer::new(ControllableBackend::new(), ManualClock::new(0));
    let user_session = layer.open_session().expect("user session");
    let cfg = ElabSessionConfig::new(JobBudget::new(1, 500), 200, 1, sample_digest(0x74));
    let mut session = InteractiveElabSession::open(
        &mut layer,
        user_session,
        Versions::new(2, 1, 1),
        cfg,
        InMemoryElabTransport::new(),
    )
    .expect("open");
    let w1 = session.current_worker_job().expect("w1");
    layer.backend_mut().push_event(BackendEvent::Started(w1));
    layer.poll_backend();

    // Partially regressed triple (1, 2, 1) against current (2, 1, 1) merges to (2, 2, 1)
    // and supersedes an existing (2, 1, 1) normal job cleanly.
    let normal_v211 = layer
        .submit_single(
            JobSpec::single(user_session, Versions::new(2, 1, 1)),
            WorkerRoleConfig::Run(RunRoleConfig::new()),
            JobBudget::new(1, 500),
            sample_digest(0x75),
        )
        .expect("normal v211");
    let counts1 = session
        .advance_versions(&mut layer, Versions::new(1, 2, 1))
        .expect("merged env advance");
    assert_eq!(counts1.queued, 1);
    assert_eq!(session.versions(), Versions::new(2, 2, 1));
    assert_eq!(
        layer.terminal(normal_v211),
        Some(TerminalState::Cancelled(CancelDetail {
            reason: CancelReason::Superseded,
            forced: false,
            budget_note: None,
        }))
    );
    assert_eq!(session.current_worker_job(), None);

    // Calling advance_versions while Restarting succeeds, supersedes a normal job,
    // and spawns the replacement worker with the latest merged versions.
    let normal_during_restart = layer
        .submit_single(
            JobSpec::single(user_session, Versions::new(2, 2, 1)),
            WorkerRoleConfig::Run(RunRoleConfig::new()),
            JobBudget::new(1, 500),
            sample_digest(0x76),
        )
        .expect("normal during restart");
    let counts2 = session
        .advance_versions(&mut layer, Versions::new(3, 2, 4))
        .expect("advance while restarting");
    assert_eq!(counts2.queued, 1);
    assert_eq!(session.versions(), Versions::new(3, 2, 4));
    assert!(matches!(
        layer.terminal(normal_during_restart),
        Some(TerminalState::Cancelled(CancelDetail {
            reason: CancelReason::Superseded,
            ..
        }))
    ));

    layer.backend_mut().push_event(BackendEvent::Finished {
        job: w1,
        report: FinishReport::CompletedOk,
    });
    layer.poll_backend();
    session.poll(&mut layer).expect("complete restart");
    let w2 = session.current_worker_job().expect("w2");
    assert_ne!(w2, w1);
    assert_eq!(layer.machine().versions(w2), Some(Versions::new(3, 2, 4)));
    assert!(layer.shutdown().is_empty());
}

#[test]
fn portable_restart_begin_incarnation_failure_closes_with_launch_failed() {
    struct FailSecondIncarnation {
        calls: usize,
    }

    impl ElabTransport for FailSecondIncarnation {
        fn begin_incarnation(&mut self, _job: JobId) -> Result<(), String> {
            self.calls += 1;
            if self.calls >= 2 {
                Err("incarnation dir failure".to_owned())
            } else {
                Ok(())
            }
        }

        fn finish_incarnation(&mut self, _job: JobId) {}

        fn send_request(&mut self, _req: &ElabRequest) -> Result<(), String> {
            Ok(())
        }

        fn send_cancel(&mut self, _id: ElabRequestId) -> Result<(), String> {
            Ok(())
        }

        fn send_graceful_shutdown(&mut self) -> Result<(), String> {
            Ok(())
        }

        fn poll_responses(&mut self) -> Result<Vec<ElabResponse>, String> {
            Ok(Vec::new())
        }
    }

    let mut layer = JobLayer::new(ControllableBackend::new(), ManualClock::new(0));
    let us = layer.open_session().expect("us");
    let cfg = ElabSessionConfig::new(JobBudget::new(1, 500), 200, 1, sample_digest(0x7b));
    let mut session = InteractiveElabSession::open(
        &mut layer,
        us,
        Versions::new(1, 1, 1),
        cfg,
        FailSecondIncarnation { calls: 0 },
    )
    .expect("open");
    let w1 = session.current_worker_job().expect("w1");
    layer.backend_mut().push_event(BackendEvent::Started(w1));
    layer.poll_backend();

    session
        .advance_versions(&mut layer, Versions::new(1, 2, 1))
        .expect("env advance");
    layer.backend_mut().push_event(BackendEvent::Finished {
        job: w1,
        report: FinishReport::CompletedOk,
    });
    layer.poll_backend();
    assert!(matches!(
        session.poll(&mut layer),
        Err(ElabSessionError::Transport(_))
    ));
    assert_eq!(
        session.close_reason(),
        Some(SessionCloseReason::LaunchFailed)
    );
    assert_eq!(session.terminated_workers().len(), 2);
    assert!(layer.shutdown().is_empty());
}

#[test]
fn portable_host_transport_bounds_cleanup_errors_and_cancel_response_race() {
    // 1. Scan entry bound (>256 entries) and response count bound (>64 responses) -> ProtocolError.
    {
        let mut layer = JobLayer::new(ControllableBackend::new(), ManualClock::new(0));
        let us = layer.open_session().expect("us");
        let cfg = ElabSessionConfig::new(JobBudget::new(1, 500), 200, 1, sample_digest(0x77));
        let transport = HostElabTransport::new("scan-limit").expect("transport");
        let mut session =
            InteractiveElabSession::open(&mut layer, us, Versions::new(1, 1, 1), cfg, transport)
                .expect("open");
        let w = session.current_worker_job().expect("w");
        layer.backend_mut().push_event(BackendEvent::Started(w));
        layer.poll_backend();

        let inc_dir = session.transport().active_dir().expect("dir").to_path_buf();
        for i in 0..=MAX_ELAB_SCAN_ENTRIES {
            fs::write(inc_dir.join(format!("junk-{i}.txt")), b"x").expect("write junk");
        }
        session.poll(&mut layer).expect("poll scan overflow");
        layer.backend_mut().push_event(BackendEvent::Finished {
            job: w,
            report: FinishReport::CompletedOk,
        });
        layer.poll_backend();
        session.poll(&mut layer).expect("poll close");
        assert_eq!(
            session.close_reason(),
            Some(SessionCloseReason::ProtocolError)
        );
    }

    {
        let mut layer = JobLayer::new(ControllableBackend::new(), ManualClock::new(0));
        let us = layer.open_session().expect("us");
        let cfg = ElabSessionConfig::new(JobBudget::new(1, 500), 200, 1, sample_digest(0x78));
        let transport = HostElabTransport::new("resp-limit").expect("transport");
        let mut session =
            InteractiveElabSession::open(&mut layer, us, Versions::new(1, 1, 1), cfg, transport)
                .expect("open");
        let w = session.current_worker_job().expect("w");
        layer.backend_mut().push_event(BackendEvent::Started(w));
        layer.poll_backend();

        let inc_dir = session.transport().active_dir().expect("dir").to_path_buf();
        for i in 1..=(MAX_ELAB_RESPONSES_PER_POLL + 1) {
            fs::write(
                inc_dir.join(format!("resp-{i}.txt")),
                format!("id={i}\nsource=1\nstatus=ok\npayload=x\n"),
            )
            .expect("write resp");
        }
        session.poll(&mut layer).expect("poll resp overflow");
        layer.backend_mut().push_event(BackendEvent::Finished {
            job: w,
            report: FinishReport::CompletedOk,
        });
        layer.poll_backend();
        session.poll(&mut layer).expect("poll close");
        assert_eq!(
            session.close_reason(),
            Some(SessionCloseReason::ProtocolError)
        );
    }

    // 2. Cancel-vs-response race: coordinator deletes leftover cancel-<id>.txt on settlement.
    {
        let mut layer = JobLayer::new(ControllableBackend::new(), ManualClock::new(0));
        let us = layer.open_session().expect("us");
        let cfg = ElabSessionConfig::new(JobBudget::new(1, 500), 200, 1, sample_digest(0x79));
        let transport = HostElabTransport::new("cancel-race").expect("transport");
        let mut session =
            InteractiveElabSession::open(&mut layer, us, Versions::new(1, 1, 1), cfg, transport)
                .expect("open");
        let w = session.current_worker_job().expect("w");
        layer.backend_mut().push_event(BackendEvent::Started(w));
        layer.poll_backend();

        let inc_dir = session.transport().active_dir().expect("dir").to_path_buf();
        let req_id = session.submit_request(&mut layer, "race").expect("submit");
        session
            .cancel_request(&mut layer, req_id)
            .expect("cancel req");
        let cancel_path = inc_dir.join(format!("cancel-{}.txt", req_id.get()));
        assert!(cancel_path.exists());
        fs::write(
            inc_dir.join(format!("resp-{}.txt", req_id.get())),
            format!("id={}\nsource=1\nstatus=ok\npayload=late\n", req_id.get()),
        )
        .expect("write ok resp");
        session.poll(&mut layer).expect("poll race");
        assert_eq!(
            session.take_request_outcome(req_id),
            Some(ElabRequestOutcome::Cancelled)
        );
        assert!(
            !cancel_path.exists(),
            "leftover cancel file must be swept on request settlement"
        );
        assert!(layer.shutdown().is_empty());
    }
}

#[cfg(unix)]
#[test]
fn unix_host_transport_write_atomic_chmod_and_incarnation_cleanup_errors() {
    let cfg = ElabSessionConfig::new(JobBudget::new(1, 500), 200, 1, sample_digest(0x7a));

    // 1. Pre-planted req-1.txt.tmp symlink (sentinel untouched) -> ProtocolError.
    {
        let mut layer = JobLayer::new(ControllableBackend::new(), ManualClock::new(0));
        let us = layer.open_session().expect("us");
        let transport = HostElabTransport::new("tmp-sym").expect("transport");
        let sentinel = transport.root().join("sentinel.txt");
        fs::write(&sentinel, b"UNTOUCHED").expect("write sentinel");
        let mut session =
            InteractiveElabSession::open(&mut layer, us, Versions::new(1, 1, 1), cfg, transport)
                .expect("open");
        let w = session.current_worker_job().expect("w");
        layer.backend_mut().push_event(BackendEvent::Started(w));
        layer.poll_backend();

        let inc_dir = session.transport().active_dir().expect("dir").to_path_buf();
        std::os::unix::fs::symlink(&sentinel, inc_dir.join("req-1.txt.tmp")).expect("symlink");
        assert!(matches!(
            session.submit_request(&mut layer, "hello"),
            Err(ElabSessionError::Transport(_))
        ));
        assert_eq!(fs::read(&sentinel).expect("read sentinel"), b"UNTOUCHED");
        layer.backend_mut().push_event(BackendEvent::Finished {
            job: w,
            report: FinishReport::CompletedOk,
        });
        layer.poll_backend();
        session.poll(&mut layer).expect("poll close");
        assert_eq!(
            session.close_reason(),
            Some(SessionCloseReason::ProtocolError)
        );
    }

    // 2. Pre-planted req-1.txt.tmp FIFO -> fails immediately without blocking -> ProtocolError.
    {
        let mut layer = JobLayer::new(ControllableBackend::new(), ManualClock::new(0));
        let us = layer.open_session().expect("us");
        let transport = HostElabTransport::new("tmp-fifo").expect("transport");
        let mut session =
            InteractiveElabSession::open(&mut layer, us, Versions::new(1, 1, 1), cfg, transport)
                .expect("open");
        let w = session.current_worker_job().expect("w");
        layer.backend_mut().push_event(BackendEvent::Started(w));
        layer.poll_backend();

        let inc_dir = session.transport().active_dir().expect("dir").to_path_buf();
        let status = Command::new("mkfifo")
            .arg(inc_dir.join("req-1.txt.tmp"))
            .status()
            .expect("mkfifo");
        assert!(status.success());
        assert!(matches!(
            session.submit_request(&mut layer, "hello"),
            Err(ElabSessionError::Transport(_))
        ));
        layer.backend_mut().push_event(BackendEvent::Finished {
            job: w,
            report: FinishReport::CompletedOk,
        });
        layer.poll_backend();
        session.poll(&mut layer).expect("poll close");
        assert_eq!(
            session.close_reason(),
            Some(SessionCloseReason::ProtocolError)
        );
    }

    // 3. chmod 0o000 during poll, cancel_request, and source-only advance_versions -> ProtocolError.
    for mode in ["poll", "cancel", "advance"] {
        let mut layer = JobLayer::new(ControllableBackend::new(), ManualClock::new(0));
        let us = layer.open_session().expect("us");
        let transport = HostElabTransport::new(&format!("chmod-{mode}")).expect("transport");
        let mut session =
            InteractiveElabSession::open(&mut layer, us, Versions::new(1, 1, 1), cfg, transport)
                .expect("open");
        let w = session.current_worker_job().expect("w");
        layer.backend_mut().push_event(BackendEvent::Started(w));
        layer.poll_backend();

        let req = session.submit_request(&mut layer, "work").expect("req");
        let inc_dir = session.transport().active_dir().expect("dir").to_path_buf();
        let guard = ModeGuard::set(&inc_dir, 0o000, 0o700);
        match mode {
            "poll" => session.poll(&mut layer).expect("poll handles io error"),
            "cancel" => assert!(matches!(
                session.cancel_request(&mut layer, req),
                Err(ElabSessionError::Transport(_))
            )),
            "advance" => assert!(matches!(
                session.advance_versions(&mut layer, Versions::new(2, 1, 1)),
                Err(ElabSessionError::Transport(_))
            )),
            _ => unreachable!(),
        }
        assert!(matches!(
            session.take_request_outcome(req),
            Some(ElabRequestOutcome::Failed(_))
        ));

        // Even while dir stays unreadable, poll() still consumes the worker's single terminal!
        layer.backend_mut().push_event(BackendEvent::Finished {
            job: w,
            report: FinishReport::CompletedOk,
        });
        layer.poll_backend();
        session.poll(&mut layer).expect("poll converges to closed");
        assert_eq!(
            session.close_reason(),
            Some(SessionCloseReason::ProtocolError)
        );
        assert_eq!(session.terminated_workers().len(), 1);
        drop(guard);
    }

    // 4. 0o500 incarnation dir blocks remove_file on consumed resp -> ProtocolError (no loop).
    {
        let mut layer = JobLayer::new(ControllableBackend::new(), ManualClock::new(0));
        let us = layer.open_session().expect("us");
        let transport = HostElabTransport::new("ro-remove").expect("transport");
        let mut session =
            InteractiveElabSession::open(&mut layer, us, Versions::new(1, 1, 1), cfg, transport)
                .expect("open");
        let w = session.current_worker_job().expect("w");
        layer.backend_mut().push_event(BackendEvent::Started(w));
        layer.poll_backend();

        let req = session.submit_request(&mut layer, "work").expect("req");
        let inc_dir = session.transport().active_dir().expect("dir").to_path_buf();
        fs::write(
            inc_dir.join(format!("resp-{}.txt", req.get())),
            format!("id={}\nsource=1\nstatus=ok\npayload=x\n", req.get()),
        )
        .expect("write resp");
        let guard = ModeGuard::set(&inc_dir, 0o500, 0o700);
        session.poll(&mut layer).expect("poll handles remove error");
        layer.backend_mut().push_event(BackendEvent::Finished {
            job: w,
            report: FinishReport::CompletedOk,
        });
        layer.poll_backend();
        session.poll(&mut layer).expect("poll closes");
        assert_eq!(
            session.close_reason(),
            Some(SessionCloseReason::ProtocolError)
        );
        drop(guard);
    }

    // 5. finish_incarnation on 0o500 non-empty subdir records incarnation_cleanup_errors().
    {
        let mut transport = HostElabTransport::new("cleanup-err").expect("transport");
        let job = JobId::new(9).expect("job");
        transport.begin_incarnation(job).expect("begin");
        let inc_dir = transport.active_dir().expect("dir").to_path_buf();
        let locked_sub = inc_dir.join("locked");
        fs::create_dir(&locked_sub).expect("mkdir locked");
        fs::write(locked_sub.join("held.txt"), b"held").expect("write held");
        let guard = ModeGuard::set(&locked_sub, 0o500, 0o700);
        transport.finish_incarnation(job);
        assert_eq!(transport.incarnation_cleanup_errors().len(), 1);
        assert_eq!(transport.incarnation_cleanup_errors()[0].0, job);
        drop(guard);
        transport.cleanup().expect("cleanup");
    }
}

#[test]
fn portable_quota_submit_does_not_jump_fifo_after_stop_queued() {
    let mut layer = JobLayer::new(
        QuotaBackend::new(
            ControllableBackend::new(),
            QuotaConfig::new(1).expect("quota 1"),
        ),
        ManualClock::new(0),
    );
    let s1 = layer.open_session().expect("s1");
    let s2 = layer.open_session().expect("s2");
    let role = WorkerRoleConfig::Run(RunRoleConfig::new());
    let budget = JobBudget::new(1, 200);

    let job_a = layer
        .submit_single(
            JobSpec::single(s1, Versions::new(1, 0, 0)),
            role,
            budget,
            sample_digest(0x81),
        )
        .expect("a");
    let job_b = layer
        .submit_single(
            JobSpec::single(s2, Versions::new(1, 0, 0)),
            role,
            budget,
            sample_digest(0x82),
        )
        .expect("b");
    assert!(layer.backend().is_live(job_a));
    assert!(layer.backend().is_queued(job_b));

    // Cancel A before Started -> stop_queued frees slot without eager backfill.
    assert_eq!(
        layer.cancel(job_a, CancelReason::UserStop),
        CancelAck::Cancelled
    );
    assert_eq!(layer.backend().live_count(), 0);
    assert_eq!(layer.backend().queued_count(), 1);
    assert!(layer.backend().is_queued(job_b));

    // Submitting C before poll_backend must queue behind B instead of jumping FIFO.
    let job_c = layer
        .submit_single(
            JobSpec::single(s1, Versions::new(1, 0, 0)),
            role,
            budget,
            sample_digest(0x83),
        )
        .expect("c");
    assert_eq!(layer.backend().live_count(), 0);
    assert_eq!(layer.backend().queued_count(), 2);
    assert!(layer.backend().is_queued(job_b));
    assert!(layer.backend().is_queued(job_c));
    assert_eq!(layer.backend().inner().submitted().len(), 1);

    // Poll backfills B first while C stays queued.
    layer.poll_backend();
    assert!(layer.backend().is_live(job_b));
    assert!(layer.backend().is_queued(job_c));
    assert_eq!(layer.backend().live_count(), 1);
    assert_eq!(layer.backend().queued_count(), 1);
    assert!(layer.shutdown().is_empty());
}

#[test]
fn portable_session_env_restart_before_started_queues_behind_fifo_waiter() {
    let mut layer = JobLayer::new(
        QuotaBackend::new(
            ControllableBackend::new(),
            QuotaConfig::new(1).expect("quota 1"),
        ),
        ManualClock::new(0),
    );
    let user_s = layer.open_session().expect("user_s");
    let other_s = layer.open_session().expect("other_s");
    let cfg = ElabSessionConfig::new(JobBudget::new(1, 500), 200, 1, sample_digest(0x84));

    let mut elab = InteractiveElabSession::open(
        &mut layer,
        user_s,
        Versions::new(1, 1, 1),
        cfg,
        InMemoryElabTransport::new(),
    )
    .expect("open");
    let worker_a = elab.current_worker_job().expect("worker_a");
    let waiter_b = layer
        .submit_single(
            JobSpec::single(other_s, Versions::new(1, 1, 1)),
            WorkerRoleConfig::Run(RunRoleConfig::new()),
            JobBudget::new(1, 500),
            sample_digest(0x85),
        )
        .expect("waiter_b");
    assert!(layer.backend().is_live(worker_a));
    assert!(layer.backend().is_queued(waiter_b));

    // Env change before Started cancels worker_a via stop_queued (immediately terminal).
    elab.advance_versions(&mut layer, Versions::new(1, 2, 1))
        .expect("env advance");
    elab.poll(&mut layer).expect("poll spawns replacement");
    let worker_a2 = elab.current_worker_job().expect("worker_a2");
    assert_ne!(worker_a2, worker_a);
    assert!(layer.backend().is_queued(worker_a2));
    assert_eq!(layer.backend().live_count(), 0);
    assert_eq!(layer.backend().queued_count(), 2);

    // Next poll dispatches FIFO waiter B ahead of replacement worker A2.
    layer.poll_backend();
    assert!(layer.backend().is_live(waiter_b));
    assert!(layer.backend().is_queued(worker_a2));
    assert!(layer.shutdown().is_empty());
}

#[test]
fn portable_quota_stop_queued_reclaims_slot_and_backfills_on_poll() {
    let mut layer = JobLayer::new(
        QuotaBackend::new(
            ControllableBackend::new(),
            QuotaConfig::new(1).expect("quota 1"),
        ),
        ManualClock::new(0),
    );
    let s1 = layer.open_session().expect("s1");
    let s2 = layer.open_session().expect("s2");
    let role = WorkerRoleConfig::Run(RunRoleConfig::new());
    let budget = JobBudget::new(1, 200);

    let job_a = layer
        .submit_single(
            JobSpec::single(s1, Versions::new(1, 0, 0)),
            role,
            budget,
            sample_digest(0x86),
        )
        .expect("a");
    let job_b = layer
        .submit_single(
            JobSpec::single(s2, Versions::new(1, 0, 0)),
            role,
            budget,
            sample_digest(0x87),
        )
        .expect("b");

    assert_eq!(
        layer.cancel(job_a, CancelReason::UserStop),
        CancelAck::Cancelled
    );
    assert_eq!(layer.backend().live_count(), 0);
    assert_eq!(layer.backend().queued_count(), 1);
    assert_eq!(layer.backend().inner().submitted().len(), 1);
    assert_eq!(layer.backend().inner().submitted()[0].id, job_a);

    layer.poll_backend();
    assert_eq!(layer.backend().live_count(), 1);
    assert_eq!(layer.backend().queued_count(), 0);
    assert!(layer.backend().is_live(job_b));
    assert_eq!(layer.backend().inner().submitted().len(), 2);
    assert_eq!(layer.backend().inner().submitted()[1].id, job_b);
    assert!(layer.shutdown().is_empty());
}

#[test]
fn portable_quota_backend_direct_contract_force_kill_wait_and_shutdown() {
    let mk_req = |raw: u8| {
        BackendJobRequest::new(
            JobId::new(u64::from(raw)).expect("job id"),
            SessionId::new(1).expect("session id"),
            Versions::new(1, 0, 0),
            WorkerRoleConfig::Run(RunRoleConfig::new()),
            JobBudget::new(1, 200),
            sample_digest(raw),
            1,
        )
    };

    // 1. wait_next_event backfills after stop_queued frees the live slot.
    let mut qb = QuotaBackend::new(
        ControllableBackend::new(),
        QuotaConfig::new(1).expect("quota 1"),
    );
    let a = mk_req(1);
    let b = mk_req(2);
    let c = mk_req(3);
    let d = mk_req(4);
    let e = mk_req(5);
    qb.submit(a);
    qb.submit(b);
    qb.submit(c);
    qb.stop_queued(a.id);
    assert_eq!(qb.live_count(), 0);
    assert_eq!(qb.queued_count(), 2);
    assert_eq!(qb.wait_next_event(Some(0)), None);
    assert!(qb.is_live(b.id));
    assert!(qb.is_queued(c.id));
    assert_eq!(qb.inner().submitted().len(), 2);

    // 2. force_kill on queued job emits ForcedKill with zero inner submission.
    qb.force_kill(c.id);
    assert!(!qb.is_queued(c.id));
    assert_eq!(qb.try_next_event(), Some(BackendEvent::ForcedKill(c.id)));
    assert_eq!(qb.inner().submitted().len(), 2);

    // 3. Direct shutdown drains all queued jobs in order with ForcedKill events.
    qb.submit(d);
    qb.submit(e);
    assert_eq!(qb.queued_count(), 2);
    qb.shutdown();
    assert_eq!(qb.try_next_event(), Some(BackendEvent::ForcedKill(d.id)));
    assert_eq!(qb.try_next_event(), Some(BackendEvent::ForcedKill(e.id)));
    assert_eq!(qb.try_next_event(), Some(BackendEvent::ForcedKill(b.id)));
    assert_eq!(qb.inner().submitted().len(), 2);

    // 4. submit after shutdown emits ForcedKill with zero inner submission.
    let late = mk_req(6);
    qb.submit(late);
    assert_eq!(qb.try_next_event(), Some(BackendEvent::ForcedKill(late.id)));
    assert_eq!(qb.inner().submitted().len(), 2);
}

#[test]
fn portable_in_flight_limit_is_non_fatal_and_recovers_after_settlement() {
    let mut layer = JobLayer::new(ControllableBackend::new(), ManualClock::new(0));
    let us = layer.open_session().expect("us");
    let cfg = ElabSessionConfig::new(JobBudget::new(1, 500), 200, 1, sample_digest(0x88));
    let mut elab = InteractiveElabSession::open(
        &mut layer,
        us,
        Versions::new(1, 1, 1),
        cfg,
        InMemoryElabTransport::new(),
    )
    .expect("open");
    let w1 = elab.current_worker_job().expect("w1");
    layer.backend_mut().push_event(BackendEvent::Started(w1));
    layer.poll_backend();

    let mut ids = Vec::new();
    for i in 0..MAX_ELAB_IN_FLIGHT_REQUESTS {
        let id = elab
            .submit_request(&mut layer, format!("req:{i}"))
            .expect("within in-flight cap");
        ids.push(id);
    }
    assert_eq!(elab.in_flight_count(), MAX_ELAB_IN_FLIGHT_REQUESTS);

    // 65th request returns non-fatal InFlightLimitReached without touching transport.
    assert_eq!(
        elab.submit_request(&mut layer, "req:overflow"),
        Err(ElabSessionError::InFlightLimitReached {
            limit: MAX_ELAB_IN_FLIGHT_REQUESTS,
        })
    );
    assert!(!elab.is_closed());
    assert_eq!(elab.current_worker_job(), Some(w1));
    assert_eq!(
        elab.transport().sent_requests().len(),
        MAX_ELAB_IN_FLIGHT_REQUESTS
    );

    // Settling 1 request drops in_flight_count to 63 and permits a new submission.
    elab.transport_mut().push_response(ElabResponse {
        id: ids[0],
        source_version: 1,
        kind: ElabResponseKind::Ok {
            payload: "done".to_owned(),
            worker_pid: None,
            incremental_seq: 1,
        },
    });
    elab.poll(&mut layer).expect("poll");
    assert_eq!(elab.in_flight_count(), MAX_ELAB_IN_FLIGHT_REQUESTS - 1);
    assert!(matches!(
        elab.take_request_outcome(ids[0]),
        Some(ElabRequestOutcome::Completed { .. })
    ));
    let next_id = elab
        .submit_request(&mut layer, "req:recovered")
        .expect("recovered submit");
    assert_eq!(elab.in_flight_count(), MAX_ELAB_IN_FLIGHT_REQUESTS);
    assert_ne!(next_id, ids[0]);
    assert!(layer.shutdown().is_empty());
}

#[test]
fn portable_host_transport_queued_worker_over_128_edits_and_full_64_burst() {
    let clock = ManualClock::new(0);
    let mut layer = JobLayer::new(
        QuotaBackend::new(
            ControllableBackend::new(),
            QuotaConfig::new(1).expect("quota 1"),
        ),
        clock,
    );
    let blocker_s = layer.open_session().expect("blocker_s");
    let user_s = layer.open_session().expect("user_s");

    let blocker = layer
        .submit_single(
            JobSpec::single(blocker_s, Versions::new(1, 1, 1)),
            WorkerRoleConfig::Run(RunRoleConfig::new()),
            JobBudget::new(1, 500),
            sample_digest(0x89),
        )
        .expect("blocker");
    layer
        .backend_mut()
        .inner_mut()
        .push_event(BackendEvent::Started(blocker));
    layer.poll_backend();

    let transport = HostElabTransport::new("burst-64").expect("transport");
    let cfg = ElabSessionConfig::new(JobBudget::new(1, 500), 200, 1, sample_digest(0x8a));
    let mut elab =
        InteractiveElabSession::open(&mut layer, user_s, Versions::new(1, 1, 1), cfg, transport)
            .expect("open");
    let w1 = elab.current_worker_job().expect("w1");
    assert!(layer.backend().is_queued(w1));

    // 130 rapid edits while queued: first 64 accepted, remaining 66 rejected non-fatally.
    let mut accepted: Vec<(ElabRequestId, u64)> = Vec::new();
    for step in 1..=130u64 {
        let res = elab.submit_request(&mut layer, format!("edit:{step}"));
        if step <= MAX_ELAB_IN_FLIGHT_REQUESTS as u64 {
            let id = res.expect("first 64 accepted");
            accepted.push((id, step));
        } else {
            assert_eq!(
                res,
                Err(ElabSessionError::InFlightLimitReached {
                    limit: MAX_ELAB_IN_FLIGHT_REQUESTS,
                })
            );
        }
        elab.advance_versions(&mut layer, Versions::new(step + 1, 1, 1))
            .expect("advance source");
        elab.poll(&mut layer).expect("poll remains ok");
        assert!(!elab.is_closed());
    }
    assert_eq!(accepted.len(), MAX_ELAB_IN_FLIGHT_REQUESTS);
    assert_eq!(elab.in_flight_count(), MAX_ELAB_IN_FLIGHT_REQUESTS);

    let inc_dir = elab
        .transport()
        .active_dir()
        .expect("inc dir")
        .to_path_buf();
    let entry_count = fs::read_dir(&inc_dir).expect("read_dir").count();
    assert!(
        entry_count <= 128,
        "expected <= 128 entries in incarnation dir, got {entry_count}"
    );

    // Release blocker so w1 starts, then deliver all 64 cancel responses in a single poll.
    layer
        .backend_mut()
        .inner_mut()
        .push_event(BackendEvent::Finished {
            job: blocker,
            report: FinishReport::CompletedOk,
        });
    layer.poll_backend();
    layer
        .backend_mut()
        .inner_mut()
        .push_event(BackendEvent::Started(w1));
    layer.poll_backend();

    for &(id, src) in &accepted {
        fs::write(
            inc_dir.join(format!("resp-{}.txt", id.get())),
            format!("id={}\nsource={src}\nstatus=cancelled\n", id.get()),
        )
        .expect("write cancel resp");
    }
    elab.poll(&mut layer)
        .expect("single poll drains 64 cancels");
    assert!(!elab.is_closed());
    assert_eq!(elab.in_flight_count(), 0);
    for &(id, _) in &accepted {
        assert_eq!(
            elab.take_request_outcome(id),
            Some(ElabRequestOutcome::Superseded)
        );
    }

    // Submit a full 64-request burst at current source version and settle all in one poll.
    let current_src = elab.versions().source;
    let mut burst_ids = Vec::new();
    for k in 1..=MAX_ELAB_IN_FLIGHT_REQUESTS {
        let id = elab
            .submit_request(&mut layer, format!("burst:{k}"))
            .expect("burst submit");
        burst_ids.push(id);
    }
    for (idx, &id) in burst_ids.iter().enumerate() {
        fs::write(
            inc_dir.join(format!("resp-{}.txt", id.get())),
            format!(
                "id={}\nsource={current_src}\npid=7777\nseq={}\nstatus=ok\npayload=ok:{idx}\n",
                id.get(),
                idx + 1
            ),
        )
        .expect("write ok resp");
    }
    elab.poll(&mut layer).expect("single poll drains 64 ok");
    assert!(!elab.is_closed());
    assert_eq!(elab.in_flight_count(), 0);
    for (idx, &id) in burst_ids.iter().enumerate() {
        assert_eq!(
            elab.take_request_outcome(id),
            Some(ElabRequestOutcome::Completed {
                source_version: current_src,
                payload: format!("ok:{idx}"),
                worker_pid: Some(7777),
                incremental_seq: (idx + 1) as u64,
            })
        );
    }
    assert!(layer.shutdown().is_empty());
}

#[test]
fn portable_crashed_worker_before_poll_closes_instead_of_restarting_on_advance_versions() {
    let cfg = ElabSessionConfig::new(JobBudget::new(1, 500), 200, 1, sample_digest(0x8b));

    // 1. advance_versions (env change) after worker crash before poll -> Closed, no restart.
    {
        let mut layer = JobLayer::new(ControllableBackend::new(), ManualClock::new(0));
        let us = layer.open_session().expect("us");
        let mut elab = InteractiveElabSession::open(
            &mut layer,
            us,
            Versions::new(1, 1, 1),
            cfg,
            InMemoryElabTransport::new(),
        )
        .expect("open");
        let w1 = elab.current_worker_job().expect("w1");
        layer.backend_mut().push_event(BackendEvent::Started(w1));
        layer.backend_mut().push_event(BackendEvent::Finished {
            job: w1,
            report: FinishReport::Failed(FailureReason::WorkerCrash),
        });
        layer.poll_backend();

        assert_eq!(
            elab.advance_versions(&mut layer, Versions::new(1, 2, 1)),
            Err(ElabSessionError::Closed(
                SessionCloseReason::FatalWorkerExit(TerminalState::Failed(
                    FailureReason::WorkerCrash
                ))
            ))
        );
        assert!(elab.is_closed());
        assert_eq!(elab.terminated_workers().len(), 1);
        assert_eq!(elab.current_worker_job(), None);
        assert_eq!(layer.backend().submitted().len(), 1);
    }

    // 2. submit_request and cancel_request after worker crash before poll -> Closed(FatalWorkerExit).
    for op in ["submit", "cancel"] {
        let mut layer = JobLayer::new(ControllableBackend::new(), ManualClock::new(0));
        let us = layer.open_session().expect("us");
        let mut elab = InteractiveElabSession::open(
            &mut layer,
            us,
            Versions::new(1, 1, 1),
            cfg,
            InMemoryElabTransport::new(),
        )
        .expect("open");
        let w1 = elab.current_worker_job().expect("w1");
        layer.backend_mut().push_event(BackendEvent::Started(w1));
        layer.poll_backend();
        let req = elab.submit_request(&mut layer, "work").expect("req");

        layer.backend_mut().push_event(BackendEvent::Finished {
            job: w1,
            report: FinishReport::Failed(FailureReason::WorkerCrash),
        });
        layer.poll_backend();

        let expected_err = ElabSessionError::Closed(SessionCloseReason::FatalWorkerExit(
            TerminalState::Failed(FailureReason::WorkerCrash),
        ));
        if op == "submit" {
            assert_eq!(elab.submit_request(&mut layer, "more"), Err(expected_err));
        } else {
            assert_eq!(elab.cancel_request(&mut layer, req), Err(expected_err));
        }
        assert!(elab.is_closed());
        assert!(matches!(
            elab.take_request_outcome(req),
            Some(ElabRequestOutcome::Failed(_))
        ));
    }
}

#[test]
fn portable_consistent_settlement_lost_to_restart_and_graceful_shutdowns() {
    let cfg = ElabSessionConfig::new(JobBudget::new(1, 500), 200, 1, sample_digest(0x8c));

    // 1. Env/settings restart with InFlight, CancellingUser, and CancellingSuperseded.
    {
        let mut layer = JobLayer::new(ControllableBackend::new(), ManualClock::new(0));
        let us = layer.open_session().expect("us");
        let mut elab = InteractiveElabSession::open(
            &mut layer,
            us,
            Versions::new(1, 1, 1),
            cfg,
            InMemoryElabTransport::new(),
        )
        .expect("open");
        let w1 = elab.current_worker_job().expect("w1");
        layer.backend_mut().push_event(BackendEvent::Started(w1));
        layer.poll_backend();

        let r_sup = elab.submit_request(&mut layer, "sup").expect("r_sup");
        elab.advance_versions(&mut layer, Versions::new(2, 1, 1))
            .expect("source advance");
        let r_user = elab.submit_request(&mut layer, "user").expect("r_user");
        elab.cancel_request(&mut layer, r_user)
            .expect("cancel r_user");
        let r_live = elab.submit_request(&mut layer, "live").expect("r_live");

        elab.advance_versions(&mut layer, Versions::new(2, 2, 1))
            .expect("env restart");
        assert_eq!(
            elab.take_request_outcome(r_live),
            Some(ElabRequestOutcome::LostToRestart)
        );
        assert_eq!(
            elab.take_request_outcome(r_user),
            Some(ElabRequestOutcome::Cancelled)
        );
        assert_eq!(
            elab.take_request_outcome(r_sup),
            Some(ElabRequestOutcome::Superseded)
        );
        assert_eq!(elab.transport().graceful_shutdowns(), 1);
        assert!(layer.shutdown().is_empty());
    }

    // 2. Hung restart settles sibling InFlight request as LostToRestart.
    {
        let clock = ManualClock::new(0);
        let mut layer = JobLayer::new(ControllableBackend::new(), clock.clone());
        let us = layer.open_session().expect("us");
        let mut elab = InteractiveElabSession::open(
            &mut layer,
            us,
            Versions::new(1, 1, 1),
            cfg,
            InMemoryElabTransport::new(),
        )
        .expect("open");
        let w1 = elab.current_worker_job().expect("w1");
        layer.backend_mut().push_event(BackendEvent::Started(w1));
        layer.poll_backend();

        let r_hung = elab.submit_request(&mut layer, "hung").expect("r_hung");
        let r_sibling = elab.submit_request(&mut layer, "sib").expect("r_sib");
        elab.cancel_request(&mut layer, r_hung)
            .expect("cancel r_hung");
        clock.advance_ns(200);
        elab.poll(&mut layer).expect("poll hang");
        assert_eq!(
            elab.take_request_outcome(r_hung),
            Some(ElabRequestOutcome::Cancelled)
        );
        assert_eq!(
            elab.take_request_outcome(r_sibling),
            Some(ElabRequestOutcome::LostToRestart)
        );
        assert!(layer.shutdown().is_empty());
    }

    // 3. close() preserves CancellingSuperseded as Superseded and increments graceful_shutdowns.
    {
        let mut layer = JobLayer::new(ControllableBackend::new(), ManualClock::new(0));
        let us = layer.open_session().expect("us");
        let mut elab = InteractiveElabSession::open(
            &mut layer,
            us,
            Versions::new(1, 1, 1),
            cfg,
            InMemoryElabTransport::new(),
        )
        .expect("open");
        let w1 = elab.current_worker_job().expect("w1");
        layer.backend_mut().push_event(BackendEvent::Started(w1));
        layer.poll_backend();

        let r_sup = elab.submit_request(&mut layer, "sup").expect("r_sup");
        elab.advance_versions(&mut layer, Versions::new(2, 1, 1))
            .expect("source advance");
        let r_live = elab.submit_request(&mut layer, "live").expect("r_live");

        let before = elab.transport().graceful_shutdowns();
        elab.close(&mut layer);
        assert_eq!(elab.transport().graceful_shutdowns(), before + 1);
        assert_eq!(
            elab.take_request_outcome(r_live),
            Some(ElabRequestOutcome::Cancelled)
        );
        assert_eq!(
            elab.take_request_outcome(r_sup),
            Some(ElabRequestOutcome::Superseded)
        );
        assert!(layer.shutdown().is_empty());
    }

    // 4. Fatal worker crash preserves Cancelled and Superseded while failing InFlight.
    {
        let mut layer = JobLayer::new(ControllableBackend::new(), ManualClock::new(0));
        let us = layer.open_session().expect("us");
        let mut elab = InteractiveElabSession::open(
            &mut layer,
            us,
            Versions::new(1, 1, 1),
            cfg,
            InMemoryElabTransport::new(),
        )
        .expect("open");
        let w1 = elab.current_worker_job().expect("w1");
        layer.backend_mut().push_event(BackendEvent::Started(w1));
        layer.poll_backend();

        let r_sup = elab.submit_request(&mut layer, "sup").expect("r_sup");
        elab.advance_versions(&mut layer, Versions::new(2, 1, 1))
            .expect("source advance");
        let r_user = elab.submit_request(&mut layer, "user").expect("r_user");
        elab.cancel_request(&mut layer, r_user)
            .expect("cancel r_user");
        let r_live = elab.submit_request(&mut layer, "live").expect("r_live");

        layer.backend_mut().push_event(BackendEvent::Finished {
            job: w1,
            report: FinishReport::Failed(FailureReason::WorkerCrash),
        });
        layer.poll_backend();
        elab.poll(&mut layer).expect("poll crash");
        assert!(matches!(
            elab.take_request_outcome(r_live),
            Some(ElabRequestOutcome::Failed(_))
        ));
        assert_eq!(
            elab.take_request_outcome(r_user),
            Some(ElabRequestOutcome::Cancelled)
        );
        assert_eq!(
            elab.take_request_outcome(r_sup),
            Some(ElabRequestOutcome::Superseded)
        );
        assert!(layer.shutdown().is_empty());
    }
}

#[test]
fn portable_elab_shutdown_restarting_close_and_begin_incarnation_failures() {
    #[derive(Debug)]
    struct FaultInjectTransport {
        inner: InMemoryElabTransport,
        fail_begin_on_call: Option<usize>,
        begin_calls: usize,
    }

    impl FaultInjectTransport {
        fn new(fail_begin_on_call: Option<usize>) -> Self {
            Self {
                inner: InMemoryElabTransport::new(),
                fail_begin_on_call,
                begin_calls: 0,
            }
        }
    }

    impl ElabTransport for FaultInjectTransport {
        fn begin_incarnation(&mut self, job: JobId) -> Result<(), String> {
            self.begin_calls += 1;
            if self.fail_begin_on_call == Some(self.begin_calls) {
                return Err(format!("injected begin_incarnation error for {job}"));
            }
            self.inner.begin_incarnation(job)
        }

        fn finish_incarnation(&mut self, job: JobId) {
            self.inner.finish_incarnation(job);
        }

        fn send_request(&mut self, req: &ElabRequest) -> Result<(), String> {
            self.inner.send_request(req)
        }

        fn send_cancel(&mut self, id: ElabRequestId) -> Result<(), String> {
            self.inner.send_cancel(id)
        }

        fn send_graceful_shutdown(&mut self) -> Result<(), String> {
            self.inner.send_graceful_shutdown()
        }

        fn poll_responses(&mut self) -> Result<Vec<ElabResponse>, String> {
            self.inner.poll_responses()
        }
    }

    let cfg = ElabSessionConfig::new(JobBudget::new(1, 500), 200, 2, sample_digest(0x8d));

    // 1. Active + layer.shutdown() -> Shutdown, InFlight -> Cancelled, CancellingSuperseded -> Superseded.
    {
        let mut layer = JobLayer::new(ControllableBackend::new(), ManualClock::new(0));
        let us = layer.open_session().expect("us");
        let mut elab = InteractiveElabSession::open(
            &mut layer,
            us,
            Versions::new(1, 1, 1),
            cfg,
            FaultInjectTransport::new(None),
        )
        .expect("open");
        let w1 = elab.current_worker_job().expect("w1");
        layer.backend_mut().push_event(BackendEvent::Started(w1));
        layer.poll_backend();

        let r_sup = elab.submit_request(&mut layer, "sup").expect("r_sup");
        elab.advance_versions(&mut layer, Versions::new(2, 1, 1))
            .expect("source advance");
        let r_live = elab.submit_request(&mut layer, "live").expect("r_live");

        assert!(layer.shutdown().is_empty());
        elab.poll(&mut layer).expect("poll shutdown");
        assert_eq!(elab.close_reason(), Some(SessionCloseReason::Shutdown));
        assert_eq!(
            elab.drain_notices(),
            vec![ElabSessionNotice::SessionClosed {
                reason: SessionCloseReason::Shutdown,
            }]
        );
        assert_eq!(
            elab.take_request_outcome(r_live),
            Some(ElabRequestOutcome::Cancelled)
        );
        assert_eq!(
            elab.take_request_outcome(r_sup),
            Some(ElabRequestOutcome::Superseded)
        );
    }

    // 2. Restarting + layer.shutdown() -> Shutdown, no replacement spawned.
    {
        let mut layer = JobLayer::new(ControllableBackend::new(), ManualClock::new(0));
        let us = layer.open_session().expect("us");
        let mut elab = InteractiveElabSession::open(
            &mut layer,
            us,
            Versions::new(1, 1, 1),
            cfg,
            FaultInjectTransport::new(None),
        )
        .expect("open");
        let w1 = elab.current_worker_job().expect("w1");
        layer.backend_mut().push_event(BackendEvent::Started(w1));
        layer.poll_backend();

        elab.advance_versions(&mut layer, Versions::new(1, 2, 1))
            .expect("env restart");
        assert!(layer.shutdown().is_empty());
        elab.poll(&mut layer).expect("poll shutdown");
        assert_eq!(elab.close_reason(), Some(SessionCloseReason::Shutdown));
        assert_eq!(layer.backend().submitted().len(), 1);
    }

    // 3. Restarting + close() -> UserStopped, graceful_shutdowns increments, no replacement.
    {
        let mut layer = JobLayer::new(ControllableBackend::new(), ManualClock::new(0));
        let us = layer.open_session().expect("us");
        let mut elab = InteractiveElabSession::open(
            &mut layer,
            us,
            Versions::new(1, 1, 1),
            cfg,
            FaultInjectTransport::new(None),
        )
        .expect("open");
        let w1 = elab.current_worker_job().expect("w1");
        layer.backend_mut().push_event(BackendEvent::Started(w1));
        layer.poll_backend();

        elab.advance_versions(&mut layer, Versions::new(1, 2, 1))
            .expect("env restart");
        let gs_before = elab.transport().inner.graceful_shutdowns();
        elab.close(&mut layer);
        assert_eq!(elab.transport().inner.graceful_shutdowns(), gs_before + 1);
        layer.backend_mut().push_event(BackendEvent::Finished {
            job: w1,
            report: FinishReport::CompletedOk,
        });
        layer.poll_backend();
        elab.poll(&mut layer).expect("poll close");
        assert_eq!(elab.close_reason(), Some(SessionCloseReason::UserStopped));
        assert_eq!(layer.backend().submitted().len(), 1);
    }

    // 4. open() begin_incarnation failure cancels initial worker job cleanly.
    {
        let mut layer = JobLayer::new(ControllableBackend::new(), ManualClock::new(0));
        let us = layer.open_session().expect("us");
        let err = InteractiveElabSession::open(
            &mut layer,
            us,
            Versions::new(1, 1, 1),
            cfg,
            FaultInjectTransport::new(Some(1)),
        )
        .expect_err("open must fail");
        assert!(matches!(err, ElabSessionError::Transport(_)));
        layer.poll_backend();
        let initial_job = layer.backend().submitted()[0].id;
        assert!(matches!(
            layer.terminal(initial_job),
            Some(TerminalState::Cancelled(_))
        ));
    }

    // 5. Restart begin_incarnation failure emits IncrementalStateLost(None) then SessionClosed(LaunchFailed)
    //    without incrementing hang_restart_count.
    {
        let clock = ManualClock::new(0);
        let mut layer = JobLayer::new(ControllableBackend::new(), clock.clone());
        let us = layer.open_session().expect("us");
        let mut elab = InteractiveElabSession::open(
            &mut layer,
            us,
            Versions::new(1, 1, 1),
            cfg,
            FaultInjectTransport::new(Some(2)),
        )
        .expect("open");
        let w1 = elab.current_worker_job().expect("w1");
        layer.backend_mut().push_event(BackendEvent::Started(w1));
        layer.poll_backend();

        let r_hang = elab.submit_request(&mut layer, "hang").expect("hang");
        elab.cancel_request(&mut layer, r_hang)
            .expect("cancel hang");
        clock.advance_ns(200);
        elab.poll(&mut layer).expect("poll hang");
        clock.advance_ns(500);
        layer.tick_clock();
        layer.backend_mut().push_event(BackendEvent::ForcedKill(w1));
        layer.poll_backend();

        assert!(matches!(
            elab.poll(&mut layer),
            Err(ElabSessionError::Transport(_))
        ));
        assert_eq!(elab.close_reason(), Some(SessionCloseReason::LaunchFailed));
        assert_eq!(elab.hang_restart_count(), 0);
        assert_eq!(elab.terminated_workers().len(), 2);
        assert_eq!(
            elab.drain_notices(),
            vec![
                ElabSessionNotice::IncrementalStateLost {
                    old_job: w1,
                    new_job: None,
                    reason: RestartReason::HungRequest,
                    restart_count: 0,
                },
                ElabSessionNotice::SessionClosed {
                    reason: SessionCloseReason::LaunchFailed,
                },
            ]
        );
        assert!(layer.shutdown().is_empty());
    }

    // 6. Hung restart with max_restarts = 0 interrupted by layer.shutdown() closes as Shutdown
    //    (not RestartLimitExceeded) with only SessionClosed { Shutdown } notice.
    {
        let clock = ManualClock::new(0);
        let mut layer = JobLayer::new(ControllableBackend::new(), clock.clone());
        let us = layer.open_session().expect("us");
        let zero_restart_cfg =
            ElabSessionConfig::new(JobBudget::new(1, 500), 200, 0, sample_digest(0x8f));
        let mut elab = InteractiveElabSession::open(
            &mut layer,
            us,
            Versions::new(1, 1, 1),
            zero_restart_cfg,
            FaultInjectTransport::new(None),
        )
        .expect("open");
        let w1 = elab.current_worker_job().expect("w1");
        layer.backend_mut().push_event(BackendEvent::Started(w1));
        layer.poll_backend();

        let r_hang = elab.submit_request(&mut layer, "hang").expect("hang");
        elab.cancel_request(&mut layer, r_hang)
            .expect("cancel hang");
        clock.advance_ns(200);
        elab.poll(&mut layer).expect("poll hang");
        assert!(layer.shutdown().is_empty());
        elab.poll(&mut layer).expect("poll shutdown");
        assert_eq!(elab.close_reason(), Some(SessionCloseReason::Shutdown));
        assert_eq!(
            elab.drain_notices(),
            vec![ElabSessionNotice::SessionClosed {
                reason: SessionCloseReason::Shutdown,
            }]
        );
    }
}

#[test]
fn portable_ready_response_preserved_when_submit_observes_worker_terminal() {
    let mut layer = JobLayer::new(ControllableBackend::new(), ManualClock::new(0));
    let us = layer.open_session().expect("us");
    let cfg = ElabSessionConfig::new(JobBudget::new(1, 500), 200, 1, sample_digest(0x90));
    let transport = HostElabTransport::new("ready-resp-crash").expect("transport");
    let mut elab =
        InteractiveElabSession::open(&mut layer, us, Versions::new(1, 1, 1), cfg, transport)
            .expect("open");
    let w1 = elab.current_worker_job().expect("w1");
    layer.backend_mut().push_event(BackendEvent::Started(w1));
    layer.poll_backend();

    let req_a = elab.submit_request(&mut layer, "elab:a").expect("req_a");
    let inc_dir = elab.transport().active_dir().expect("inc").to_path_buf();
    fs::write(
        inc_dir.join(format!("resp-{}.txt", req_a.get())),
        format!(
            "id={}\nsource=1\npid=5150\nseq=1\nstatus=ok\npayload=elab:a:seq=1\n",
            req_a.get()
        ),
    )
    .expect("write resp_a");

    layer.backend_mut().push_event(BackendEvent::Finished {
        job: w1,
        report: FinishReport::Failed(FailureReason::WorkerCrash),
    });
    layer.poll_backend();

    // Calling submit_request before poll drains resp-A before finish_incarnation deletes inc_dir.
    assert_eq!(
        elab.submit_request(&mut layer, "next"),
        Err(ElabSessionError::Closed(
            SessionCloseReason::FatalWorkerExit(TerminalState::Failed(FailureReason::WorkerCrash))
        ))
    );
    assert!(elab.is_closed());
    assert_eq!(elab.terminated_workers().len(), 1);
    assert_eq!(
        elab.take_request_outcome(req_a),
        Some(ElabRequestOutcome::Completed {
            source_version: 1,
            payload: "elab:a:seq=1".to_owned(),
            worker_pid: Some(5150),
            incremental_seq: 1,
        })
    );
    assert!(layer.shutdown().is_empty());
}

#[test]
fn portable_host_transport_deleted_incarnation_dir_closes_with_protocol_error() {
    let mut layer = JobLayer::new(ControllableBackend::new(), ManualClock::new(0));
    let us = layer.open_session().expect("us");
    let cfg = ElabSessionConfig::new(JobBudget::new(1, 500), 200, 1, sample_digest(0x8e));
    let transport = HostElabTransport::new("deleted-dir").expect("transport");
    let mut elab =
        InteractiveElabSession::open(&mut layer, us, Versions::new(1, 1, 1), cfg, transport)
            .expect("open");
    let w1 = elab.current_worker_job().expect("w1");
    layer.backend_mut().push_event(BackendEvent::Started(w1));
    layer.poll_backend();

    let req = elab.submit_request(&mut layer, "work").expect("req");
    let inc_dir = elab.transport().active_dir().expect("inc").to_path_buf();
    fs::remove_dir_all(&inc_dir).expect("remove incarnation dir");

    elab.poll(&mut layer).expect("poll observes missing dir");
    assert!(matches!(
        elab.take_request_outcome(req),
        Some(ElabRequestOutcome::Failed(_))
    ));
    layer.backend_mut().push_event(BackendEvent::Finished {
        job: w1,
        report: FinishReport::CompletedOk,
    });
    layer.poll_backend();
    elab.poll(&mut layer).expect("poll converges");
    assert_eq!(elab.close_reason(), Some(SessionCloseReason::ProtocolError));
    assert_eq!(elab.terminated_workers().len(), 1);
    assert!(layer.shutdown().is_empty());
}

#[cfg(target_os = "linux")]
mod linux_tests {
    use std::collections::{BTreeMap, BTreeSet};
    use std::fs;
    use std::os::unix::fs::PermissionsExt;
    use std::path::{Path, PathBuf};
    use std::process::Command;
    use std::time::{Duration, Instant};

    use krino_job::{
        BackendJobRequest, BudgetKind, CancelAck, CancelDetail, CancelReason, CgroupPolicy,
        CompletedOutcome, CompletionKind, ElabRequestOutcome, ElabSessionConfig, ElabSessionNotice,
        ElabTransport, ExhaustionDetail, FailureReason, HandoffDir, HostBackend, HostBackendConfig,
        HostCommandSpec, HostElabTransport, InteractiveElabSession, JobBackend, JobBudget,
        JobClock, JobId, JobLayer, JobPhase, JobSpec, ManualClock, OutputLimits, QuotaBackend,
        QuotaConfig, RestartReason, RunRoleConfig, ScratchCleanup, SessionCloseReason, SessionPort,
        SnapshotDigest, StreamKind, StreamLimit, TerminalState, Versions, WorkerRole,
        WorkerRoleConfig,
    };

    fn sample_digest(tag: u8) -> SnapshotDigest {
        SnapshotDigest::new([tag; 32])
    }

    fn worker_run_bin() -> PathBuf {
        PathBuf::from(env!("CARGO_BIN_EXE_krino-worker-run"))
    }

    fn worker_elab_bin() -> PathBuf {
        PathBuf::from(env!("CARGO_BIN_EXE_krino-worker-elab-session"))
    }

    fn elab_cmd(session_dir: &Path, trap_term: bool) -> HostCommandSpec {
        let dir_arg = session_dir.to_string_lossy().into_owned();
        if trap_term {
            HostCommandSpec::new("/bin/sh").with_args([
                "-c".to_owned(),
                r#"trap "" TERM; exec "$@""#.to_owned(),
                "krino-trap".to_owned(),
                worker_elab_bin().to_string_lossy().into_owned(),
                "--session-dir".to_owned(),
                dir_arg,
            ])
        } else {
            HostCommandSpec::new(worker_elab_bin()).with_args(["--session-dir".to_owned(), dir_arg])
        }
    }

    fn require_cgroup_host(
        clock: &ManualClock,
        resolver: impl Fn(&BackendJobRequest) -> HostCommandSpec + 'static,
    ) -> HostBackend {
        let config = HostBackendConfig::new(
            CgroupPolicy::RequireSystemdUserScope,
            OutputLimits::new(StreamLimit::new(8192), 64, 512, 32, 512, 100),
        );
        HostBackend::new(clock.fork(), config, resolver).expect(
            "CgroupPolicy::RequireSystemdUserScope requires unprivileged systemd-run --user memory delegation",
        )
    }

    fn is_pid_alive(pid: u32) -> bool {
        let stat_path = format!("/proc/{pid}/stat");
        match fs::read_to_string(stat_path) {
            Ok(content) => {
                let state = content
                    .rsplit_once(')')
                    .and_then(|(_, rest)| rest.split_whitespace().next());
                state != Some("Z")
            }
            Err(_) => false,
        }
    }

    fn drain_stdout(host: &mut HostBackend, out: &mut BTreeMap<JobId, String>) {
        while let Some(chunk) = host.channel_mut().try_recv_data() {
            if chunk.stream == StreamKind::Stdout {
                out.entry(chunk.job)
                    .or_default()
                    .push_str(&String::from_utf8_lossy(&chunk.bytes));
            }
        }
    }

    fn parse_complete_kv(text: &str, key: &str) -> Option<String> {
        let prefix = format!("{key}=");
        for line in text.split_inclusive('\n') {
            if let Some(body) = line.strip_suffix('\n')
                && let Some(val) = body.strip_prefix(&prefix)
            {
                return Some(val.to_owned());
            }
        }
        None
    }

    fn has_complete_line(text: &str, target: &str) -> bool {
        text.split_inclusive('\n')
            .any(|line| line.strip_suffix('\n') == Some(target))
    }

    fn drive_layer_until<B: JobBackend, P>(
        layer: &mut JobLayer<B, ManualClock>,
        timeout: Duration,
        mut predicate: P,
    ) where
        P: FnMut(&mut JobLayer<B, ManualClock>) -> bool,
    {
        let deadline = Instant::now() + timeout;
        while Instant::now() < deadline {
            let _ = layer.poll_backend();
            if predicate(layer) {
                return;
            }
            if !layer.wait_one_event() {
                std::thread::sleep(Duration::from_millis(5));
            }
        }
        let _ = layer.poll_backend();
        assert!(
            predicate(layer),
            "layer condition not satisfied within {} ms",
            timeout.as_millis()
        );
    }

    fn drive_session_until<B: JobBackend, T: ElabTransport, P>(
        layer: &mut JobLayer<B, ManualClock>,
        session: &mut InteractiveElabSession<T>,
        timeout: Duration,
        mut predicate: P,
    ) where
        P: FnMut(&mut JobLayer<B, ManualClock>, &mut InteractiveElabSession<T>) -> bool,
    {
        let deadline = Instant::now() + timeout;
        while Instant::now() < deadline {
            let _ = layer.poll_backend();
            session.poll(layer).expect("session poll");
            if predicate(layer, session) {
                return;
            }
            if !layer.wait_one_event() {
                std::thread::sleep(Duration::from_millis(5));
            }
        }
        let _ = layer.poll_backend();
        session.poll(layer).expect("session poll");
        assert!(
            predicate(layer, session),
            "session condition not satisfied within {} ms",
            timeout.as_millis()
        );
    }

    fn wait_until_path_removed(path: &Path, timeout: Duration) {
        let deadline = Instant::now() + timeout;
        while Instant::now() < deadline {
            if !path.exists() {
                return;
            }
            std::thread::sleep(Duration::from_millis(10));
        }
        assert!(
            !path.exists(),
            "expected '{}' to be consumed within {} ms",
            path.display(),
            timeout.as_millis()
        );
    }

    fn list_dir_names(dir: &Path) -> Vec<String> {
        fs::read_dir(dir)
            .expect("read_dir")
            .filter_map(|e| e.ok().map(|d| d.file_name().to_string_lossy().into_owned()))
            .collect()
    }

    #[test]
    fn linux_parallel_quota_two_enforces_bounds_and_scratch_isolation() {
        let clock = ManualClock::new(0);
        let mut stop_dir = HandoffDir::new("quota-par6").expect("stop dir");
        let stop_root = stop_dir.path().to_path_buf();
        let stop_root_clone = stop_root.clone();

        let host = require_cgroup_host(&clock, move |req| {
            let stop_file = stop_root_clone.join(format!("stop-{}.txt", req.id.get()));
            HostCommandSpec::new(worker_run_bin()).with_args([
                "--mode".to_owned(),
                "spin".to_owned(),
                "--stop-file".to_owned(),
                stop_file.to_string_lossy().into_owned(),
            ])
        });
        let quota_backend = QuotaBackend::new(host, QuotaConfig::new(2).expect("quota 2"));
        let mut layer = JobLayer::new(quota_backend, clock);
        let session = layer.open_session().expect("session");
        let role = WorkerRoleConfig::Run(RunRoleConfig::new());
        let budget = JobBudget::new(1, 2_000_000_000);

        let mut jobs = Vec::new();
        for i in 0..6u8 {
            let id = layer
                .submit_single(
                    JobSpec::single(session, Versions::new(1, 0, 0)),
                    role,
                    budget,
                    sample_digest(i),
                )
                .expect("submit");
            jobs.push(id);
        }

        assert_eq!(layer.backend().live_count(), 2);
        assert_eq!(layer.backend().queued_count(), 4);
        assert_eq!(layer.backend().max_observed_live(), 2);

        let mut stdout_by_job: BTreeMap<JobId, String> = BTreeMap::new();
        let mut pids: BTreeMap<JobId, u32> = BTreeMap::new();
        let mut tmpdirs: BTreeMap<JobId, String> = BTreeMap::new();
        let mut checked_modes: BTreeSet<JobId> = BTreeSet::new();
        let mut released: BTreeSet<JobId> = BTreeSet::new();
        let mut os_max_observed_live = 0usize;

        let deadline = Instant::now() + Duration::from_secs(30);
        while Instant::now() < deadline {
            let _ = layer.poll_backend();
            drain_stdout(layer.backend_mut().inner_mut(), &mut stdout_by_job);
            assert!(
                layer.backend().live_count() <= 2,
                "live_count exceeded quota: {}",
                layer.backend().live_count()
            );

            for &job in &jobs {
                if let Some(text) = stdout_by_job.get(&job) {
                    if !pids.contains_key(&job)
                        && let Some(raw_pid) = parse_complete_kv(text, "PID")
                        && let Ok(pid) = raw_pid.parse::<u32>()
                    {
                        pids.insert(job, pid);
                    }
                    if !tmpdirs.contains_key(&job)
                        && let Some(dir) = parse_complete_kv(text, "TMPDIR")
                        && !dir.is_empty()
                    {
                        tmpdirs.insert(job, dir);
                    }
                }
                if !checked_modes.contains(&job)
                    && layer.terminal(job).is_none()
                    && let Some(dir) = tmpdirs.get(&job)
                    && let Ok(meta) = fs::metadata(dir)
                {
                    assert_eq!(
                        meta.permissions().mode() & 0o777,
                        0o700,
                        "job {job} scratch dir must be 0o700"
                    );
                    checked_modes.insert(job);
                }
            }

            let total_os_alive = pids.values().filter(|&&p| is_pid_alive(p)).count();
            assert!(
                total_os_alive <= 2,
                "live OS PIDs across all known jobs exceeded quota: {total_os_alive}"
            );
            os_max_observed_live = os_max_observed_live.max(total_os_alive);

            let non_terminal_count = jobs
                .iter()
                .filter(|&&j| layer.terminal(j).is_none())
                .count();
            if non_terminal_count == 0 {
                break;
            }

            let ready_live: Vec<JobId> = jobs
                .iter()
                .copied()
                .filter(|&j| {
                    layer.terminal(j).is_none()
                        && !released.contains(&j)
                        && pids.contains_key(&j)
                        && tmpdirs.contains_key(&j)
                        && stdout_by_job
                            .get(&j)
                            .is_some_and(|text| has_complete_line(text, "ready"))
                })
                .collect();

            if ready_live.len() == 2 {
                let alive_now = ready_live.iter().filter(|j| is_pid_alive(pids[j])).count();
                assert_eq!(
                    alive_now, 2,
                    "both live quota slots must be simultaneously alive on Linux"
                );
                let to_release = ready_live[0];
                fs::write(
                    stop_root.join(format!("stop-{}.txt", to_release.get())),
                    b"go\n",
                )
                .expect("write stop file");
                released.insert(to_release);
            } else if layer.backend().queued_count() == 0
                && non_terminal_count == 1
                && ready_live.len() == 1
            {
                let last = ready_live[0];
                fs::write(stop_root.join(format!("stop-{}.txt", last.get())), b"go\n")
                    .expect("write last stop file");
                released.insert(last);
            }

            let _ = layer.wait_one_event();
        }

        for &job in &jobs {
            assert_eq!(
                layer.terminal(job),
                Some(TerminalState::Completed(CompletedOutcome::Succeeded(
                    CompletionKind::Standard
                ))),
                "job {job} did not succeed"
            );
        }
        assert_eq!(layer.backend().max_observed_live(), 2);
        assert_eq!(os_max_observed_live, 2);
        assert_eq!(layer.backend().live_count(), 0);
        assert_eq!(layer.backend().queued_count(), 0);
        assert_eq!(pids.len(), 6);
        assert_eq!(pids.values().copied().collect::<BTreeSet<_>>().len(), 6);
        assert_eq!(tmpdirs.len(), 6);
        assert_eq!(checked_modes.len(), 6);
        assert_eq!(tmpdirs.values().cloned().collect::<BTreeSet<_>>().len(), 6);

        for &job in &jobs {
            let rec = layer.backend().inner().record(job).expect("host record");
            assert_eq!(rec.scratch_cleanup, ScratchCleanup::Cleaned);
            assert_eq!(rec.scratch_path.as_deref(), Some(tmpdirs[&job].as_str()));
            assert!(
                !Path::new(&tmpdirs[&job]).exists(),
                "scratch dir '{}' remained after terminal",
                tmpdirs[&job]
            );
        }

        assert!(layer.shutdown().is_empty());
        stop_dir.cleanup().expect("cleanup");
    }

    #[test]
    fn linux_quota_cancel_supersede_time_limit_and_shutdown_zero_spawns() {
        let clock = ManualClock::new(100);
        let mut stop_dir = HandoffDir::new("quota-queued").expect("stop dir");
        let never_stop = stop_dir.path().join("never-written.txt");
        let never_stop_clone = never_stop.clone();

        let host = require_cgroup_host(&clock, move |_| {
            HostCommandSpec::new(worker_run_bin()).with_args([
                "--mode".to_owned(),
                "spin".to_owned(),
                "--stop-file".to_owned(),
                never_stop_clone.to_string_lossy().into_owned(),
            ])
        });
        let quota_backend = QuotaBackend::new(host, QuotaConfig::new(1).expect("quota 1"));
        let mut layer = JobLayer::new(quota_backend, clock.clone());
        let blocker_session = layer.open_session().expect("blocker session");
        let work_session = layer.open_session().expect("work session");
        let role = WorkerRoleConfig::Run(RunRoleConfig::new());

        let blocker = layer
            .submit_single(
                JobSpec::single(blocker_session, Versions::new(1, 1, 1)),
                role,
                JobBudget::new(1, 500_000_000),
                sample_digest(0x01),
            )
            .expect("blocker");
        drive_layer_until(&mut layer, Duration::from_secs(10), |l| {
            l.machine().phase(blocker) == Some(JobPhase::Running)
        });

        let q1 = layer
            .submit_single(
                JobSpec::single(work_session, Versions::new(1, 1, 1)),
                role,
                JobBudget::new(1, 500_000_000),
                sample_digest(0x02),
            )
            .expect("q1");
        let q2 = layer
            .submit_single(
                JobSpec::single(work_session, Versions::new(1, 1, 1)),
                role,
                JobBudget::new(1, 500_000_000),
                sample_digest(0x03),
            )
            .expect("q2");
        let q3 = layer
            .submit_single(
                JobSpec::single(work_session, Versions::new(2, 1, 1)),
                role,
                JobBudget::new(1, 500_000_000).with_time_limit_ns(Some(500)),
                sample_digest(0x04),
            )
            .expect("q3");

        assert_eq!(layer.backend().live_count(), 1);
        assert_eq!(layer.backend().queued_count(), 3);

        // Cancel q1 -> zero OS spawns.
        assert_eq!(
            layer.cancel(q1, CancelReason::UserStop),
            CancelAck::Cancelled
        );
        assert_eq!(layer.backend().inner().record(q1), None);

        // Supersede q2 -> zero OS spawns.
        let counts = layer.advance_versions(work_session, Versions::new(2, 1, 1));
        assert_eq!(counts.queued, 1);
        assert_eq!(
            layer.terminal(q2),
            Some(TerminalState::Cancelled(CancelDetail {
                reason: CancelReason::Superseded,
                forced: false,
                budget_note: None,
            }))
        );
        assert_eq!(layer.backend().inner().record(q2), None);

        // Time-limit q3 from submission while queued -> zero OS spawns.
        clock.advance_ns(500);
        layer.tick_clock();
        assert_eq!(
            layer.terminal(q3),
            Some(TerminalState::ResourceExhausted(ExhaustionDetail {
                kind: BudgetKind::Time,
                forced: false,
            }))
        );
        assert_eq!(layer.backend().inner().record(q3), None);

        // Queued job q4 during shutdown converges cleanly with zero OS spawns.
        let q4 = layer
            .submit_single(
                JobSpec::single(work_session, Versions::new(2, 1, 1)),
                role,
                JobBudget::new(1, 500_000_000),
                sample_digest(0x05),
            )
            .expect("q4");
        assert!(layer.shutdown().is_empty());
        assert!(layer.terminal(blocker).is_some());
        assert!(layer.terminal(q4).is_some());
        assert_eq!(layer.backend().inner().record(q4), None);

        stop_dir.cleanup().expect("cleanup");
    }

    #[test]
    fn linux_interactive_session_quota_one_vs_two_policy() {
        // Case 1: max_live == 1 (interactive session holds the single slot).
        {
            let clock = ManualClock::new(0);
            let transport = HostElabTransport::new("quota1").expect("transport");
            let root = transport.root().to_path_buf();
            let host = require_cgroup_host(&clock, move |req| match req.role.role() {
                WorkerRole::Compile => {
                    elab_cmd(&HostElabTransport::incarnation_dir(&root, req.id), false)
                }
                WorkerRole::Run => {
                    HostCommandSpec::new(worker_run_bin()).with_args(["--mode", "ok"])
                }
                WorkerRole::Check => unreachable!(),
            });
            let mut layer = JobLayer::new(
                QuotaBackend::new(host, QuotaConfig::new(1).expect("quota 1")),
                clock.clone(),
            );
            let user_session = layer.open_session().expect("user session");
            let cfg = ElabSessionConfig::new(
                JobBudget::new(1, 1_000_000_000),
                500_000_000,
                1,
                sample_digest(0x31),
            );
            let mut session = InteractiveElabSession::open(
                &mut layer,
                user_session,
                Versions::new(1, 1, 1),
                cfg,
                transport,
            )
            .expect("open");

            let r1 = session
                .submit_request(&mut layer, "elaborate:hold")
                .expect("r1");
            drive_session_until(&mut layer, &mut session, Duration::from_secs(10), |_, s| {
                s.take_request_outcome(r1).is_some()
            });

            let n1 = layer
                .submit_single(
                    JobSpec::single(user_session, Versions::new(1, 1, 1)),
                    WorkerRoleConfig::Run(RunRoleConfig::new()),
                    JobBudget::new(1, 500_000_000),
                    sample_digest(0x32),
                )
                .expect("n1");
            let n2 = layer
                .submit_single(
                    JobSpec::single(user_session, Versions::new(1, 1, 1)),
                    WorkerRoleConfig::Run(RunRoleConfig::new()),
                    JobBudget::new(1, 500_000_000).with_time_limit_ns(Some(400)),
                    sample_digest(0x33),
                )
                .expect("n2");
            let n3 = layer
                .submit_single(
                    JobSpec::single(user_session, Versions::new(1, 1, 1)),
                    WorkerRoleConfig::Run(RunRoleConfig::new()),
                    JobBudget::new(1, 500_000_000),
                    sample_digest(0x34),
                )
                .expect("n3");

            for _ in 0..5 {
                let _ = layer.poll_backend();
                let _ = layer.wait_one_event();
            }
            assert!(layer.backend().is_queued(n1));
            assert!(layer.backend().is_queued(n2));
            assert!(layer.backend().is_queued(n3));
            assert_eq!(layer.backend().inner().record(n1), None);
            assert_eq!(layer.backend().inner().record(n2), None);
            assert_eq!(layer.backend().inner().record(n3), None);
            assert_eq!(layer.backend().live_count(), 1);
            assert_eq!(layer.backend().max_observed_live(), 1);

            // Queued jobs remain cancellable and time-limitable while interactive session is active.
            assert_eq!(
                layer.cancel(n1, CancelReason::UserStop),
                CancelAck::Cancelled
            );
            assert_eq!(layer.backend().inner().record(n1), None);

            clock.advance_ns(400);
            layer.tick_clock();
            assert_eq!(
                layer.terminal(n2),
                Some(TerminalState::ResourceExhausted(ExhaustionDetail {
                    kind: BudgetKind::Time,
                    forced: false,
                }))
            );
            assert_eq!(layer.backend().inner().record(n2), None);

            // Closing interactive session frees the slot and n3 runs to completion.
            session.close(&mut layer);
            drive_session_until(&mut layer, &mut session, Duration::from_secs(10), |l, s| {
                s.is_closed() && l.terminal(n3).is_some()
            });
            assert_eq!(
                layer.terminal(n3),
                Some(TerminalState::Completed(CompletedOutcome::Succeeded(
                    CompletionKind::Standard
                )))
            );
            assert_eq!(layer.backend().max_observed_live(), 1);
            assert!(layer.shutdown().is_empty());
        }

        // Case 2: max_live == 2 (interactive session + normal job run simultaneously).
        {
            let clock = ManualClock::new(0);
            let transport = HostElabTransport::new("quota2").expect("transport");
            let root = transport.root().to_path_buf();
            let mut stop_dir = HandoffDir::new("quota2-stop").expect("stop dir");
            let stop_file = stop_dir.path().join("release.txt");
            let stop_file_clone = stop_file.clone();

            let host = require_cgroup_host(&clock, move |req| match req.role.role() {
                WorkerRole::Compile => {
                    elab_cmd(&HostElabTransport::incarnation_dir(&root, req.id), false)
                }
                WorkerRole::Run => HostCommandSpec::new(worker_run_bin()).with_args([
                    "--mode".to_owned(),
                    "spin".to_owned(),
                    "--stop-file".to_owned(),
                    stop_file_clone.to_string_lossy().into_owned(),
                ]),
                WorkerRole::Check => unreachable!(),
            });
            let mut layer = JobLayer::new(
                QuotaBackend::new(host, QuotaConfig::new(2).expect("quota 2")),
                clock,
            );
            let user_session = layer.open_session().expect("user session");
            let cfg = ElabSessionConfig::new(
                JobBudget::new(1, 1_000_000_000),
                500_000_000,
                1,
                sample_digest(0x35),
            );
            let mut session = InteractiveElabSession::open(
                &mut layer,
                user_session,
                Versions::new(1, 1, 1),
                cfg,
                transport,
            )
            .expect("open");

            let r1 = session
                .submit_request(&mut layer, "elaborate:slot1")
                .expect("r1");
            let mut elab_pid = None;
            drive_session_until(&mut layer, &mut session, Duration::from_secs(10), |_, s| {
                if let Some(ElabRequestOutcome::Completed { worker_pid, .. }) =
                    s.take_request_outcome(r1)
                {
                    elab_pid = worker_pid;
                    true
                } else {
                    false
                }
            });
            let elab_pid = elab_pid.expect("elab pid");

            let run_job = layer
                .submit_single(
                    JobSpec::single(user_session, Versions::new(1, 1, 1)),
                    WorkerRoleConfig::Run(RunRoleConfig::new()),
                    JobBudget::new(1, 1_000_000_000),
                    sample_digest(0x36),
                )
                .expect("run job");

            let mut stdout_by_job = BTreeMap::new();
            let mut run_pid = None;
            drive_layer_until(&mut layer, Duration::from_secs(10), |l| {
                drain_stdout(l.backend_mut().inner_mut(), &mut stdout_by_job);
                if let Some(text) = stdout_by_job.get(&run_job)
                    && has_complete_line(text, "ready")
                    && let Some(raw) = parse_complete_kv(text, "PID")
                    && let Ok(pid) = raw.parse::<u32>()
                {
                    run_pid = Some(pid);
                    return true;
                }
                false
            });
            let run_pid = run_pid.expect("run pid");
            assert_eq!(layer.backend().live_count(), 2);
            assert_eq!(layer.backend().max_observed_live(), 2);
            assert!(is_pid_alive(elab_pid) && is_pid_alive(run_pid));

            fs::write(&stop_file, b"go\n").expect("release run job");
            drive_layer_until(&mut layer, Duration::from_secs(10), |l| {
                l.terminal(run_job).is_some()
            });
            assert_eq!(
                layer.terminal(run_job),
                Some(TerminalState::Completed(CompletedOutcome::Succeeded(
                    CompletionKind::Standard
                )))
            );

            // Interactive worker stayed alive throughout.
            let r2 = session
                .submit_request(&mut layer, "elaborate:after-run")
                .expect("r2");
            let mut outcome_r2 = None;
            drive_session_until(&mut layer, &mut session, Duration::from_secs(10), |_, s| {
                if let Some(out) = s.take_request_outcome(r2) {
                    outcome_r2 = Some(out);
                    true
                } else {
                    false
                }
            });
            assert_eq!(
                outcome_r2,
                Some(ElabRequestOutcome::Completed {
                    source_version: 1,
                    payload: "elab:after-run:seq=2".to_owned(),
                    worker_pid: Some(elab_pid),
                    incremental_seq: 2,
                })
            );

            session.close(&mut layer);
            drive_session_until(&mut layer, &mut session, Duration::from_secs(10), |_, s| {
                s.is_closed()
            });
            assert!(layer.shutdown().is_empty());
            stop_dir.cleanup().expect("cleanup");
        }
    }

    #[test]
    fn linux_interactive_elab_session_full_lifecycle_and_version_policy() {
        let clock = ManualClock::new(0);
        let transport = HostElabTransport::new("lifecycle").expect("transport");
        let root = transport.root().to_path_buf();
        let mut stop_dir = HandoffDir::new("lifecycle-stop").expect("stop dir");
        let never_stop = stop_dir.path().join("never.txt");
        let never_stop_clone = never_stop.clone();

        let host = require_cgroup_host(&clock, move |req| match req.role.role() {
            WorkerRole::Compile => {
                elab_cmd(&HostElabTransport::incarnation_dir(&root, req.id), false)
            }
            WorkerRole::Run => HostCommandSpec::new(worker_run_bin()).with_args([
                "--mode".to_owned(),
                "spin".to_owned(),
                "--stop-file".to_owned(),
                never_stop_clone.to_string_lossy().into_owned(),
            ]),
            WorkerRole::Check => unreachable!(),
        });
        let mut layer = JobLayer::new(host, clock);
        let user_session = layer.open_session().expect("user session");
        let cfg = ElabSessionConfig::new(
            JobBudget::new(1, 2_000_000_000),
            1_000_000_000,
            1,
            sample_digest(0x41),
        );
        let mut session = InteractiveElabSession::open(
            &mut layer,
            user_session,
            Versions::new(1, 1, 1),
            cfg,
            transport,
        )
        .expect("open");
        let w1 = session.current_worker_job().expect("w1");
        drive_layer_until(&mut layer, Duration::from_secs(10), |l| {
            l.machine().phase(w1) == Some(JobPhase::Running)
        });

        // 1. Multiple elaborate requests reuse the same OS PID, seq 1..=3, zero terminals.
        let mut pid_1 = None;
        for seq in 1..=3u64 {
            let req = session
                .submit_request(&mut layer, format!("elaborate:step{seq}"))
                .expect("submit");
            let mut got = None;
            drive_session_until(&mut layer, &mut session, Duration::from_secs(10), |_, s| {
                if let Some(out) = s.take_request_outcome(req) {
                    got = Some(out);
                    true
                } else {
                    false
                }
            });
            match got.expect("completed") {
                ElabRequestOutcome::Completed {
                    source_version,
                    payload,
                    worker_pid,
                    incremental_seq,
                } => {
                    assert_eq!(source_version, 1);
                    assert_eq!(payload, format!("elab:step{seq}:seq={seq}"));
                    assert_eq!(incremental_seq, seq);
                    let pid = worker_pid.expect("pid");
                    if let Some(first) = pid_1 {
                        assert_eq!(pid, first);
                    } else {
                        pid_1 = Some(pid);
                    }
                }
                other => panic!("unexpected outcome: {other:?}"),
            }
        }
        let pid_1 = pid_1.expect("pid_1");
        assert!(session.terminated_workers().is_empty());
        let inc1_dir = session
            .transport()
            .active_dir()
            .expect("inc1")
            .to_path_buf();
        assert!(
            list_dir_names(&inc1_dir).is_empty(),
            "consumed req/resp files must be deleted"
        );

        // 2. Per-request cancel keeps same OS PID and deletes cancel/resp files.
        let slow_req = session.submit_request(&mut layer, "slow").expect("slow");
        wait_until_path_removed(
            &inc1_dir.join(format!("req-{}.txt", slow_req.get())),
            Duration::from_secs(5),
        );
        session
            .cancel_request(&mut layer, slow_req)
            .expect("cancel slow");
        let mut slow_out = None;
        drive_session_until(&mut layer, &mut session, Duration::from_secs(10), |_, s| {
            if let Some(out) = s.take_request_outcome(slow_req) {
                slow_out = Some(out);
                true
            } else {
                false
            }
        });
        assert_eq!(slow_out, Some(ElabRequestOutcome::Cancelled));
        assert!(session.terminated_workers().is_empty());
        assert!(list_dir_names(&inc1_dir).is_empty());

        let post_cancel = session
            .submit_request(&mut layer, "elaborate:after-cancel")
            .expect("post cancel");
        let mut post_out = None;
        drive_session_until(&mut layer, &mut session, Duration::from_secs(10), |_, s| {
            if let Some(out) = s.take_request_outcome(post_cancel) {
                post_out = Some(out);
                true
            } else {
                false
            }
        });
        assert_eq!(
            post_out,
            Some(ElabRequestOutcome::Completed {
                source_version: 1,
                payload: "elab:after-cancel:seq=4".to_owned(),
                worker_pid: Some(pid_1),
                incremental_seq: 4,
            })
        );

        // 3. Source-only version advance: normal job on user_session superseded,
        //    interactive worker OS PID unchanged, stale late response dropped.
        let normal_job = layer
            .submit_single(
                JobSpec::single(user_session, Versions::new(1, 1, 1)),
                WorkerRoleConfig::Run(RunRoleConfig::new()),
                JobBudget::new(1, 2_000_000_000),
                sample_digest(0x42),
            )
            .expect("normal job");
        drive_layer_until(&mut layer, Duration::from_secs(10), |l| {
            l.machine().phase(normal_job) == Some(JobPhase::Running)
        });

        let stale_req = session
            .submit_request(&mut layer, "delay-stale-after-cancel")
            .expect("stale req");
        wait_until_path_removed(
            &inc1_dir.join(format!("req-{}.txt", stale_req.get())),
            Duration::from_secs(5),
        );

        let counts = session
            .advance_versions(&mut layer, Versions::new(2, 1, 1))
            .expect("source advance");
        assert_eq!(counts.requested, 1);

        let mut stale_out = None;
        drive_session_until(&mut layer, &mut session, Duration::from_secs(10), |l, s| {
            if stale_out.is_none() {
                stale_out = s.take_request_outcome(stale_req);
            }
            l.terminal(normal_job).is_some() && stale_out.is_some()
        });
        assert!(matches!(
            layer.terminal(normal_job),
            Some(TerminalState::Cancelled(CancelDetail {
                reason: CancelReason::Superseded,
                ..
            }))
        ));
        assert_eq!(stale_out, Some(ElabRequestOutcome::Superseded));
        let notices = session.drain_notices();
        assert!(notices.contains(&ElabSessionNotice::StaleResponseDropped {
            request: stale_req,
            response_source_version: 1,
            current_source_version: 2,
        }));
        assert_eq!(session.current_worker_job(), Some(w1));
        assert!(session.terminated_workers().is_empty());

        let v2_req = session
            .submit_request(&mut layer, "elaborate:v2")
            .expect("v2 req");
        let mut v2_out = None;
        drive_session_until(&mut layer, &mut session, Duration::from_secs(10), |_, s| {
            if let Some(out) = s.take_request_outcome(v2_req) {
                v2_out = Some(out);
                true
            } else {
                false
            }
        });
        assert_eq!(
            v2_out,
            Some(ElabRequestOutcome::Completed {
                source_version: 2,
                payload: "elab:v2:seq=5".to_owned(),
                worker_pid: Some(pid_1),
                incremental_seq: 5,
            })
        );

        // 4. Env version change recycles worker -> new OS PID, seq resets to 1.
        session
            .advance_versions(&mut layer, Versions::new(2, 2, 1))
            .expect("env advance");
        drive_session_until(&mut layer, &mut session, Duration::from_secs(10), |_, s| {
            s.current_worker_job().is_some()
        });
        let w2 = session.current_worker_job().expect("w2");
        drive_layer_until(&mut layer, Duration::from_secs(10), |l| {
            l.machine().phase(w2) == Some(JobPhase::Running)
        });
        assert_ne!(w2, w1);
        assert_eq!(session.terminated_workers().len(), 1);
        assert_eq!(session.terminated_workers()[0].0, w1);
        assert_eq!(layer.take_terminal(w1), None);
        assert!(
            session
                .drain_notices()
                .contains(&ElabSessionNotice::IncrementalStateLost {
                    old_job: w1,
                    new_job: Some(w2),
                    reason: RestartReason::EnvOrSettingsChanged,
                    restart_count: 0,
                })
        );

        let env_req = session
            .submit_request(&mut layer, "elaborate:env2")
            .expect("env req");
        let mut pid_2 = None;
        drive_session_until(&mut layer, &mut session, Duration::from_secs(10), |_, s| {
            if let Some(ElabRequestOutcome::Completed {
                worker_pid,
                incremental_seq,
                ..
            }) = s.take_request_outcome(env_req)
            {
                assert_eq!(incremental_seq, 1);
                pid_2 = worker_pid;
                true
            } else {
                false
            }
        });
        let pid_2 = pid_2.expect("pid_2");
        assert_ne!(pid_2, pid_1);

        // 5. Settings version change recycles worker -> new OS PID, seq resets to 1.
        session
            .advance_versions(&mut layer, Versions::new(2, 2, 2))
            .expect("settings advance");
        drive_session_until(&mut layer, &mut session, Duration::from_secs(10), |_, s| {
            s.current_worker_job().is_some()
        });
        let w3 = session.current_worker_job().expect("w3");
        drive_layer_until(&mut layer, Duration::from_secs(10), |l| {
            l.machine().phase(w3) == Some(JobPhase::Running)
        });
        assert_ne!(w3, w2);
        assert_eq!(session.terminated_workers().len(), 2);
        assert_eq!(session.terminated_workers()[1].0, w2);
        assert_eq!(layer.take_terminal(w2), None);
        assert!(
            session
                .drain_notices()
                .contains(&ElabSessionNotice::IncrementalStateLost {
                    old_job: w2,
                    new_job: Some(w3),
                    reason: RestartReason::EnvOrSettingsChanged,
                    restart_count: 0,
                })
        );

        let set_req = session
            .submit_request(&mut layer, "elaborate:set2")
            .expect("set req");
        let mut pid_3 = None;
        drive_session_until(&mut layer, &mut session, Duration::from_secs(10), |_, s| {
            if let Some(ElabRequestOutcome::Completed {
                worker_pid,
                incremental_seq,
                ..
            }) = s.take_request_outcome(set_req)
            {
                assert_eq!(incremental_seq, 1);
                pid_3 = worker_pid;
                true
            } else {
                false
            }
        });
        let pid_3 = pid_3.expect("pid_3");
        assert_ne!(pid_3, pid_2);
        assert_ne!(pid_3, pid_1);

        // 6. User close -> exact 1 terminal, UserStopped, zero restarts.
        session.close(&mut layer);
        drive_session_until(&mut layer, &mut session, Duration::from_secs(10), |_, s| {
            s.is_closed()
        });
        assert_eq!(
            session.close_reason(),
            Some(SessionCloseReason::UserStopped)
        );
        assert_eq!(session.terminated_workers().len(), 3);
        assert_eq!(session.terminated_workers()[2].0, w3);
        assert!(matches!(
            session.terminated_workers()[2].1,
            TerminalState::Cancelled(CancelDetail {
                reason: CancelReason::UserStop,
                ..
            })
        ));
        assert_eq!(session.current_worker_job(), None);
        assert!(layer.shutdown().is_empty());
        stop_dir.cleanup().expect("cleanup");
    }

    #[test]
    fn linux_interactive_elab_session_hung_force_kill_restart_and_cap() {
        let clock = ManualClock::new(1_000);
        let transport = HostElabTransport::new("hang-restart").expect("transport");
        let root = transport.root().to_path_buf();

        let host = require_cgroup_host(&clock, move |req| {
            elab_cmd(&HostElabTransport::incarnation_dir(&root, req.id), true)
        });
        let mut layer = JobLayer::new(host, clock.clone());
        let user_session = layer.open_session().expect("user session");
        let cfg = ElabSessionConfig::new(
            JobBudget::new(1, 500_000_000),
            200_000_000,
            1,
            sample_digest(0x55),
        );
        let mut session = InteractiveElabSession::open(
            &mut layer,
            user_session,
            Versions::new(1, 1, 1),
            cfg,
            transport,
        )
        .expect("open");

        let w1 = session.current_worker_job().expect("w1");
        drive_layer_until(&mut layer, Duration::from_secs(10), |l| {
            l.machine().phase(w1) == Some(JobPhase::Running)
        });
        let init1 = session
            .submit_request(&mut layer, "elaborate:w1")
            .expect("init1");
        let mut pid_1 = None;
        drive_session_until(&mut layer, &mut session, Duration::from_secs(10), |_, s| {
            if let Some(ElabRequestOutcome::Completed { worker_pid, .. }) =
                s.take_request_outcome(init1)
            {
                pid_1 = worker_pid;
                true
            } else {
                false
            }
        });
        let pid_1 = pid_1.expect("pid_1");
        let inc1_dir = session
            .transport()
            .active_dir()
            .expect("inc1")
            .to_path_buf();

        // First hung request -> force-killed -> restarted with fresh PID.
        let hang1 = session.submit_request(&mut layer, "hang").expect("hang1");
        wait_until_path_removed(
            &inc1_dir.join(format!("req-{}.txt", hang1.get())),
            Duration::from_secs(5),
        );
        session
            .cancel_request(&mut layer, hang1)
            .expect("cancel hang1");
        clock.advance_ns(200_000_000);
        session.poll(&mut layer).expect("poll hang1 cancel timeout");
        clock.advance_ns(500_000_000);
        layer.tick_clock();

        drive_session_until(&mut layer, &mut session, Duration::from_secs(15), |_, s| {
            s.current_worker_job().is_some()
        });
        let w2 = session.current_worker_job().expect("w2");
        assert_ne!(w2, w1);
        assert_eq!(session.terminated_workers().len(), 1);
        assert_eq!(session.terminated_workers()[0].0, w1);
        assert!(session.terminated_workers()[0].1.is_forced());
        assert_eq!(layer.take_terminal(w1), None);
        assert!(!is_pid_alive(pid_1));
        assert_eq!(session.hang_restart_count(), 1);
        assert!(
            session
                .drain_notices()
                .contains(&ElabSessionNotice::IncrementalStateLost {
                    old_job: w1,
                    new_job: Some(w2),
                    reason: RestartReason::HungRequest,
                    restart_count: 1,
                })
        );

        drive_layer_until(&mut layer, Duration::from_secs(10), |l| {
            l.machine().phase(w2) == Some(JobPhase::Running)
        });
        let init2 = session
            .submit_request(&mut layer, "elaborate:w2")
            .expect("init2");
        let mut pid_2 = None;
        drive_session_until(&mut layer, &mut session, Duration::from_secs(10), |_, s| {
            if let Some(ElabRequestOutcome::Completed {
                worker_pid,
                incremental_seq,
                ..
            }) = s.take_request_outcome(init2)
            {
                assert_eq!(incremental_seq, 1);
                pid_2 = worker_pid;
                true
            } else {
                false
            }
        });
        let pid_2 = pid_2.expect("pid_2");
        assert_ne!(pid_2, pid_1);
        let inc2_dir = session
            .transport()
            .active_dir()
            .expect("inc2")
            .to_path_buf();

        // Second hung request exceeds max_restarts=1 -> closes without spawning w3.
        let hang2 = session.submit_request(&mut layer, "hang").expect("hang2");
        wait_until_path_removed(
            &inc2_dir.join(format!("req-{}.txt", hang2.get())),
            Duration::from_secs(5),
        );
        session
            .cancel_request(&mut layer, hang2)
            .expect("cancel hang2");
        clock.advance_ns(200_000_000);
        session.poll(&mut layer).expect("poll hang2 cancel timeout");
        clock.advance_ns(500_000_000);
        layer.tick_clock();

        drive_session_until(&mut layer, &mut session, Duration::from_secs(15), |_, s| {
            s.is_closed()
        });
        assert_eq!(
            session.close_reason(),
            Some(SessionCloseReason::RestartLimitExceeded)
        );
        assert_eq!(session.terminated_workers().len(), 2);
        assert_eq!(session.terminated_workers()[1].0, w2);
        assert!(session.terminated_workers()[1].1.is_forced());
        assert!(!is_pid_alive(pid_2));
        assert_eq!(session.current_worker_job(), None);
        let cap_notices = session.drain_notices();
        assert!(
            cap_notices.contains(&ElabSessionNotice::IncrementalStateLost {
                old_job: w2,
                new_job: None,
                reason: RestartReason::HungRequest,
                restart_count: 1,
            })
        );
        assert!(cap_notices.contains(&ElabSessionNotice::SessionClosed {
            reason: SessionCloseReason::RestartLimitExceeded,
        }));
        assert!(layer.shutdown().is_empty());
    }

    #[test]
    fn linux_interactive_elab_session_fatal_crash_and_fifo_protocol_error_no_restart() {
        // Fatal crash -> WorkerCrash, no restart.
        {
            let clock = ManualClock::new(0);
            let transport = HostElabTransport::new("crash").expect("transport");
            let root = transport.root().to_path_buf();
            let host = require_cgroup_host(&clock, move |req| {
                elab_cmd(&HostElabTransport::incarnation_dir(&root, req.id), false)
            });
            let mut layer = JobLayer::new(host, clock);
            let user_session = layer.open_session().expect("user session");
            let cfg = ElabSessionConfig::new(
                JobBudget::new(1, 1_000_000_000),
                500_000_000,
                2,
                sample_digest(0x61),
            );
            let mut session = InteractiveElabSession::open(
                &mut layer,
                user_session,
                Versions::new(1, 1, 1),
                cfg,
                transport,
            )
            .expect("open");

            let w_crash = session.current_worker_job().expect("w_crash");
            drive_layer_until(&mut layer, Duration::from_secs(10), |l| {
                l.machine().phase(w_crash) == Some(JobPhase::Running)
            });

            let r1 = session
                .submit_request(&mut layer, "elaborate:pre-crash")
                .expect("r1");
            drive_session_until(&mut layer, &mut session, Duration::from_secs(10), |_, s| {
                s.take_request_outcome(r1).is_some()
            });

            let crash_req = session.submit_request(&mut layer, "crash").expect("crash");
            drive_session_until(&mut layer, &mut session, Duration::from_secs(10), |_, s| {
                s.is_closed()
            });
            assert_eq!(
                session.close_reason(),
                Some(SessionCloseReason::FatalWorkerExit(TerminalState::Failed(
                    FailureReason::WorkerCrash
                )))
            );
            assert_eq!(session.terminated_workers().len(), 1);
            assert_eq!(
                session.terminated_workers()[0].1,
                TerminalState::Failed(FailureReason::WorkerCrash)
            );
            assert!(matches!(
                session.take_request_outcome(crash_req),
                Some(ElabRequestOutcome::Failed(_))
            ));
            assert_eq!(session.current_worker_job(), None);
            assert!(layer.shutdown().is_empty());
        }

        // FIFO placed as resp-999.txt -> ProtocolError without hanging, no restart.
        {
            let clock = ManualClock::new(0);
            let transport = HostElabTransport::new("fifo-proto").expect("transport");
            let root = transport.root().to_path_buf();
            let host = require_cgroup_host(&clock, move |req| {
                elab_cmd(&HostElabTransport::incarnation_dir(&root, req.id), false)
            });
            let mut layer = JobLayer::new(host, clock);
            let user_session = layer.open_session().expect("user session");
            let cfg = ElabSessionConfig::new(
                JobBudget::new(1, 1_000_000_000),
                500_000_000,
                2,
                sample_digest(0x62),
            );
            let mut session = InteractiveElabSession::open(
                &mut layer,
                user_session,
                Versions::new(1, 1, 1),
                cfg,
                transport,
            )
            .expect("open");

            let w_fifo = session.current_worker_job().expect("w_fifo");
            drive_layer_until(&mut layer, Duration::from_secs(10), |l| {
                l.machine().phase(w_fifo) == Some(JobPhase::Running)
            });

            let r1 = session
                .submit_request(&mut layer, "elaborate:before-fifo")
                .expect("r1");
            drive_session_until(&mut layer, &mut session, Duration::from_secs(10), |_, s| {
                s.take_request_outcome(r1).is_some()
            });

            let inc_dir = session.transport().active_dir().expect("inc").to_path_buf();
            let fifo_path = inc_dir.join("resp-999.txt");
            let status = Command::new("mkfifo")
                .arg(&fifo_path)
                .status()
                .expect("mkfifo available");
            assert!(status.success(), "mkfifo failed");

            drive_session_until(&mut layer, &mut session, Duration::from_secs(10), |_, s| {
                s.is_closed()
            });
            assert!(!fifo_path.exists());
            assert_eq!(
                session.close_reason(),
                Some(SessionCloseReason::ProtocolError)
            );
            assert_eq!(session.terminated_workers().len(), 1);
            assert_eq!(session.current_worker_job(), None);
            assert!(layer.shutdown().is_empty());
        }
    }
}
