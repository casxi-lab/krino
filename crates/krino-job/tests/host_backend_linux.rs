//! Linux integration tests for [`HostBackend`]: shared backend contract suite
//! on both [`ControllableBackend`] and [`HostBackend`], mandatory unprivileged
//! `systemd-run --user --scope` cgroup v2 enforcement fixtures, `setsid`
//! process-escape teardown in cgroup and fallback modes, background descendant
//! cleanup, consistent exit-code classification, automatic budget argument
//! forwarding, and cgroup path verification safety.

#![cfg(target_os = "linux")]
#![forbid(unsafe_code)]

use std::fs::{self, OpenOptions};
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Mutex, MutexGuard, PoisonError};
use std::time::{Duration, Instant};

// Serialize tests that spawn subprocesses in this integration test binary:
// concurrent fork()/exec() across threads can briefly inherit another child's
// stdio pipe write end during fallback-mode teardown.
static SUBPROCESS_TEST_LOCK: Mutex<()> = Mutex::new(());

fn lock_subprocess_tests() -> MutexGuard<'static, ()> {
    SUBPROCESS_TEST_LOCK
        .lock()
        .unwrap_or_else(PoisonError::into_inner)
}

use krino_job::host::cgroup;
use krino_job::host::reap_adopted_child_if_owned;
use krino_job::{
    BackendEvent, BackendJobRequest, BudgetKind, CancelAck, CancelCount, CancelDetail,
    CancelReason, CgroupPolicy, CheckRoleConfig, CompileRoleConfig, CompletedOutcome,
    CompletionKind, ControllableBackend, ExecutionMode, ExhaustionDetail, FailureReason,
    FinishReport, HandoffDir, HostBackend, HostBackendConfig, HostCommandSpec, HostError,
    JobBackend, JobBudget, JobClock, JobId, JobLayer, JobPhase, JobSpec, MAX_INITIAL_STDIN_BYTES,
    ManualClock, MemoryEnforcement, OutputLimits, RunRoleConfig, SemanticError, SessionId,
    SessionPort, SnapshotDigest, StopCause, StreamLimit, TeardownScope, TerminalState, Versions,
    WorkerRole, WorkerRoleConfig, format_digest_hex,
};

static TEST_TEMP_SEQ: AtomicU64 = AtomicU64::new(1);

fn fixture_bin() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_krino-host-fixture"))
}

fn fixture_cmd(args: &[&str]) -> HostCommandSpec {
    HostCommandSpec::new(fixture_bin()).with_args(args.iter().copied())
}

fn trap_term_cmd(fixture_args: &[&str]) -> HostCommandSpec {
    let mut args = vec![
        "-c".to_owned(),
        r#"trap "" TERM; exec "$@""#.to_owned(),
        "krino-trap".to_owned(),
        fixture_bin().to_string_lossy().into_owned(),
    ];
    args.extend(fixture_args.iter().map(|s| (*s).to_owned()));
    HostCommandSpec::new("/bin/sh").with_args(args)
}

fn unique_temp_path(label: &str) -> PathBuf {
    let seq = TEST_TEMP_SEQ.fetch_add(1, Ordering::Relaxed);
    std::env::temp_dir().join(format!(
        "krino-host-test-{}-{label}-{seq}",
        std::process::id()
    ))
}

fn default_limits() -> OutputLimits {
    OutputLimits::new(StreamLimit::new(4096), 64, 512, 32, 512, 100)
}

fn sample_digest(tag: u8) -> SnapshotDigest {
    SnapshotDigest::new([tag; 32])
}

fn require_cgroup_backend(
    clock: &ManualClock,
    mut config: HostBackendConfig,
    resolver: impl Fn(&BackendJobRequest) -> HostCommandSpec + 'static,
) -> HostBackend {
    config.cgroup_policy = CgroupPolicy::RequireSystemdUserScope;
    HostBackend::new(clock.fork(), config, resolver).expect(
        "CgroupPolicy::RequireSystemdUserScope requires unprivileged systemd-run --user memory delegation",
    )
}

fn drain_until<B, P>(layer: &mut JobLayer<B, ManualClock>, timeout: Duration, mut predicate: P)
where
    B: JobBackend,
    P: FnMut(&mut JobLayer<B, ManualClock>) -> bool,
{
    let deadline = Instant::now() + timeout;
    while Instant::now() < deadline {
        if predicate(layer) {
            return;
        }
        let _ = layer.poll_backend();
        if predicate(layer) {
            return;
        }
        let _ = layer.wait_one_event();
    }
    let _ = layer.poll_backend();
    assert!(
        predicate(layer),
        "condition not satisfied within {} ms",
        timeout.as_millis()
    );
}

fn assert_all_terminal<B: JobBackend>(layer: &JobLayer<B, ManualClock>) {
    for id in layer.machine().job_ids() {
        assert!(
            layer.machine().is_terminal(id),
            "job {id} remained non-terminal after shutdown"
        );
    }
}

fn read_pid_file(path: &Path) -> u32 {
    fs::read_to_string(path)
        .expect("pid file readable")
        .trim()
        .parse::<u32>()
        .expect("valid pid")
}

fn is_pid_alive(pid: u32) -> bool {
    let stat_path = format!("/proc/{pid}/stat");
    match fs::read_to_string(stat_path) {
        Ok(content) => {
            // Format: "<pid> (<comm>) <state> ..."; zombie 'Z' is already dead.
            let state = content
                .rsplit_once(')')
                .and_then(|(_, rest)| rest.split_whitespace().next());
            state != Some("Z")
        }
        Err(_) => false,
    }
}

fn assert_no_zombie_for_pid(pid: u32) {
    let stat_path = format!("/proc/{pid}/stat");
    let deadline = Instant::now() + Duration::from_millis(500);
    loop {
        match fs::read_to_string(&stat_path) {
            Ok(content) => {
                let state = content
                    .rsplit_once(')')
                    .and_then(|(_, rest)| rest.split_whitespace().next());
                if state != Some("Z") {
                    return;
                }
                if Instant::now() >= deadline {
                    panic!("unexpected zombie remained for pid {pid}: {content}");
                }
                std::thread::sleep(Duration::from_millis(10));
            }
            Err(_) => return,
        }
    }
}

fn assert_scope_empty_on_os(scope_path: Option<&str>) {
    let path = scope_path.expect("cgroup v2 job record must carry scope_path");
    let procs = Path::new(path).join("cgroup.procs");
    match fs::read_to_string(&procs) {
        Ok(content) => assert!(
            content.lines().all(|l| l.trim().is_empty()),
            "expected empty cgroup.procs at '{}', found: {content:?}",
            procs.display()
        ),
        Err(e) => assert!(
            e.kind() == std::io::ErrorKind::NotFound || e.raw_os_error() == Some(libc::ENODEV),
            "unexpected error reading '{}': {e}",
            procs.display()
        ),
    }
}

fn collect_channel_text(backend: &mut HostBackend, buf: &mut Vec<u8>) {
    while let Some(chunk) = backend.channel_mut().try_recv_data() {
        buf.extend_from_slice(&chunk.bytes);
    }
}

// ---------------------------------------------------------------------------
// 1. Shared backend contract tests run on BOTH ControllableBackend and HostBackend
// ---------------------------------------------------------------------------

fn run_shared_completion_contract<B, F>(backend: B, clock: ManualClock, mut on_submit: F)
where
    B: JobBackend,
    F: FnMut(&mut B, JobId),
{
    let mut layer = JobLayer::new(backend, clock);
    let session = layer.open_session().expect("session");
    let job = layer
        .submit_single(
            JobSpec::single(session, Versions::new(1, 0, 0)),
            WorkerRoleConfig::Compile(CompileRoleConfig::document_default()),
            JobBudget::new(1, 500),
            sample_digest(0x01),
        )
        .expect("submit");
    assert_eq!(
        layer
            .metadata(job)
            .expect("meta")
            .manifest()
            .execution_mode(),
        ExecutionMode::HostSimulated
    );
    on_submit(layer.backend_mut(), job);
    drain_until(&mut layer, Duration::from_secs(10), |l| {
        l.terminal(job).is_some()
    });
    assert_eq!(
        layer.terminal(job),
        Some(TerminalState::Completed(CompletedOutcome::Succeeded(
            CompletionKind::Standard
        )))
    );
    assert!(layer.shutdown().is_empty());
    assert_all_terminal(&layer);
}

fn run_shared_cancel_contract<B, FQueued, FStart, FReady, FCoop, FKill>(
    backend: B,
    clock: ManualClock,
    mut on_after_queued_cancel: FQueued,
    mut on_start: FStart,
    mut is_ready: FReady,
    mut on_coop: FCoop,
    mut on_kill: FKill,
) where
    B: JobBackend,
    FQueued: FnMut(&mut B, JobId),
    FStart: FnMut(&mut B, JobId),
    FReady: FnMut(&mut B, JobId) -> bool,
    FCoop: FnMut(&mut B, JobId),
    FKill: FnMut(&mut B, JobId),
{
    let mut layer = JobLayer::new(backend, clock.clone());
    let session = layer.open_session().expect("session");
    let role = WorkerRoleConfig::Compile(CompileRoleConfig::document_default());

    let queued = layer
        .submit_single(
            JobSpec::single(session, Versions::new(1, 0, 0)),
            role,
            JobBudget::new(1, 200),
            sample_digest(0x11),
        )
        .expect("queued");
    assert_eq!(
        layer.cancel(queued, CancelReason::UserStop),
        CancelAck::Cancelled
    );
    assert_eq!(
        layer.terminal(queued),
        Some(TerminalState::Cancelled(CancelDetail {
            reason: CancelReason::UserStop,
            forced: false,
            budget_note: None,
        }))
    );
    on_after_queued_cancel(layer.backend_mut(), queued);

    let coop = layer
        .submit_single(
            JobSpec::single(session, Versions::new(2, 0, 0)),
            role,
            JobBudget::new(1, 200),
            sample_digest(0x12),
        )
        .expect("coop");
    on_start(layer.backend_mut(), coop);
    drain_until(&mut layer, Duration::from_secs(10), |l| {
        l.machine().phase(coop) == Some(JobPhase::Running) && is_ready(l.backend_mut(), coop)
    });
    assert_eq!(
        layer.cancel(coop, CancelReason::UserStop),
        CancelAck::Requested
    );
    on_coop(layer.backend_mut(), coop);
    drain_until(&mut layer, Duration::from_secs(10), |l| {
        l.terminal(coop).is_some()
    });
    assert_eq!(
        layer.terminal(coop),
        Some(TerminalState::Cancelled(CancelDetail {
            reason: CancelReason::UserStop,
            forced: false,
            budget_note: None,
        }))
    );

    let forced = layer
        .submit_single(
            JobSpec::single(session, Versions::new(3, 0, 0)),
            role,
            JobBudget::new(1, 200),
            sample_digest(0x13),
        )
        .expect("forced");
    on_start(layer.backend_mut(), forced);
    drain_until(&mut layer, Duration::from_secs(10), |l| {
        l.machine().phase(forced) == Some(JobPhase::Running) && is_ready(l.backend_mut(), forced)
    });
    assert_eq!(
        layer.cancel(forced, CancelReason::UserStop),
        CancelAck::Requested
    );
    clock.advance_ns(199);
    layer.tick_clock();
    assert_eq!(layer.terminal(forced), None);

    clock.advance_ns(1);
    layer.tick_clock();
    on_kill(layer.backend_mut(), forced);
    drain_until(&mut layer, Duration::from_secs(10), |l| {
        l.terminal(forced).is_some()
    });
    assert_eq!(
        layer.terminal(forced),
        Some(TerminalState::Cancelled(CancelDetail {
            reason: CancelReason::UserStop,
            forced: true,
            budget_note: None,
        }))
    );

    assert!(layer.shutdown().is_empty());
    assert_all_terminal(&layer);
}

fn run_shared_time_budget_contract<B, FStart, FReady, FKill>(
    backend: B,
    clock: ManualClock,
    mut on_start: FStart,
    mut is_ready: FReady,
    mut on_kill: FKill,
) where
    B: JobBackend,
    FStart: FnMut(&mut B, JobId),
    FReady: FnMut(&mut B, JobId) -> bool,
    FKill: FnMut(&mut B, JobId),
{
    let mut layer = JobLayer::new(backend, clock.clone());
    let session = layer.open_session().expect("session");
    let job = layer
        .submit_single(
            JobSpec::single(session, Versions::new(1, 0, 0)),
            WorkerRoleConfig::Compile(CompileRoleConfig::document_default()),
            JobBudget::new(1, 250).with_time_limit_ns(Some(1_000)),
            sample_digest(0x21),
        )
        .expect("timed job");
    on_start(layer.backend_mut(), job);
    drain_until(&mut layer, Duration::from_secs(10), |l| {
        l.machine().phase(job) == Some(JobPhase::Running) && is_ready(l.backend_mut(), job)
    });

    clock.advance_ns(1_000);
    assert!(!layer.wait_one_event());
    layer.tick_clock();
    assert_eq!(
        layer.machine().phase(job),
        Some(JobPhase::Stopping {
            cause: StopCause::Budget(BudgetKind::Time),
            grace_expired: false,
        })
    );

    clock.advance_ns(250);
    assert!(!layer.wait_one_event());
    layer.tick_clock();
    on_kill(layer.backend_mut(), job);
    drain_until(&mut layer, Duration::from_secs(10), |l| {
        l.terminal(job).is_some()
    });
    assert_eq!(
        layer.terminal(job),
        Some(TerminalState::ResourceExhausted(ExhaustionDetail {
            kind: BudgetKind::Time,
            forced: true,
        }))
    );

    assert!(layer.shutdown().is_empty());
    assert_all_terminal(&layer);
}

fn run_shared_session_and_shutdown_contract<B, FStart, FFinish>(
    backend: B,
    clock: ManualClock,
    mut on_start: FStart,
    mut on_finish: FFinish,
) where
    B: JobBackend,
    FStart: FnMut(&mut B, JobId),
    FFinish: FnMut(&mut B, JobId),
{
    let mut layer = JobLayer::new(backend, clock);
    let s_a = layer.open_session().expect("session a");
    let s_b = layer.open_session().expect("session b");
    let role = WorkerRoleConfig::Run(RunRoleConfig::new());
    let budget = JobBudget::new(1, 500);

    let a_v1 = layer
        .submit_single(
            JobSpec::single(s_a, Versions::new(1, 0, 0)),
            role,
            budget,
            sample_digest(0x31),
        )
        .expect("a_v1");
    let a_v2 = layer
        .submit_single(
            JobSpec::single(s_a, Versions::new(2, 0, 0)),
            role,
            budget,
            sample_digest(0x32),
        )
        .expect("a_v2");
    let b_v1 = layer
        .submit_single(
            JobSpec::single(s_b, Versions::new(1, 0, 0)),
            role,
            budget,
            sample_digest(0x33),
        )
        .expect("b_v1");

    for id in [a_v1, a_v2, b_v1] {
        on_start(layer.backend_mut(), id);
    }
    drain_until(&mut layer, Duration::from_secs(10), |l| {
        l.machine().phase(a_v1) == Some(JobPhase::Running)
            && l.machine().phase(a_v2) == Some(JobPhase::Running)
            && l.machine().phase(b_v1) == Some(JobPhase::Running)
    });

    assert_eq!(
        layer.advance_versions(s_a, Versions::new(2, 0, 0)),
        CancelCount {
            queued: 0,
            requested: 1,
        }
    );
    assert_eq!(
        layer.cancel_session(s_a),
        CancelCount {
            queued: 0,
            requested: 1,
        }
    );
    assert_eq!(layer.machine().phase(b_v1), Some(JobPhase::Running));

    on_finish(layer.backend_mut(), a_v1);
    assert!(layer.shutdown().is_empty());
    assert!(layer.is_shutdown());
    assert_all_terminal(&layer);
}

#[test]
fn shared_contracts_pass_on_controllable_and_host_backends() {
    let _guard = lock_subprocess_tests();
    run_shared_completion_contract(
        ControllableBackend::new(),
        ManualClock::new(10),
        |backend, job| {
            backend.push_event(BackendEvent::Started(job));
            backend.push_event(BackendEvent::Finished {
                job,
                report: FinishReport::CompletedOk,
            });
        },
    );
    run_shared_cancel_contract(
        ControllableBackend::new(),
        ManualClock::new(10),
        |_, _| {},
        |b, id| b.push_event(BackendEvent::Started(id)),
        |_, _| true,
        |b, id| {
            b.push_event(BackendEvent::Finished {
                job: id,
                report: FinishReport::Cancelled,
            });
        },
        |b, id| b.push_event(BackendEvent::ForcedKill(id)),
    );
    run_shared_time_budget_contract(
        ControllableBackend::new(),
        ManualClock::new(100),
        |b, id| b.push_event(BackendEvent::Started(id)),
        |_, _| true,
        |b, id| b.push_event(BackendEvent::ForcedKill(id)),
    );
    run_shared_session_and_shutdown_contract(
        ControllableBackend::new(),
        ManualClock::new(0),
        |b, id| b.push_event(BackendEvent::Started(id)),
        |b, id| {
            b.push_event(BackendEvent::Finished {
                job: id,
                report: FinishReport::Cancelled,
            });
        },
    );

    let clock_ok = ManualClock::new(10);
    let backend_ok = require_cgroup_backend(
        &clock_ok,
        HostBackendConfig::new(CgroupPolicy::RequireSystemdUserScope, default_limits()),
        |_| fixture_cmd(&["--mode", "ok"]),
    );
    run_shared_completion_contract(backend_ok, clock_ok, |_, _| {});

    let clock_cancel = ManualClock::new(10);
    let backend_cancel = HostBackend::new(
        clock_cancel.fork(),
        HostBackendConfig::new(CgroupPolicy::ForceFallbackNoCgroup, default_limits()),
        |req| match req.versions.source {
            1 | 2 => fixture_cmd(&["--mode", "spin"]),
            _ => trap_term_cmd(&["--mode", "spin"]),
        },
    )
    .expect("fallback host backend");
    let mut ready_by_job: std::collections::BTreeMap<JobId, Vec<u8>> =
        std::collections::BTreeMap::new();
    run_shared_cancel_contract(
        backend_cancel,
        clock_cancel,
        |b, queued| {
            let rec = b.record(queued).expect("queued host record");
            assert!(rec.stop_timeline.last_worker_stopped_ns.is_some());
            assert!(rec.stop_timeline.killed);
            assert_eq!(rec.teardown_scope, TeardownScope::ProcessGroupOnly);
        },
        |_, _| {},
        |b, id| {
            while let Some(chunk) = b.channel_mut().try_recv_data() {
                ready_by_job
                    .entry(chunk.job)
                    .or_default()
                    .extend_from_slice(&chunk.bytes);
            }
            ready_by_job
                .get(&id)
                .is_some_and(|buf| String::from_utf8_lossy(buf).contains("ready"))
        },
        |_, _| {},
        |_, _| {},
    );

    let clock_time = ManualClock::new(100);
    let backend_time = require_cgroup_backend(
        &clock_time,
        HostBackendConfig::new(CgroupPolicy::RequireSystemdUserScope, default_limits()),
        |_| trap_term_cmd(&["--mode", "spin"]),
    );
    let mut time_ready = Vec::new();
    run_shared_time_budget_contract(
        backend_time,
        clock_time,
        |_, _| {},
        |b, _| {
            collect_channel_text(b, &mut time_ready);
            String::from_utf8_lossy(&time_ready).contains("ready")
        },
        |_, _| {},
    );

    let clock_sess = ManualClock::new(0);
    let backend_sess = require_cgroup_backend(
        &clock_sess,
        HostBackendConfig::new(CgroupPolicy::RequireSystemdUserScope, default_limits()),
        |_| trap_term_cmd(&["--mode", "spin"]),
    );
    run_shared_session_and_shutdown_contract(backend_sess, clock_sess, |_, _| {}, |_, _| {});
}

// ---------------------------------------------------------------------------
// 2. Mandatory systemd-run --user cgroup v2 enforcement fixtures
// ---------------------------------------------------------------------------

#[test]
fn cgroup_infinite_and_cooperative_loop_stop_timelines() {
    let _guard = lock_subprocess_tests();
    let clock = ManualClock::new(1_000);
    let backend = require_cgroup_backend(
        &clock,
        HostBackendConfig::new(CgroupPolicy::RequireSystemdUserScope, default_limits()),
        |req| {
            if req.versions.source == 1 {
                trap_term_cmd(&["--mode", "spin"])
            } else {
                fixture_cmd(&["--mode", "spin"])
            }
        },
    );
    assert!(backend.uses_cgroup_v2());
    let mut layer = JobLayer::new(backend, clock.clone());
    let session = layer.open_session().expect("session");
    let role = WorkerRoleConfig::Compile(CompileRoleConfig::document_default());
    let budget =
        JobBudget::new(1, 500).with_memory_limits(Some(16 * 1024 * 1024), Some(64 * 1024 * 1024));

    // Infinite loop ignoring SIGTERM -> grace expiry -> cgroup.kill -> forced=true.
    let inf_job = layer
        .submit_single(
            JobSpec::single(session, Versions::new(1, 0, 0)),
            role,
            budget,
            sample_digest(0x41),
        )
        .expect("submit infinite");
    let mut inf_ready = Vec::new();
    drain_until(&mut layer, Duration::from_secs(10), |l| {
        collect_channel_text(l.backend_mut(), &mut inf_ready);
        l.machine().phase(inf_job) == Some(JobPhase::Running)
            && String::from_utf8_lossy(&inf_ready).contains("ready")
    });
    assert_eq!(
        layer.cancel(inf_job, CancelReason::UserStop),
        CancelAck::Requested
    );
    clock.advance_ns(500);
    layer.tick_clock();
    drain_until(&mut layer, Duration::from_secs(10), |l| {
        l.terminal(inf_job).is_some()
    });
    assert_eq!(
        layer.terminal(inf_job),
        Some(TerminalState::Cancelled(CancelDetail {
            reason: CancelReason::UserStop,
            forced: true,
            budget_note: None,
        }))
    );
    let inf_rec = layer.backend().record(inf_job).expect("inf record");
    assert_eq!(inf_rec.execution_mode, ExecutionMode::HostSimulated);
    assert!(inf_rec.memory_enforcement.is_enforced());
    assert!(inf_rec.stop_timeline.is_complete());
    assert!(inf_rec.stop_timeline.is_monotonic());
    assert!(
        inf_rec.stop_timeline.acked_ns < inf_rec.stop_timeline.publishing_stopped_ns,
        "publishing_stopped_ns must be recorded after grace advance, not at acked_ns: {:?}",
        inf_rec.stop_timeline
    );
    assert!(inf_rec.stop_timeline.killed);
    assert!(!inf_rec.stop_timeline.worker_reused);
    assert_eq!(inf_rec.teardown_scope, TeardownScope::ProcessTreeConfirmed);
    assert_scope_empty_on_os(inf_rec.scope_path.as_deref());

    // Cooperative loop -> SIGTERM -> forced=false.
    let coop_job = layer
        .submit_single(
            JobSpec::single(session, Versions::new(2, 0, 0)),
            role,
            budget,
            sample_digest(0x42),
        )
        .expect("submit cooperative");
    drain_until(&mut layer, Duration::from_secs(10), |l| {
        l.machine().phase(coop_job) == Some(JobPhase::Running)
    });
    clock.advance_ns(50);
    assert_eq!(
        layer.cancel(coop_job, CancelReason::UserStop),
        CancelAck::Requested
    );
    drain_until(&mut layer, Duration::from_secs(10), |l| {
        l.terminal(coop_job).is_some()
    });
    assert_eq!(
        layer.terminal(coop_job),
        Some(TerminalState::Cancelled(CancelDetail {
            reason: CancelReason::UserStop,
            forced: false,
            budget_note: None,
        }))
    );
    let coop_rec = layer.backend().record(coop_job).expect("coop record");
    assert!(coop_rec.stop_timeline.is_complete());
    assert!(coop_rec.stop_timeline.is_monotonic());
    assert!(!coop_rec.stop_timeline.killed);
    assert!(!coop_rec.stop_timeline.worker_reused);
    assert_scope_empty_on_os(coop_rec.scope_path.as_deref());

    // Immediate queued cancel (stop_queued) under RequireSystemdUserScope.
    let queued_job = layer
        .submit_single(
            JobSpec::single(session, Versions::new(3, 0, 0)),
            role,
            budget,
            sample_digest(0x43),
        )
        .expect("submit queued");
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

    assert!(layer.shutdown().is_empty());
}

#[test]
fn cgroup_output_flood_and_silent_stdout_stderr_interleaving() {
    let _guard = lock_subprocess_tests();
    let clock = ManualClock::new(10);
    let mut cfg = HostBackendConfig::new(CgroupPolicy::RequireSystemdUserScope, default_limits());
    cfg.channel_max_chunks = 2;
    cfg.channel_max_bytes = 4096;
    cfg.drain_chunk_size = 1024;
    cfg.drain_max_chunks_per_call = 4;

    let backend = require_cgroup_backend(&clock, cfg, |req| {
        if req.versions.source == 1 {
            trap_term_cmd(&["--mode", "flood", "--stderr-too"])
        } else {
            fixture_cmd(&["--mode", "silent-stdout-stderr"])
        }
    });
    let mut layer = JobLayer::new(backend, clock.clone());
    let session = layer.open_session().expect("session");
    let role = WorkerRoleConfig::Compile(CompileRoleConfig::document_default());

    let flood_job = layer
        .submit_single(
            JobSpec::single(session, Versions::new(1, 0, 0)),
            role,
            JobBudget::new(1, 300)
                .with_max_output_bytes(Some(16 * 1024))
                .with_memory_limits(None, Some(64 * 1024 * 1024)),
            sample_digest(0x51),
        )
        .expect("submit flood");

    drain_until(&mut layer, Duration::from_secs(10), |l| {
        matches!(
            l.machine().phase(flood_job),
            Some(JobPhase::Stopping {
                cause: StopCause::Budget(BudgetKind::Output),
                ..
            })
        )
    });
    clock.advance_ns(300);
    layer.tick_clock();
    drain_until(&mut layer, Duration::from_secs(10), |l| {
        l.terminal(flood_job).is_some()
    });
    assert_eq!(
        layer.terminal(flood_job),
        Some(TerminalState::ResourceExhausted(ExhaustionDetail {
            kind: BudgetKind::Output,
            forced: true,
        }))
    );

    let flood_rec = layer.backend().record(flood_job).expect("flood record");
    assert_scope_empty_on_os(flood_rec.scope_path.as_deref());
    let summary = flood_rec.output_summary.as_ref().expect("output summary");
    assert!(summary.output_budget_exceeded);
    assert!(summary.total_raw_bytes > 16 * 1024);
    assert!(summary.dropped_channel_chunks > 0);
    assert!(summary.dropped_channel_bytes > 0);
    assert_eq!(
        layer
            .backend()
            .channel()
            .dropped_data_chunks_for_job(flood_job),
        0
    );
    assert_eq!(
        layer
            .backend()
            .channel()
            .dropped_data_bytes_for_job(flood_job),
        0
    );
    assert_eq!(layer.backend().channel().pending_data_chunks(), 0);
    let _ = layer.poll_backend();
    let _ = layer.wait_one_event();
    assert_eq!(
        layer
            .backend()
            .channel()
            .dropped_data_chunks_for_job(flood_job),
        0
    );
    assert_eq!(
        layer
            .backend()
            .channel()
            .dropped_data_bytes_for_job(flood_job),
        0
    );

    let sibling_job = layer
        .submit_single(
            JobSpec::single(session, Versions::new(2, 0, 0)),
            role,
            JobBudget::new(1, 500).with_memory_limits(None, Some(64 * 1024 * 1024)),
            sample_digest(0x52),
        )
        .expect("submit sibling");

    let mut observed_stderr = Vec::new();
    drain_until(&mut layer, Duration::from_secs(10), |l| {
        collect_channel_text(l.backend_mut(), &mut observed_stderr);
        String::from_utf8_lossy(&observed_stderr).contains("stderr-line-3")
    });
    assert_eq!(
        layer.cancel(sibling_job, CancelReason::UserStop),
        CancelAck::Requested
    );
    drain_until(&mut layer, Duration::from_secs(10), |l| {
        l.terminal(sibling_job).is_some()
    });
    assert_eq!(
        layer.terminal(sibling_job),
        Some(TerminalState::Cancelled(CancelDetail {
            reason: CancelReason::UserStop,
            forced: false,
            budget_note: None,
        }))
    );

    assert!(layer.shutdown().is_empty());
}

#[test]
fn cgroup_slow_memory_growth_soft_threshold_cooperative_and_forced() {
    let _guard = lock_subprocess_tests();
    let clock = ManualClock::new(10);
    let backend = require_cgroup_backend(
        &clock,
        HostBackendConfig::new(CgroupPolicy::RequireSystemdUserScope, default_limits()),
        |req| {
            if req.versions.source == 1 {
                trap_term_cmd(&["--mode", "slow-mem", "--step-ms", "50"])
            } else {
                fixture_cmd(&["--mode", "slow-mem", "--step-ms", "40"])
            }
        },
    );
    let mut layer = JobLayer::new(backend, clock.clone());
    let session = layer.open_session().expect("session");
    let role = WorkerRoleConfig::Compile(CompileRoleConfig::document_default());
    let budget =
        JobBudget::new(1, 400).with_memory_limits(Some(16 * 1024 * 1024), Some(64 * 1024 * 1024));

    let forced_mem = layer
        .submit_single(
            JobSpec::single(session, Versions::new(1, 0, 0)),
            role,
            budget,
            sample_digest(0x61),
        )
        .expect("submit forced slow-mem");
    drain_until(&mut layer, Duration::from_secs(10), |l| {
        matches!(
            l.machine().phase(forced_mem),
            Some(JobPhase::Stopping {
                cause: StopCause::Budget(BudgetKind::Memory),
                ..
            })
        )
    });
    clock.advance_ns(400);
    layer.tick_clock();
    drain_until(&mut layer, Duration::from_secs(10), |l| {
        l.terminal(forced_mem).is_some()
    });
    assert_eq!(
        layer.terminal(forced_mem),
        Some(TerminalState::ResourceExhausted(ExhaustionDetail {
            kind: BudgetKind::Memory,
            forced: true,
        }))
    );
    assert_scope_empty_on_os(
        layer
            .backend()
            .record(forced_mem)
            .expect("forced mem record")
            .scope_path
            .as_deref(),
    );

    let coop_mem = layer
        .submit_single(
            JobSpec::single(session, Versions::new(2, 0, 0)),
            role,
            budget,
            sample_digest(0x62),
        )
        .expect("submit coop slow-mem");
    drain_until(&mut layer, Duration::from_secs(10), |l| {
        l.terminal(coop_mem).is_some()
    });
    assert_eq!(
        layer.terminal(coop_mem),
        Some(TerminalState::ResourceExhausted(ExhaustionDetail {
            kind: BudgetKind::Memory,
            forced: false,
        }))
    );
    assert_scope_empty_on_os(
        layer
            .backend()
            .record(coop_mem)
            .expect("coop mem record")
            .scope_path
            .as_deref(),
    );

    assert!(layer.shutdown().is_empty());
}

#[test]
fn cgroup_sudden_oom_and_prior_cancel_oom_classification() {
    let _guard = lock_subprocess_tests();
    let clock = ManualClock::new(10);
    let backend = require_cgroup_backend(
        &clock,
        HostBackendConfig::new(CgroupPolicy::RequireSystemdUserScope, default_limits()),
        |req| {
            if req.versions.source == 1 {
                fixture_cmd(&["--mode", "sudden-oom"])
            } else {
                HostCommandSpec::new("/bin/sh")
                    .with_args([
                        "-c".to_owned(),
                        r#"trap 'kill $! 2>/dev/null || true; exec "$1" --mode sudden-oom' TERM; printf 'armed\n'; while :; do sleep 1 >/dev/null 2>&1 & wait $!; done"#
                            .to_owned(),
                        "krino-oom-arm".to_owned(),
                        fixture_bin().to_string_lossy().into_owned(),
                    ])
                    .with_forward_budget_args(false)
            }
        },
    );
    let mut layer = JobLayer::new(backend, clock);
    let session = layer.open_session().expect("session");
    let role = WorkerRoleConfig::Compile(CompileRoleConfig::document_default());
    let oom_budget = JobBudget::new(1, 500).with_memory_limits(None, Some(48 * 1024 * 1024));

    let oom_job = layer
        .submit_single(
            JobSpec::single(session, Versions::new(1, 0, 0)),
            role,
            oom_budget,
            sample_digest(0x71),
        )
        .expect("submit oom");
    drain_until(&mut layer, Duration::from_secs(10), |l| {
        l.terminal(oom_job).is_some()
    });
    assert_eq!(
        layer.terminal(oom_job),
        Some(TerminalState::ResourceExhausted(ExhaustionDetail {
            kind: BudgetKind::Memory,
            forced: true,
        }))
    );

    let race_job = layer
        .submit_single(
            JobSpec::single(session, Versions::new(2, 0, 0)),
            role,
            oom_budget,
            sample_digest(0x72),
        )
        .expect("submit cancel+oom");
    let mut armed_buf = Vec::new();
    drain_until(&mut layer, Duration::from_secs(10), |l| {
        collect_channel_text(l.backend_mut(), &mut armed_buf);
        l.machine().phase(race_job) == Some(JobPhase::Running)
            && String::from_utf8_lossy(&armed_buf).contains("armed")
    });
    assert_eq!(
        layer.cancel(race_job, CancelReason::UserStop),
        CancelAck::Requested
    );
    drain_until(&mut layer, Duration::from_secs(10), |l| {
        l.terminal(race_job).is_some()
    });
    assert_eq!(
        layer.terminal(race_job),
        Some(TerminalState::Cancelled(CancelDetail {
            reason: CancelReason::UserStop,
            forced: true,
            budget_note: Some(BudgetKind::Memory),
        }))
    );

    assert!(layer.shutdown().is_empty());
}

// ---------------------------------------------------------------------------
// 3. setsid escape & background closed-stdio descendant cleanup
// ---------------------------------------------------------------------------

#[test]
fn setsid_escape_killed_atomically_in_cgroup_and_non_hanging_in_fallback() {
    let _guard = lock_subprocess_tests();
    // A. Cgroup v2 mode kills the setsid grandchild atomically via cgroup.kill.
    let cg_pid_file = unique_temp_path("setsid-cg.pid");
    let _ = fs::remove_file(&cg_pid_file);
    let cg_pid_str = cg_pid_file.to_string_lossy().into_owned();
    let cg_clock = ManualClock::new(10);
    let cg_backend = require_cgroup_backend(
        &cg_clock,
        HostBackendConfig::new(CgroupPolicy::RequireSystemdUserScope, default_limits()),
        move |_| trap_term_cmd(&["--mode", "setsid-escape", "--pid-file", &cg_pid_str]),
    );
    let mut cg_layer = JobLayer::new(cg_backend, cg_clock.clone());
    let cg_session = cg_layer.open_session().expect("session");
    let cg_job = cg_layer
        .submit_single(
            JobSpec::single(cg_session, Versions::new(1, 0, 0)),
            WorkerRoleConfig::Run(RunRoleConfig::new()),
            JobBudget::new(1, 200).with_memory_limits(None, Some(64 * 1024 * 1024)),
            sample_digest(0x81),
        )
        .expect("submit cg setsid");

    let mut ready_buf = Vec::new();
    drain_until(&mut cg_layer, Duration::from_secs(10), |l| {
        collect_channel_text(l.backend_mut(), &mut ready_buf);
        l.machine().phase(cg_job) == Some(JobPhase::Running)
            && String::from_utf8_lossy(&ready_buf).contains("ready")
            && cg_pid_file.exists()
    });
    let cg_grandchild_pid = read_pid_file(&cg_pid_file);
    assert!(
        is_pid_alive(cg_grandchild_pid),
        "grandchild should be alive"
    );

    assert_eq!(
        cg_layer.cancel(cg_job, CancelReason::UserStop),
        CancelAck::Requested
    );
    cg_clock.advance_ns(200);
    cg_layer.tick_clock();
    drain_until(&mut cg_layer, Duration::from_secs(10), |l| {
        l.terminal(cg_job).is_some()
    });
    assert_eq!(
        cg_layer.terminal(cg_job),
        Some(TerminalState::Cancelled(CancelDetail {
            reason: CancelReason::UserStop,
            forced: true,
            budget_note: None,
        }))
    );
    let cg_rec = cg_layer.backend().record(cg_job).expect("cg setsid record");
    assert!(cg_rec.stop_timeline.last_worker_stopped_ns.is_some());
    assert_eq!(cg_rec.teardown_scope, TeardownScope::ProcessTreeConfirmed);
    assert_scope_empty_on_os(cg_rec.scope_path.as_deref());
    assert!(
        !is_pid_alive(cg_grandchild_pid),
        "cgroup.kill must terminate escaped setsid grandchild {cg_grandchild_pid}"
    );
    assert_no_zombie_for_pid(cg_grandchild_pid);
    assert!(cg_layer.shutdown().is_empty());
    let _ = fs::remove_file(&cg_pid_file);

    // B. Fallback mode stops without hanging, records honest teardown_note and
    // leaves last_worker_stopped_ns / reusable_ns as None while pipe stays held.
    let fb_pid_file = unique_temp_path("setsid-fb.pid");
    let fb_stop_file = unique_temp_path("setsid-fb.stop");
    let _ = fs::remove_file(&fb_pid_file);
    let _ = fs::remove_file(&fb_stop_file);
    let fb_pid_str = fb_pid_file.to_string_lossy().into_owned();
    let fb_stop_str = fb_stop_file.to_string_lossy().into_owned();
    let fb_clock = ManualClock::new(10);
    let fb_backend = HostBackend::new(
        fb_clock.fork(),
        HostBackendConfig::new(CgroupPolicy::ForceFallbackNoCgroup, default_limits()),
        move |_| {
            trap_term_cmd(&[
                "--mode",
                "setsid-escape",
                "--pid-file",
                &fb_pid_str,
                "--stop-file",
                &fb_stop_str,
            ])
        },
    )
    .expect("fallback backend");
    assert!(!fb_backend.uses_cgroup_v2());
    let mut fb_layer = JobLayer::new(fb_backend, fb_clock.clone());
    let fb_session = fb_layer.open_session().expect("session");
    let fb_job = fb_layer
        .submit_single(
            JobSpec::single(fb_session, Versions::new(1, 0, 0)),
            WorkerRoleConfig::Run(RunRoleConfig::new()),
            JobBudget::new(1, 200).with_memory_limits(None, Some(64 * 1024 * 1024)),
            sample_digest(0x82),
        )
        .expect("submit fb setsid");

    let mut fb_ready = Vec::new();
    drain_until(&mut fb_layer, Duration::from_secs(10), |l| {
        collect_channel_text(l.backend_mut(), &mut fb_ready);
        l.machine().phase(fb_job) == Some(JobPhase::Running)
            && String::from_utf8_lossy(&fb_ready).contains("ready")
            && fb_pid_file.exists()
    });
    let fb_grandchild_pid = read_pid_file(&fb_pid_file);

    assert_eq!(
        fb_layer.cancel(fb_job, CancelReason::UserStop),
        CancelAck::Requested
    );
    fb_clock.advance_ns(200);
    fb_layer.tick_clock();
    drain_until(&mut fb_layer, Duration::from_secs(10), |l| {
        l.terminal(fb_job).is_some()
    });
    assert_eq!(
        fb_layer.terminal(fb_job),
        Some(TerminalState::Cancelled(CancelDetail {
            reason: CancelReason::UserStop,
            forced: true,
            budget_note: None,
        }))
    );

    let fb_rec = fb_layer.backend().record(fb_job).expect("fb record");
    assert!(matches!(
        fb_rec.memory_enforcement,
        MemoryEnforcement::UnenforcedNoCgroup { .. }
    ));
    assert!(
        fb_rec
            .memory_enforcement
            .to_string()
            .contains("host has no enforced memory budget")
    );
    assert_eq!(fb_rec.stop_timeline.last_worker_stopped_ns, None);
    assert_eq!(fb_rec.stop_timeline.reusable_ns, None);
    assert_eq!(fb_rec.teardown_scope, TeardownScope::Unconfirmed);
    assert!(
        fb_rec.teardown_note.is_some(),
        "fallback setsid escape with open pipe must record teardown_note"
    );

    if is_pid_alive(fb_grandchild_pid)
        && let Ok(status) = fs::read_to_string(format!("/proc/{fb_grandchild_pid}/status"))
    {
        let ppid = status
            .lines()
            .find_map(|line| line.strip_prefix("PPid:"))
            .and_then(|val| val.trim().parse::<u32>().ok());
        assert_eq!(
            ppid,
            Some(std::process::id()),
            "PR_SET_CHILD_SUBREAPER must adopt escaped setsid grandchild {fb_grandchild_pid}"
        );
    }

    assert!(fb_layer.shutdown().is_empty());

    // Stop hold-pipe cleanly via --stop-file and reap via owned-child helper (zero signaling).
    fs::write(&fb_stop_file, b"stop\n").expect("write stop file");
    let clean_deadline = Instant::now() + Duration::from_secs(3);
    while is_pid_alive(fb_grandchild_pid) && Instant::now() < clean_deadline {
        let _ = reap_adopted_child_if_owned(fb_grandchild_pid);
        std::thread::sleep(Duration::from_millis(10));
    }
    let _ = reap_adopted_child_if_owned(fb_grandchild_pid);
    assert!(
        !is_pid_alive(fb_grandchild_pid),
        "fallback cleanup must terminate and reap setsid grandchild {fb_grandchild_pid}"
    );
    let _ = fs::remove_file(&fb_pid_file);
    let _ = fs::remove_file(&fb_stop_file);
}

#[test]
fn bg_closed_stdio_descendant_is_swept_on_normal_exit_in_both_modes() {
    let _guard = lock_subprocess_tests();
    for policy in [
        CgroupPolicy::RequireSystemdUserScope,
        CgroupPolicy::ForceFallbackNoCgroup,
    ] {
        let pid_file = unique_temp_path("bg-closed.pid");
        let _ = fs::remove_file(&pid_file);
        let pid_str = pid_file.to_string_lossy().into_owned();
        let clock = ManualClock::new(10);
        let backend = HostBackend::new(
            clock.fork(),
            HostBackendConfig::new(policy, default_limits()),
            move |_| fixture_cmd(&["--mode", "bg-closed-stdio", "--pid-file", &pid_str]),
        )
        .expect("backend init");
        let mut layer = JobLayer::new(backend, clock);
        let session = layer.open_session().expect("session");
        let job = layer
            .submit_single(
                JobSpec::single(session, Versions::new(1, 0, 0)),
                WorkerRoleConfig::Run(RunRoleConfig::new()),
                JobBudget::new(1, 500).with_memory_limits(None, Some(64 * 1024 * 1024)),
                sample_digest(0x88),
            )
            .expect("submit bg-closed-stdio");

        drain_until(&mut layer, Duration::from_secs(10), |l| {
            l.terminal(job).is_some()
        });
        assert_eq!(
            layer.terminal(job),
            Some(TerminalState::Completed(CompletedOutcome::Succeeded(
                CompletionKind::Standard
            )))
        );
        let rec = layer.backend().record(job).expect("bg record");
        assert!(
            rec.stop_timeline.last_worker_stopped_ns.is_some(),
            "expected confirmed last_worker_stopped_ns for {policy:?}"
        );
        assert!(!rec.stop_timeline.killed);
        if policy == CgroupPolicy::RequireSystemdUserScope {
            assert_eq!(rec.teardown_scope, TeardownScope::ProcessTreeConfirmed);
            assert_scope_empty_on_os(rec.scope_path.as_deref());
        } else {
            assert_eq!(rec.teardown_scope, TeardownScope::ProcessGroupOnly);
        }
        let bg_pid = read_pid_file(&pid_file);
        assert!(
            !is_pid_alive(bg_pid),
            "background child {bg_pid} must be terminated on normal exit under {policy:?}"
        );
        assert_no_zombie_for_pid(bg_pid);
        assert!(layer.shutdown().is_empty());
        let _ = fs::remove_file(&pid_file);
    }
}

#[test]
fn setsid_closed_stdio_killed_in_cgroup_and_documented_in_fallback() {
    let _guard = lock_subprocess_tests();
    // A. Cgroup v2 mode kills setsid + closed-stdio grandchild and leaves zero zombie.
    let cg_pid_file = unique_temp_path("setsid-closed-cg.pid");
    let cg_stop_file = unique_temp_path("setsid-closed-cg.stop");
    let _ = fs::remove_file(&cg_pid_file);
    let _ = fs::remove_file(&cg_stop_file);
    let cg_pid_str = cg_pid_file.to_string_lossy().into_owned();
    let cg_stop_str = cg_stop_file.to_string_lossy().into_owned();
    let cg_clock = ManualClock::new(10);
    let cg_backend = require_cgroup_backend(
        &cg_clock,
        HostBackendConfig::new(CgroupPolicy::RequireSystemdUserScope, default_limits()),
        move |_| {
            trap_term_cmd(&[
                "--mode",
                "setsid-closed-stdio",
                "--pid-file",
                &cg_pid_str,
                "--stop-file",
                &cg_stop_str,
            ])
        },
    );
    let mut cg_layer = JobLayer::new(cg_backend, cg_clock.clone());
    let cg_session = cg_layer.open_session().expect("session");
    let cg_job = cg_layer
        .submit_single(
            JobSpec::single(cg_session, Versions::new(1, 0, 0)),
            WorkerRoleConfig::Run(RunRoleConfig::new()),
            JobBudget::new(1, 200).with_memory_limits(None, Some(64 * 1024 * 1024)),
            sample_digest(0x89),
        )
        .expect("submit cg setsid-closed-stdio");

    let mut cg_ready = Vec::new();
    drain_until(&mut cg_layer, Duration::from_secs(10), |l| {
        collect_channel_text(l.backend_mut(), &mut cg_ready);
        l.machine().phase(cg_job) == Some(JobPhase::Running)
            && String::from_utf8_lossy(&cg_ready).contains("ready")
            && cg_pid_file.exists()
    });
    let cg_gc_pid = read_pid_file(&cg_pid_file);
    assert!(is_pid_alive(cg_gc_pid));

    assert_eq!(
        cg_layer.cancel(cg_job, CancelReason::UserStop),
        CancelAck::Requested
    );
    cg_clock.advance_ns(200);
    cg_layer.tick_clock();
    drain_until(&mut cg_layer, Duration::from_secs(10), |l| {
        l.terminal(cg_job).is_some()
    });
    let cg_rec = cg_layer.backend().record(cg_job).expect("cg record");
    assert!(cg_rec.stop_timeline.last_worker_stopped_ns.is_some());
    assert_eq!(cg_rec.teardown_scope, TeardownScope::ProcessTreeConfirmed);
    assert_scope_empty_on_os(cg_rec.scope_path.as_deref());
    assert!(!is_pid_alive(cg_gc_pid));
    assert_no_zombie_for_pid(cg_gc_pid);
    assert!(cg_layer.shutdown().is_empty());
    let _ = fs::remove_file(&cg_pid_file);
    let _ = fs::remove_file(&cg_stop_file);

    // B. Fallback mode terminates and explicitly documents the setsid + closed-stdio limit.
    let fb_pid_file = unique_temp_path("setsid-closed-fb.pid");
    let fb_stop_file = unique_temp_path("setsid-closed-fb.stop");
    let _ = fs::remove_file(&fb_pid_file);
    let _ = fs::remove_file(&fb_stop_file);
    let fb_pid_str = fb_pid_file.to_string_lossy().into_owned();
    let fb_stop_str = fb_stop_file.to_string_lossy().into_owned();
    let fb_clock = ManualClock::new(10);
    let fb_backend = HostBackend::new(
        fb_clock.fork(),
        HostBackendConfig::new(CgroupPolicy::ForceFallbackNoCgroup, default_limits()),
        move |_| {
            trap_term_cmd(&[
                "--mode",
                "setsid-closed-stdio",
                "--pid-file",
                &fb_pid_str,
                "--stop-file",
                &fb_stop_str,
            ])
        },
    )
    .expect("fallback backend");
    let mut fb_layer = JobLayer::new(fb_backend, fb_clock.clone());
    let fb_session = fb_layer.open_session().expect("session");
    let fb_job = fb_layer
        .submit_single(
            JobSpec::single(fb_session, Versions::new(1, 0, 0)),
            WorkerRoleConfig::Run(RunRoleConfig::new()),
            JobBudget::new(1, 200).with_memory_limits(None, Some(64 * 1024 * 1024)),
            sample_digest(0x8a),
        )
        .expect("submit fb setsid-closed-stdio");

    let mut fb_ready = Vec::new();
    drain_until(&mut fb_layer, Duration::from_secs(10), |l| {
        collect_channel_text(l.backend_mut(), &mut fb_ready);
        l.machine().phase(fb_job) == Some(JobPhase::Running)
            && String::from_utf8_lossy(&fb_ready).contains("ready")
            && fb_pid_file.exists()
    });
    let fb_gc_pid = read_pid_file(&fb_pid_file);

    assert_eq!(
        fb_layer.cancel(fb_job, CancelReason::UserStop),
        CancelAck::Requested
    );
    fb_clock.advance_ns(200);
    fb_layer.tick_clock();
    drain_until(&mut fb_layer, Duration::from_secs(10), |l| {
        l.terminal(fb_job).is_some()
    });
    let fb_rec = fb_layer.backend().record(fb_job).expect("fb record");
    assert_eq!(fb_rec.teardown_scope, TeardownScope::ProcessGroupOnly);
    let note = fb_rec
        .teardown_note
        .as_deref()
        .expect("fallback mode must document setsid closed-stdio limit");
    assert!(
        note.contains("setsid") && note.contains("closed stdio"),
        "unexpected fallback teardown_note: '{note}'"
    );
    assert!(fb_layer.shutdown().is_empty());

    // Stop grandchild cleanly via --stop-file and reap via owned-child helper.
    fs::write(&fb_stop_file, b"stop\n").expect("write stop file");
    let clean_dl = Instant::now() + Duration::from_secs(3);
    while is_pid_alive(fb_gc_pid) && Instant::now() < clean_dl {
        let _ = reap_adopted_child_if_owned(fb_gc_pid);
        std::thread::sleep(Duration::from_millis(10));
    }
    let _ = reap_adopted_child_if_owned(fb_gc_pid);
    assert!(!is_pid_alive(fb_gc_pid));
    assert_no_zombie_for_pid(fb_gc_pid);
    let _ = fs::remove_file(&fb_pid_file);
    let _ = fs::remove_file(&fb_stop_file);
}

#[test]
fn cgroup_wrapper_killed_without_done_file_yields_internal_error_and_sweeps_worker() {
    let _guard = lock_subprocess_tests();
    let pid_file = unique_temp_path("kill-parent.pid");
    let _ = fs::remove_file(&pid_file);
    let pid_str = pid_file.to_string_lossy().into_owned();
    let clock = ManualClock::new(10);
    let backend = require_cgroup_backend(
        &clock,
        HostBackendConfig::new(CgroupPolicy::RequireSystemdUserScope, default_limits()),
        move |_| fixture_cmd(&["--mode", "kill-parent-then-spin", "--pid-file", &pid_str]),
    );
    let mut layer = JobLayer::new(backend, clock);
    let session = layer.open_session().expect("session");
    let job = layer
        .submit_single(
            JobSpec::single(session, Versions::new(1, 0, 0)),
            WorkerRoleConfig::Run(RunRoleConfig::new()),
            JobBudget::new(1, 500).with_memory_limits(None, Some(64 * 1024 * 1024)),
            sample_digest(0x8b),
        )
        .expect("submit kill-parent-then-spin");

    drain_until(&mut layer, Duration::from_secs(10), |l| {
        l.terminal(job).is_some()
    });
    assert_eq!(
        layer.terminal(job),
        Some(TerminalState::Failed(FailureReason::InternalError))
    );
    let rec = layer.backend().record(job).expect("kill-parent record");
    assert_scope_empty_on_os(rec.scope_path.as_deref());
    let worker_pid = read_pid_file(&pid_file);
    assert!(
        !is_pid_alive(worker_pid),
        "lingering worker {worker_pid} must be swept after wrapper crash"
    );
    assert_no_zombie_for_pid(worker_pid);
    assert!(layer.shutdown().is_empty());
    let _ = fs::remove_file(&pid_file);
}

// ---------------------------------------------------------------------------
// 4. Exit-200 consistency, automatic budget forwarding, and scope safety
// ---------------------------------------------------------------------------

#[test]
fn exit_code_200_maps_to_non_zero_exit_in_both_cgroup_and_fallback_modes() {
    let _guard = lock_subprocess_tests();
    for policy in [
        CgroupPolicy::RequireSystemdUserScope,
        CgroupPolicy::ForceFallbackNoCgroup,
    ] {
        let clock = ManualClock::new(0);
        let backend = HostBackend::new(
            clock.fork(),
            HostBackendConfig::new(policy, default_limits()),
            |_| fixture_cmd(&["--mode", "ok", "--exit-code", "200"]),
        )
        .expect("backend init");
        let mut layer = JobLayer::new(backend, clock);
        let session = layer.open_session().expect("session");
        let job = layer
            .submit_single(
                JobSpec::single(session, Versions::new(1, 0, 0)),
                WorkerRoleConfig::Run(RunRoleConfig::new()),
                JobBudget::new(1, 500).with_memory_limits(None, Some(64 * 1024 * 1024)),
                sample_digest(0x8f),
            )
            .expect("submit exit 200");

        drain_until(&mut layer, Duration::from_secs(10), |l| {
            l.terminal(job).is_some()
        });
        assert_eq!(
            layer.terminal(job),
            Some(TerminalState::Completed(CompletedOutcome::SemanticError(
                SemanticError::NonZeroExit(200)
            )))
        );
        assert!(layer.shutdown().is_empty());
    }
}

#[test]
fn real_worker_observes_derived_threads_memory_and_heartbeats() {
    let _guard = lock_subprocess_tests();
    let out_file = unique_temp_path("worker-env.txt");
    let _ = fs::remove_file(&out_file);
    let out_str = out_file.to_string_lossy().into_owned();

    let clock = ManualClock::new(0);
    // Resolver omits budget CLI args on purpose: HostBackend itself must append them.
    let backend = require_cgroup_backend(
        &clock,
        HostBackendConfig::new(CgroupPolicy::RequireSystemdUserScope, default_limits()),
        move |_| fixture_cmd(&["--mode", "ok", "--out-file", &out_str]),
    );
    let mut layer = JobLayer::new(backend, clock);
    let session = layer.open_session().expect("session");
    let budget = JobBudget::new(3, 500)
        .with_memory_limits(Some(32 * 1024 * 1024), Some(64 * 1024 * 1024))
        .with_max_heartbeats(Some(123_456));
    let job = layer
        .submit_single(
            JobSpec::single(session, Versions::new(1, 0, 0)),
            WorkerRoleConfig::Compile(CompileRoleConfig::document_default()),
            budget,
            sample_digest(0x91),
        )
        .expect("submit worker env job");

    drain_until(&mut layer, Duration::from_secs(10), |l| {
        l.terminal(job).is_some()
    });
    assert_eq!(
        layer.terminal(job),
        Some(TerminalState::Completed(CompletedOutcome::Succeeded(
            CompletionKind::Standard
        )))
    );

    let observed = fs::read_to_string(&out_file).expect("read observed worker output");
    assert!(
        observed.contains("LEAN_NUM_THREADS=3"),
        "expected LEAN_NUM_THREADS=3 in '{observed}'"
    );
    assert!(observed.contains("-j 3"), "expected -j 3 in '{observed}'");
    assert!(
        observed.contains("--memory 64"),
        "expected --memory 64 in '{observed}'"
    );
    assert!(
        observed.contains("-DmaxHeartbeats=123456"),
        "expected -DmaxHeartbeats=123456 in '{observed}'"
    );
    let _ = fs::remove_file(&out_file);
    assert!(layer.shutdown().is_empty());
}

#[test]
fn cgroup_scope_path_verification_rejects_unverified_paths() {
    let _guard = lock_subprocess_tests();
    let unit = "krino-job-1234-1-1.scope";
    let self_cg = "/user.slice/user-1000.slice/session-1.scope";

    assert!(matches!(
        cgroup::verify_scope_path(
            unit,
            "relative/krino-job-1234-1-1.scope",
            self_cg,
            true,
            None
        ),
        Err(HostError::UnverifiedScopePath(_))
    ));
    assert!(matches!(
        cgroup::verify_scope_path(
            unit,
            "/user.slice/../krino-job-1234-1-1.scope",
            self_cg,
            true,
            None
        ),
        Err(HostError::UnverifiedScopePath(_))
    ));
    assert!(matches!(
        cgroup::verify_scope_path(unit, "/user.slice/other.scope", self_cg, true, None),
        Err(HostError::UnverifiedScopePath(_))
    ));
    assert!(matches!(
        cgroup::verify_scope_path("session-1.scope", self_cg, self_cg, true, None),
        Err(HostError::UnverifiedScopePath(_))
    ));
    assert!(matches!(
        cgroup::verify_scope_path(
            unit,
            "/user.slice/nonexistent-krino-dir/krino-job-1234-1-1.scope",
            self_cg,
            true,
            None
        ),
        Err(HostError::UnverifiedScopePath(_))
    ));
}

// ---------------------------------------------------------------------------
// 5. Post-finalization timeline immutability, StreamSnapshot retention,
//    stop_queued live-worker kill, deadline wakeup, child OOM, and signals
// ---------------------------------------------------------------------------

fn wait_until_pid_zombie_or_gone(pid_file: &Path, timeout: Duration) {
    let deadline = Instant::now() + timeout;
    let pid = loop {
        if let Ok(raw) = fs::read_to_string(pid_file)
            && let Ok(parsed) = raw.trim().parse::<u32>()
        {
            break parsed;
        }
        assert!(
            Instant::now() < deadline,
            "pid file '{}' not written within {} ms",
            pid_file.display(),
            timeout.as_millis()
        );
        std::thread::sleep(Duration::from_millis(5));
    };
    while is_pid_alive(pid) {
        assert!(
            Instant::now() < deadline,
            "pid {pid} still alive after {} ms",
            timeout.as_millis()
        );
        std::thread::sleep(Duration::from_millis(5));
    }
}

#[test]
fn post_finalization_cancel_and_output_budget_race_preserve_stop_timeline() {
    let _guard = lock_subprocess_tests();
    // (a) Short job finalizes while Finished is buffered behind Started; late
    // cancel + grace expiry after advancing clock must NOT mutate StopTimeline.
    let pid_a = unique_temp_path("post-fin-a.pid");
    let _ = fs::remove_file(&pid_a);
    let pid_a_str = pid_a.to_string_lossy().into_owned();
    let clock = ManualClock::new(10);
    let backend = HostBackend::new(
        clock.fork(),
        HostBackendConfig::new(CgroupPolicy::ForceFallbackNoCgroup, default_limits()),
        move |_| fixture_cmd(&["--mode", "ok", "--pid-file", &pid_a_str]),
    )
    .expect("fallback backend");
    let mut layer = JobLayer::new(backend, clock.clone());
    let session = layer.open_session().expect("session");
    let job = layer
        .submit_single(
            JobSpec::single(session, Versions::new(1, 0, 0)),
            WorkerRoleConfig::Run(RunRoleConfig::new()),
            JobBudget::new(1, 200),
            sample_digest(0xa1),
        )
        .expect("submit short ok");

    // Wait until worker reaches zombie/gone on OS, then consume only Started(job)
    // so step_jobs finalizes the job while Finished stays buffered in channel.
    wait_until_pid_zombie_or_gone(&pid_a, Duration::from_secs(5));
    assert!(layer.wait_one_event());
    assert_eq!(layer.machine().phase(job), Some(JobPhase::Running));
    assert!(
        layer
            .backend()
            .record(job)
            .expect("record")
            .stop_timeline
            .publishing_stopped_ns
            .is_some()
    );

    clock.advance_ns(500);
    assert_eq!(
        layer.cancel(job, CancelReason::UserStop),
        CancelAck::Requested
    );
    clock.advance_ns(200);
    layer.tick_clock();
    drain_until(&mut layer, Duration::from_secs(5), |l| {
        l.terminal(job).is_some()
    });
    let rec = layer.backend().record(job).expect("short ok record");
    assert!(rec.stop_timeline.is_monotonic());
    assert!(!rec.stop_timeline.killed);
    assert_eq!(rec.stop_timeline.acked_ns, None);
    assert!(layer.shutdown().is_empty());
    let _ = fs::remove_file(&pid_a);

    // (b) Short job exceeds output budget right before exiting (BudgetExceeded
    // + Finished queued in same tick) with advancing clock.
    let pid_b = unique_temp_path("post-fin-b.pid");
    let _ = fs::remove_file(&pid_b);
    let pid_b_str = pid_b.to_string_lossy().into_owned();
    let clock2 = ManualClock::new(10);
    let backend2 = HostBackend::new(
        clock2.fork(),
        HostBackendConfig::new(CgroupPolicy::ForceFallbackNoCgroup, default_limits()),
        move |_| {
            fixture_cmd(&[
                "--mode",
                "emit-bytes",
                "--bytes",
                "8192",
                "--pid-file",
                &pid_b_str,
            ])
        },
    )
    .expect("fallback backend");
    let mut layer2 = JobLayer::new(backend2, clock2.clone());
    let session2 = layer2.open_session().expect("session");
    let job2 = layer2
        .submit_single(
            JobSpec::single(session2, Versions::new(1, 0, 0)),
            WorkerRoleConfig::Run(RunRoleConfig::new()),
            JobBudget::new(1, 200).with_max_output_bytes(Some(1024)),
            sample_digest(0xa2),
        )
        .expect("submit short budget race");

    wait_until_pid_zombie_or_gone(&pid_b, Duration::from_secs(5));
    assert!(layer2.wait_one_event()); // consumes Started(job2); step_jobs finalized job2
    assert!(
        layer2
            .backend()
            .record(job2)
            .expect("record2")
            .stop_timeline
            .publishing_stopped_ns
            .is_some()
    );
    clock2.advance_ns(500);
    assert!(layer2.wait_one_event()); // consumes BudgetExceeded(Output) -> request_cooperative_stop
    clock2.advance_ns(200);
    layer2.tick_clock(); // grace expiry -> force_kill on already-finalized job
    drain_until(&mut layer2, Duration::from_secs(5), |l| {
        l.terminal(job2).is_some()
    });
    assert_eq!(
        layer2.terminal(job2),
        Some(TerminalState::ResourceExhausted(ExhaustionDetail {
            kind: BudgetKind::Output,
            forced: false,
        }))
    );
    let rec2 = layer2.backend().record(job2).expect("short race record");
    assert!(rec2.stop_timeline.is_monotonic());
    assert!(!rec2.stop_timeline.killed);
    assert_eq!(rec2.stop_timeline.acked_ns, None);
    assert!(layer2.shutdown().is_empty());
    let _ = fs::remove_file(&pid_b);
}

#[test]
fn host_job_record_preserves_verbatim_and_truncated_stream_snapshots() {
    let _guard = lock_subprocess_tests();
    // (a) Verbatim stdout/stderr preserved on HostJobRecord without --out-file.
    let clock = ManualClock::new(0);
    let backend = require_cgroup_backend(
        &clock,
        HostBackendConfig::new(CgroupPolicy::RequireSystemdUserScope, default_limits()),
        |_| fixture_cmd(&["--mode", "ok"]),
    );
    let mut layer = JobLayer::new(backend, clock);
    let session = layer.open_session().expect("session");
    let job = layer
        .submit_single(
            JobSpec::single(session, Versions::new(1, 0, 0)),
            WorkerRoleConfig::Compile(CompileRoleConfig::document_default()),
            JobBudget::new(2, 500)
                .with_memory_limits(None, Some(64 * 1024 * 1024))
                .with_max_heartbeats(Some(42_000)),
            sample_digest(0xa3),
        )
        .expect("submit verbatim");
    drain_until(&mut layer, Duration::from_secs(10), |l| {
        l.terminal(job).is_some()
    });
    let rec = layer.backend().record(job).expect("verbatim record");
    let out_snap = rec
        .stdout_snapshot
        .as_ref()
        .expect("stdout_snapshot must be populated");
    assert!(!out_snap.truncated);
    assert_eq!(out_snap.dropped_bytes, 0);
    assert_eq!(
        out_snap.render_with_marker(),
        "LEAN_NUM_THREADS=2\nARGS=-j 2 --memory 64 -DmaxHeartbeats=42000\n"
    );
    let err_snap = rec
        .stderr_snapshot
        .as_ref()
        .expect("stderr_snapshot must be populated");
    assert!(!err_snap.truncated);
    assert_eq!(err_snap.dropped_bytes, 0);
    assert_eq!(err_snap.render_with_marker(), "");
    assert!(layer.shutdown().is_empty());

    // (b) Output exceeding StreamLimit::max_bytes within job output budget
    // preserves exact head prefix and tail suffix with truncated == true.
    let mut expected_full = String::new();
    let mut idx = 0usize;
    while expected_full.len() < 4096 {
        let line = format!("line-{idx:05}-abcdefghijklmnopqrstuvwxyz\n");
        let take = (4096 - expected_full.len()).min(line.len());
        expected_full.push_str(&line[..take]);
        idx += 1;
    }
    let expected_last_line = expected_full.lines().last().expect("last line");

    let clock2 = ManualClock::new(0);
    let tight_limits = OutputLimits::new(StreamLimit::new(512), 64, 512, 32, 512, 100);
    let backend2 = require_cgroup_backend(
        &clock2,
        HostBackendConfig::new(CgroupPolicy::RequireSystemdUserScope, tight_limits),
        |_| fixture_cmd(&["--mode", "emit-bytes", "--bytes", "4096"]),
    );
    let mut layer2 = JobLayer::new(backend2, clock2);
    let session2 = layer2.open_session().expect("session");
    let job2 = layer2
        .submit_single(
            JobSpec::single(session2, Versions::new(1, 0, 0)),
            WorkerRoleConfig::Run(RunRoleConfig::new()),
            JobBudget::new(1, 500)
                .with_max_output_bytes(Some(64 * 1024))
                .with_memory_limits(None, Some(64 * 1024 * 1024)),
            sample_digest(0xa4),
        )
        .expect("submit truncated");
    drain_until(&mut layer2, Duration::from_secs(10), |l| {
        l.terminal(job2).is_some()
    });
    let rec2 = layer2.backend().record(job2).expect("truncated record");
    let snap = rec2
        .stdout_snapshot
        .as_ref()
        .expect("stdout_snapshot must be populated");
    assert!(snap.truncated);
    assert!(snap.stream_clipped);
    assert!(
        snap.head.starts_with("line-00000"),
        "expected head to start with line-00000, got {:?}",
        snap.head
    );
    assert!(
        snap.tail.ends_with(expected_last_line),
        "expected tail to end with {expected_last_line:?}, got {:?}",
        snap.tail
    );
    assert!(snap.render_with_marker().contains("[dropped "));
    assert!(layer2.shutdown().is_empty());
}

#[test]
fn stop_queued_terminates_live_worker_in_both_cgroup_and_fallback_modes() {
    let _guard = lock_subprocess_tests();
    for policy in [
        CgroupPolicy::RequireSystemdUserScope,
        CgroupPolicy::ForceFallbackNoCgroup,
    ] {
        let pid_file = unique_temp_path("stop-queued.pid");
        let _ = fs::remove_file(&pid_file);
        let pid_str = pid_file.to_string_lossy().into_owned();
        let clock = ManualClock::new(10);
        let backend = HostBackend::new(
            clock.fork(),
            HostBackendConfig::new(policy, default_limits()),
            move |_| fixture_cmd(&["--mode", "hold-pipe", "--pid-file", &pid_str]),
        )
        .expect("backend");
        let mut layer = JobLayer::new(backend, clock);
        let session = layer.open_session().expect("session");
        let queued = layer
            .submit_single(
                JobSpec::single(session, Versions::new(1, 0, 0)),
                WorkerRoleConfig::Run(RunRoleConfig::new()),
                JobBudget::new(1, 500).with_memory_limits(None, Some(64 * 1024 * 1024)),
                sample_digest(0xa5),
            )
            .expect("submit queued live");

        // Wait for the spawned worker to write its PID file WITHOUT polling
        // JobLayer so the job remains in JobPhase::Queued while the worker runs.
        let wait_dl = Instant::now() + Duration::from_secs(5);
        while !pid_file.exists() && Instant::now() < wait_dl {
            std::thread::sleep(Duration::from_millis(10));
        }
        let worker_pid = read_pid_file(&pid_file);
        assert!(
            is_pid_alive(worker_pid),
            "worker must be alive before cancel"
        );
        assert_eq!(layer.machine().phase(queued), Some(JobPhase::Queued));

        assert_eq!(
            layer.cancel(queued, CancelReason::UserStop),
            CancelAck::Cancelled
        );
        // Assert BEFORE shutdown() so a no-op stop_queued fails immediately.
        let rec = layer.backend().record(queued).expect("queued record");
        assert!(rec.stop_timeline.last_worker_stopped_ns.is_some());
        assert!(rec.stop_timeline.killed);
        assert!(!is_pid_alive(worker_pid), "stop_queued must kill worker");
        assert_no_zombie_for_pid(worker_pid);
        if policy == CgroupPolicy::RequireSystemdUserScope {
            assert_eq!(rec.teardown_scope, TeardownScope::ProcessTreeConfirmed);
            assert_scope_empty_on_os(rec.scope_path.as_deref());
        } else {
            assert_eq!(rec.teardown_scope, TeardownScope::ProcessGroupOnly);
        }
        assert!(layer.shutdown().is_empty());
        let _ = fs::remove_file(&pid_file);
    }
}

#[test]
fn wait_next_event_deadline_wakes_before_long_poll_slice() {
    let _guard = lock_subprocess_tests();
    let clock = ManualClock::new(100);
    let mut cfg = HostBackendConfig::new(CgroupPolicy::RequireSystemdUserScope, default_limits());
    cfg.poll_slice_ms = 30_000;
    let backend = require_cgroup_backend(&clock, cfg, |_| trap_term_cmd(&["--mode", "spin"]));
    let mut layer = JobLayer::new(backend, clock.clone());
    let session = layer.open_session().expect("session");
    let job = layer
        .submit_single(
            JobSpec::single(session, Versions::new(1, 0, 0)),
            WorkerRoleConfig::Compile(CompileRoleConfig::document_default()),
            JobBudget::new(1, 500)
                .with_time_limit_ns(Some(1_000))
                .with_memory_limits(None, Some(64 * 1024 * 1024)),
            sample_digest(0xa6),
        )
        .expect("submit deadline wakeup");

    // Use non-blocking poll_backend() + short sleep during setup so the 30 s
    // poll_slice_ms is exercised strictly by the single deadline wait below.
    let mut ready_buf = Vec::new();
    let prep_dl = Instant::now() + Duration::from_secs(10);
    loop {
        let _ = layer.poll_backend();
        collect_channel_text(layer.backend_mut(), &mut ready_buf);
        if layer.machine().phase(job) == Some(JobPhase::Running)
            && String::from_utf8_lossy(&ready_buf).contains("ready")
        {
            break;
        }
        assert!(
            Instant::now() < prep_dl,
            "deadline wakeup fixture did not become ready within 10 s"
        );
        std::thread::sleep(Duration::from_millis(5));
    }

    let adv_clock = clock.clone();
    let advancer = std::thread::spawn(move || {
        std::thread::sleep(Duration::from_millis(40));
        adv_clock.advance_ns(1_000);
    });
    let t0 = Instant::now();
    let got_event = layer.wait_one_event();
    let elapsed = t0.elapsed();
    advancer.join().expect("advancer thread");
    assert!(
        !got_event,
        "wait_one_event should return false when deadline fires"
    );
    assert!(
        elapsed < Duration::from_millis(2_000),
        "deadline wakeup took {} ms (must wake well before 30_000 ms poll_slice_ms)",
        elapsed.as_millis()
    );
    assert!(layer.shutdown().is_empty());
}

#[test]
fn cgroup_child_oom_while_parent_lives_triggers_immediate_kill() {
    let _guard = lock_subprocess_tests();
    let clock = ManualClock::new(10);
    let backend = require_cgroup_backend(
        &clock,
        HostBackendConfig::new(CgroupPolicy::RequireSystemdUserScope, default_limits()),
        |_| fixture_cmd(&["--mode", "child-oom-parent-lives"]),
    );
    let mut layer = JobLayer::new(backend, clock);
    let session = layer.open_session().expect("session");
    let job = layer
        .submit_single(
            JobSpec::single(session, Versions::new(1, 0, 0)),
            WorkerRoleConfig::Run(RunRoleConfig::new()),
            JobBudget::new(1, 500).with_memory_limits(None, Some(48 * 1024 * 1024)),
            sample_digest(0xa7),
        )
        .expect("submit child-oom-parent-lives");

    drain_until(&mut layer, Duration::from_secs(10), |l| {
        l.terminal(job).is_some()
    });
    assert_eq!(
        layer.terminal(job),
        Some(TerminalState::ResourceExhausted(ExhaustionDetail {
            kind: BudgetKind::Memory,
            forced: true,
        }))
    );
    let rec = layer.backend().record(job).expect("child oom record");
    assert_eq!(rec.teardown_scope, TeardownScope::ProcessTreeConfirmed);
    assert_scope_empty_on_os(rec.scope_path.as_deref());
    assert!(layer.shutdown().is_empty());
}

#[test]
fn self_sigkill_maps_to_worker_crash_and_exit_137_cross_mode_pinned() {
    let _guard = lock_subprocess_tests();
    for policy in [
        CgroupPolicy::RequireSystemdUserScope,
        CgroupPolicy::ForceFallbackNoCgroup,
    ] {
        let clock = ManualClock::new(0);
        let backend = HostBackend::new(
            clock.fork(),
            HostBackendConfig::new(policy, default_limits()),
            |req| {
                if req.versions.source == 1 {
                    fixture_cmd(&["--mode", "self-sigkill"])
                } else {
                    fixture_cmd(&["--mode", "ok", "--exit-code", "137"])
                }
            },
        )
        .expect("backend");
        let mut layer = JobLayer::new(backend, clock);
        let session = layer.open_session().expect("session");

        let sig_job = layer
            .submit_single(
                JobSpec::single(session, Versions::new(1, 0, 0)),
                WorkerRoleConfig::Run(RunRoleConfig::new()),
                JobBudget::new(1, 500).with_memory_limits(None, Some(64 * 1024 * 1024)),
                sample_digest(0xa8),
            )
            .expect("submit self-sigkill");
        drain_until(&mut layer, Duration::from_secs(10), |l| {
            l.terminal(sig_job).is_some()
        });
        assert_eq!(
            layer.terminal(sig_job),
            Some(TerminalState::Failed(FailureReason::WorkerCrash)),
            "SIGKILL must classify as WorkerCrash under {policy:?}"
        );

        let exit137_job = layer
            .submit_single(
                JobSpec::single(session, Versions::new(2, 0, 0)),
                WorkerRoleConfig::Run(RunRoleConfig::new()),
                JobBudget::new(1, 500).with_memory_limits(None, Some(64 * 1024 * 1024)),
                sample_digest(0xa9),
            )
            .expect("submit exit 137");
        drain_until(&mut layer, Duration::from_secs(10), |l| {
            l.terminal(exit137_job).is_some()
        });
        // Pin documented cross-mode 129..=192 behavior: shell wrapper maps 137
        // (128+SIGKILL) to WorkerCrash; direct fallback waitpid sees Exited(137).
        let expected_137 = if policy == CgroupPolicy::RequireSystemdUserScope {
            TerminalState::Failed(FailureReason::WorkerCrash)
        } else {
            TerminalState::Completed(CompletedOutcome::SemanticError(SemanticError::NonZeroExit(
                137,
            )))
        };
        assert_eq!(layer.terminal(exit137_job), Some(expected_137));
        assert!(layer.shutdown().is_empty());
    }
}

#[test]
fn cgroup_verified_scope_records_cgroup_v2_while_worker_waits() {
    let _guard = lock_subprocess_tests();
    let stop_file = unique_temp_path("verified-scope.stop");
    let _ = fs::remove_file(&stop_file);
    let stop_str = stop_file.to_string_lossy().into_owned();
    let clock = ManualClock::new(10);
    let backend = require_cgroup_backend(
        &clock,
        HostBackendConfig::new(CgroupPolicy::RequireSystemdUserScope, default_limits()),
        move |_| fixture_cmd(&["--mode", "spin", "--stop-file", &stop_str]),
    );
    let mut layer = JobLayer::new(backend, clock);
    let session = layer.open_session().expect("session");
    let soft_bytes = Some(16 * 1024 * 1024);
    let hard_bytes = 64 * 1024 * 1024;
    let job = layer
        .submit_single(
            JobSpec::single(session, Versions::new(1, 0, 0)),
            WorkerRoleConfig::Compile(CompileRoleConfig::document_default()),
            JobBudget::new(1, 500).with_memory_limits(soft_bytes, Some(hard_bytes)),
            sample_digest(0xaa),
        )
        .expect("submit spin");

    let mut ready_buf = Vec::new();
    drain_until(&mut layer, Duration::from_secs(10), |l| {
        collect_channel_text(l.backend_mut(), &mut ready_buf);
        l.machine().phase(job) == Some(JobPhase::Running)
            && String::from_utf8_lossy(&ready_buf).contains("ready")
    });
    let live_rec = layer.backend().record(job).expect("live record");
    assert_eq!(
        live_rec.memory_enforcement,
        MemoryEnforcement::CgroupV2 {
            soft_bytes,
            hard_bytes,
        }
    );

    fs::write(&stop_file, b"go\n").expect("write stop file");
    drain_until(&mut layer, Duration::from_secs(10), |l| {
        l.terminal(job).is_some()
    });
    assert_eq!(
        layer.terminal(job),
        Some(TerminalState::Completed(CompletedOutcome::Succeeded(
            CompletionKind::Standard
        )))
    );
    let final_rec = layer.backend().record(job).expect("final record");
    assert_eq!(
        final_rec.memory_enforcement,
        MemoryEnforcement::CgroupV2 {
            soft_bytes,
            hard_bytes,
        }
    );
    assert!(layer.shutdown().is_empty());
    let _ = fs::remove_file(&stop_file);
}

#[test]
fn take_record_releases_only_finalized_jobs() {
    let _guard = lock_subprocess_tests();
    let stop_file = unique_temp_path("take-record.stop");
    let _ = fs::remove_file(&stop_file);
    let stop_str = stop_file.to_string_lossy().into_owned();
    let clock = ManualClock::new(10);
    let backend = require_cgroup_backend(
        &clock,
        HostBackendConfig::new(CgroupPolicy::RequireSystemdUserScope, default_limits()),
        move |_| fixture_cmd(&["--mode", "spin", "--stop-file", &stop_str]),
    );
    let mut layer = JobLayer::new(backend, clock);
    let session = layer.open_session().expect("session");
    let unknown = JobId::new(99_999).expect("unknown id");
    assert_eq!(layer.backend_mut().take_record(unknown), None);

    let job = layer
        .submit_single(
            JobSpec::single(session, Versions::new(1, 0, 0)),
            WorkerRoleConfig::Run(RunRoleConfig::new()),
            JobBudget::new(1, 500).with_memory_limits(None, Some(64 * 1024 * 1024)),
            sample_digest(0xab),
        )
        .expect("submit spin");
    let mut ready_buf = Vec::new();
    drain_until(&mut layer, Duration::from_secs(10), |l| {
        collect_channel_text(l.backend_mut(), &mut ready_buf);
        l.machine().phase(job) == Some(JobPhase::Running)
            && String::from_utf8_lossy(&ready_buf).contains("ready")
    });
    assert_eq!(layer.backend_mut().take_record(job), None);
    assert!(layer.backend().record(job).is_some());

    fs::write(&stop_file, b"go\n").expect("write stop file");
    drain_until(&mut layer, Duration::from_secs(10), |l| {
        l.terminal(job).is_some()
    });
    let taken = layer
        .backend_mut()
        .take_record(job)
        .expect("finalized job record should be released");
    assert_eq!(taken.job_id, job);
    assert!(taken.output_summary.is_some());
    assert_eq!(layer.backend().record(job), None);
    assert_eq!(layer.backend_mut().take_record(job), None);
    assert!(layer.shutdown().is_empty());
    let _ = fs::remove_file(&stop_file);
}

#[test]
fn clean_host_env_stripped_for_all_roles_in_cgroup_and_fallback() {
    let _guard = lock_subprocess_tests();
    const CHILD_GUARD: &str = "KRINO_CLEAN_ENV_ALL_ROLES_CHILD";
    if std::env::var_os(CHILD_GUARD).is_none() {
        let exe = std::env::current_exe().expect("current test exe");
        let output = Command::new(exe)
            .args([
                "--exact",
                "clean_host_env_stripped_for_all_roles_in_cgroup_and_fallback",
                "--nocapture",
            ])
            .env(CHILD_GUARD, "1")
            .env("KRINO_HOST_SENTINEL_VAR", "leaked")
            .env("LEAN_PATH", "/leaked/lean/path")
            .env("LD_PRELOAD", "/leaked/preload.so")
            .output()
            .expect("re-exec clean-env child");
        let stdout_str = String::from_utf8_lossy(&output.stdout);
        assert!(
            output.status.success(),
            "clean-env child failed (status={}):\nstdout:\n{stdout_str}\nstderr:\n{}",
            output.status,
            String::from_utf8_lossy(&output.stderr)
        );
        assert!(
            stdout_str.contains("1 passed"),
            "re-exec child must run the target test, got:\n{stdout_str}"
        );
        return;
    }

    assert_eq!(
        std::env::var("KRINO_HOST_SENTINEL_VAR").as_deref(),
        Ok("leaked")
    );

    let mut handoff = HandoffDir::new("clean-env-all-roles").expect("handoff");
    let digest = sample_digest(0xac);
    let digest_hex = format_digest_hex(digest);
    let export_file = handoff.path().join("sealed.export");
    fs::write(&export_file, format!("test-digest={digest_hex}\npayload\n")).expect("write export");
    let check_bin = PathBuf::from(env!("CARGO_BIN_EXE_krino-worker-check"));

    for policy in [
        CgroupPolicy::RequireSystemdUserScope,
        CgroupPolicy::ForceFallbackNoCgroup,
    ] {
        let clock = ManualClock::new(10);
        let export_clone = export_file.clone();
        let check_clone = check_bin.clone();
        let backend = HostBackend::new(
            clock.fork(),
            HostBackendConfig::new(policy, default_limits()),
            move |req| match req.role.role() {
                WorkerRole::Compile | WorkerRole::Run => HostCommandSpec::new("/usr/bin/env")
                    .with_forward_budget_args(false)
                    .with_extra_env([
                        ("KRINO_CUSTOM_OPT", "allowed"),
                        ("PATH", "/evil/override"),
                        ("TMPDIR", "/evil/tmp"),
                        ("KRINO_REPORT_FILE", "/nonexistent/evil.report"),
                        ("LEAN_NUM_THREADS", "99"),
                    ]),
                WorkerRole::Check => HostCommandSpec::new(&check_clone)
                    .with_args([
                        "--export-in",
                        &export_clone.to_string_lossy(),
                        "--script",
                        "accept",
                        "--assert-no-systemd-env",
                        "--dump-env",
                    ])
                    .with_require_structured_report(true),
            },
        )
        .expect("host backend");

        let mut layer = JobLayer::new(backend, clock);
        let session = layer.open_session().expect("session");
        let budget = JobBudget::new(2, 500).with_memory_limits(None, Some(64 * 1024 * 1024));

        let roles = [
            (
                "compile",
                WorkerRoleConfig::Compile(CompileRoleConfig::document_default()),
                1u64,
            ),
            ("run", WorkerRoleConfig::Run(RunRoleConfig::new()), 2u64),
            (
                "check",
                WorkerRoleConfig::Check(CheckRoleConfig::new()),
                3u64,
            ),
        ];

        for (label, role_cfg, src_ver) in roles {
            let job = layer
                .submit_single(
                    JobSpec::single(session, Versions::new(src_ver, 0, 0)),
                    role_cfg,
                    budget,
                    digest,
                )
                .expect("submit role job");
            drain_until(&mut layer, Duration::from_secs(10), |l| {
                l.terminal(job).is_some()
            });
            assert_eq!(
                layer.terminal(job),
                Some(TerminalState::Completed(CompletedOutcome::Succeeded(
                    CompletionKind::Standard
                ))),
                "role '{label}' failed under {policy:?}; stderr={:?}",
                layer
                    .backend()
                    .record(job)
                    .and_then(|r| r.stderr_snapshot.as_ref())
                    .map(krino_job::StreamSnapshot::render_with_marker)
            );
            let rec = layer.backend().record(job).expect("role record");
            let stdout = rec
                .stdout_snapshot
                .as_ref()
                .expect("stdout")
                .render_with_marker();
            let prefix = if role_cfg.role() == WorkerRole::Check {
                "ENV:"
            } else {
                ""
            };
            for forbidden in [
                "KRINO_HOST_SENTINEL_VAR=",
                "KRINO_CLEAN_ENV_ALL_ROLES_CHILD=",
                "LEAN_PATH=",
                "LD_PRELOAD=",
                "XDG_RUNTIME_DIR=",
                "DBUS_SESSION_BUS_ADDRESS=",
                "HOME=",
            ] {
                let needle = format!("{prefix}{forbidden}");
                assert!(
                    !stdout.contains(&needle),
                    "role '{label}' under {policy:?} leaked '{needle}':\n{stdout}"
                );
            }
            let expected_path = format!("{prefix}PATH=/usr/bin:/bin");
            let expected_threads = format!("{prefix}LEAN_NUM_THREADS=2");
            let expected_tmp = format!("{prefix}TMPDIR={}", rec.scratch_path.as_deref().unwrap());
            let expected_report = format!("{prefix}KRINO_REPORT_FILE=");
            assert!(
                stdout.contains(&expected_path),
                "role '{label}' under {policy:?} missing '{expected_path}':\n{stdout}"
            );
            assert!(
                stdout.contains(&expected_threads),
                "role '{label}' under {policy:?} missing '{expected_threads}':\n{stdout}"
            );
            assert!(
                stdout.contains(&expected_tmp),
                "role '{label}' under {policy:?} missing '{expected_tmp}':\n{stdout}"
            );
            assert!(
                stdout.contains(&expected_report),
                "role '{label}' under {policy:?} missing '{expected_report}':\n{stdout}"
            );
            assert!(
                !stdout.contains("KRINO_REPORT_FILE=/nonexistent/evil.report"),
                "role '{label}' under {policy:?} allowed KRINO_REPORT_FILE override:\n{stdout}"
            );
            if role_cfg.role() != WorkerRole::Check {
                assert!(
                    stdout.contains("KRINO_CUSTOM_OPT=allowed"),
                    "role '{label}' under {policy:?} missing explicit extra_env:\n{stdout}"
                );
            }
        }
        assert!(layer.shutdown().is_empty());
    }
    handoff.cleanup().expect("cleanup");
}

#[test]
fn invalid_host_command_spec_rejected_with_zero_launch() {
    let _guard = lock_subprocess_tests();
    let cases: [(&str, HostCommandSpec); 8] = [
        (
            "empty_program",
            HostCommandSpec::new("").with_forward_budget_args(false),
        ),
        (
            "program_with_equals",
            HostCommandSpec::new("/nonexistent/foo=bar").with_forward_budget_args(false),
        ),
        (
            "program_with_nul",
            HostCommandSpec::new("/bin/tr\0ue").with_forward_budget_args(false),
        ),
        (
            "empty_env_key",
            HostCommandSpec::new("/bin/true")
                .with_forward_budget_args(false)
                .with_extra_env([("", "val")]),
        ),
        (
            "dash_env_key",
            HostCommandSpec::new("/bin/true")
                .with_forward_budget_args(false)
                .with_extra_env([("-BAD", "val")]),
        ),
        (
            "equals_in_env_key",
            HostCommandSpec::new("/bin/true")
                .with_forward_budget_args(false)
                .with_extra_env([("A=B", "val")]),
        ),
        (
            "nul_in_env_key",
            HostCommandSpec::new("/bin/true")
                .with_forward_budget_args(false)
                .with_extra_env([("A\0B", "val")]),
        ),
        (
            "nul_in_env_val",
            HostCommandSpec::new("/bin/true")
                .with_forward_budget_args(false)
                .with_extra_env([("GOOD", "bad\0val")]),
        ),
    ];

    for policy in [
        CgroupPolicy::RequireSystemdUserScope,
        CgroupPolicy::ForceFallbackNoCgroup,
    ] {
        for (label, bad_spec) in &cases {
            for role in [
                WorkerRoleConfig::Compile(CompileRoleConfig::document_default()),
                WorkerRoleConfig::Run(RunRoleConfig::new()),
            ] {
                let clock = ManualClock::new(10);
                let spec_clone = bad_spec.clone();
                let backend = HostBackend::new(
                    clock.fork(),
                    HostBackendConfig::new(policy, default_limits()),
                    move |_| spec_clone.clone(),
                )
                .expect("host backend");
                let mut layer = JobLayer::new(backend, clock);
                let session = layer.open_session().expect("session");
                let job = layer
                    .submit_single(
                        JobSpec::single(session, Versions::new(1, 0, 0)),
                        role,
                        JobBudget::new(1, 500),
                        sample_digest(0x42),
                    )
                    .expect("submit");
                drain_until(&mut layer, Duration::from_secs(5), |l| {
                    l.terminal(job).is_some()
                });
                assert_eq!(
                    layer.terminal(job),
                    Some(TerminalState::Failed(FailureReason::InternalError)),
                    "case '{label}' ({role:?}) under {policy:?} must fail with InternalError"
                );
                let rec = layer.backend().record(job).expect("record");
                assert!(
                    rec.scratch_path.is_none(),
                    "case '{label}' ({role:?}) under {policy:?} must not create scratch or spawn a process"
                );
                let note = rec
                    .teardown_note
                    .as_deref()
                    .expect("rejection note must be recorded");
                assert!(
                    note.contains("host command spec rejected"),
                    "case '{label}' ({role:?}) under {policy:?} missing rejection note: {note}"
                );
                assert!(layer.shutdown().is_empty());
            }
        }
    }
}

#[test]
fn initial_stdin_none_gives_eof_and_some_delivers_exact_bytes_in_both_modes() {
    let _guard = lock_subprocess_tests();
    assert_eq!(MAX_INITIAL_STDIN_BYTES, 1_048_576);
    let payload = b"line one\nline two\n".to_vec();

    for policy in [
        CgroupPolicy::RequireSystemdUserScope,
        CgroupPolicy::ForceFallbackNoCgroup,
    ] {
        // 1. Default initial_stdin: None must yield immediate EOF.
        let clock = ManualClock::new(10);
        let backend = HostBackend::new(
            clock.fork(),
            HostBackendConfig::new(policy, default_limits()),
            |_| {
                HostCommandSpec::new("/bin/sh")
                    .with_args(["-c", r#"data=$(cat); printf "len=%d" "${#data}""#])
                    .with_forward_budget_args(false)
            },
        )
        .expect("backend");
        let mut layer = JobLayer::new(backend, clock);
        let session = layer.open_session().expect("session");
        let job = layer
            .submit_single(
                JobSpec::single(session, Versions::new(1, 0, 0)),
                WorkerRoleConfig::Run(RunRoleConfig::new()),
                JobBudget::new(1, 500),
                sample_digest(0x51),
            )
            .expect("submit");
        drain_until(&mut layer, Duration::from_secs(10), |l| {
            l.terminal(job).is_some()
        });
        assert_eq!(
            layer.terminal(job),
            Some(TerminalState::Completed(CompletedOutcome::Succeeded(
                CompletionKind::Standard
            )))
        );
        let rec = layer.backend().record(job).expect("record");
        assert_eq!(
            rec.stdout_snapshot.as_ref().map(|s| s.head.as_str()),
            Some("len=0"),
            "default None stdin must read immediate EOF under {policy:?}"
        );
        assert!(layer.shutdown().is_empty());

        // 2. Bounded initial_stdin: Some(...) delivers exact bytes and cleans up .stdin file.
        let clock = ManualClock::new(10);
        let p = payload.clone();
        let backend = HostBackend::new(
            clock.fork(),
            HostBackendConfig::new(policy, default_limits()),
            move |_| {
                HostCommandSpec::new("/bin/cat")
                    .with_forward_budget_args(false)
                    .with_initial_stdin(p.clone())
            },
        )
        .expect("backend");
        let mut layer = JobLayer::new(backend, clock);
        let session = layer.open_session().expect("session");
        let job = layer
            .submit_single(
                JobSpec::single(session, Versions::new(1, 0, 0)),
                WorkerRoleConfig::Run(RunRoleConfig::new()),
                JobBudget::new(1, 500),
                sample_digest(0x52),
            )
            .expect("submit");
        drain_until(&mut layer, Duration::from_secs(10), |l| {
            l.terminal(job).is_some()
        });
        assert_eq!(
            layer.terminal(job),
            Some(TerminalState::Completed(CompletedOutcome::Succeeded(
                CompletionKind::Standard
            )))
        );
        let rec = layer.backend().record(job).expect("record");
        let snap = rec.stdout_snapshot.as_ref().expect("stdout");
        assert_eq!(snap.head.as_bytes(), payload.as_slice());
        assert!(snap.eof_reached);
        let runtime_dir = Path::new(rec.scratch_path.as_deref().expect("scratch"))
            .parent()
            .expect("runtime dir");
        let remaining_stdin: Vec<_> = fs::read_dir(runtime_dir)
            .expect("read runtime dir")
            .filter_map(Result::ok)
            .filter(|e| e.file_name().to_string_lossy().ends_with(".stdin"))
            .collect();
        assert!(
            remaining_stdin.is_empty(),
            "stale .stdin files left behind under {policy:?}: {remaining_stdin:?}"
        );
        assert!(layer.shutdown().is_empty());

        // 3. Oversized initial_stdin (> MAX_INITIAL_STDIN_BYTES) rejected before spawn.
        let clock = ManualClock::new(10);
        let backend = HostBackend::new(
            clock.fork(),
            HostBackendConfig::new(policy, default_limits()),
            |_| {
                HostCommandSpec::new("/bin/cat")
                    .with_forward_budget_args(false)
                    .with_initial_stdin(vec![b'a'; MAX_INITIAL_STDIN_BYTES + 1])
            },
        )
        .expect("backend");
        let mut layer = JobLayer::new(backend, clock);
        let session = layer.open_session().expect("session");
        let job = layer
            .submit_single(
                JobSpec::single(session, Versions::new(1, 0, 0)),
                WorkerRoleConfig::Run(RunRoleConfig::new()),
                JobBudget::new(1, 500),
                sample_digest(0x53),
            )
            .expect("submit");
        drain_until(&mut layer, Duration::from_secs(5), |l| {
            l.terminal(job).is_some()
        });
        assert_eq!(
            layer.terminal(job),
            Some(TerminalState::Failed(FailureReason::InternalError))
        );
        let rec = layer.backend().record(job).expect("record");
        assert!(rec.scratch_path.is_none());
        assert!(
            rec.teardown_note
                .as_deref()
                .is_some_and(|n| n.contains("MAX_INITIAL_STDIN_BYTES"))
        );
        assert!(layer.shutdown().is_empty());
    }
}

#[test]
fn termination_signal_locks_cgroup_shell_folding_vs_fallback_waitpid() {
    let _guard = lock_subprocess_tests();
    for (policy, expected_term, expected_sig) in [
        (
            CgroupPolicy::RequireSystemdUserScope,
            TerminalState::Failed(FailureReason::WorkerCrash),
            Some(libc::SIGABRT),
        ),
        (
            CgroupPolicy::ForceFallbackNoCgroup,
            TerminalState::Completed(CompletedOutcome::SemanticError(SemanticError::NonZeroExit(
                134,
            ))),
            None,
        ),
    ] {
        let clock = ManualClock::new(10);
        let backend = HostBackend::new(
            clock.fork(),
            HostBackendConfig::new(policy, default_limits()),
            |_| {
                HostCommandSpec::new("/bin/sh")
                    .with_args(["-c", "exit 134"])
                    .with_forward_budget_args(false)
            },
        )
        .expect("backend");
        let mut layer = JobLayer::new(backend, clock);
        let session = layer.open_session().expect("session");
        let job = layer
            .submit_single(
                JobSpec::single(session, Versions::new(1, 0, 0)),
                WorkerRoleConfig::Run(RunRoleConfig::new()),
                JobBudget::new(1, 500),
                sample_digest(0x61),
            )
            .expect("submit");
        drain_until(&mut layer, Duration::from_secs(10), |l| {
            l.terminal(job).is_some()
        });
        assert_eq!(layer.terminal(job), Some(expected_term));
        let rec = layer.backend().record(job).expect("record");
        assert_eq!(rec.termination_signal, expected_sig);
        assert_eq!(rec.core_dumped, None);
        assert!(layer.shutdown().is_empty());
    }
}

#[test]
fn no_core_dump_rlimit_applied_and_sigabrt_leaves_no_core_files() {
    let _guard = lock_subprocess_tests();
    let core_pattern_res = fs::read_to_string("/proc/sys/kernel/core_pattern");
    let core_pattern_err = core_pattern_res.is_err();
    let core_pattern = core_pattern_res.unwrap_or_default();
    let self_limits = fs::read_to_string("/proc/self/limits").expect("read /proc/self/limits");
    let parent_hard_str = self_limits
        .lines()
        .find_map(|l| l.strip_prefix("Max core file size"))
        .and_then(|rest| rest.split_whitespace().nth(1))
        .expect("Max core file size hard limit in /proc/self/limits");
    let parent_hard_allows_one =
        parent_hard_str == "unlimited" || parent_hard_str.parse::<u64>().is_ok_and(|n| n >= 1);
    let piped = !core_pattern_err && core_pattern.starts_with('|');
    let socket_target = !core_pattern_err && core_pattern.starts_with('@');
    let computed_expected = u64::from(piped && parent_hard_allows_one);
    let expect_caveat = core_pattern_err || socket_target || (piped && !parent_hard_allows_one);
    eprintln!(
        "no-core check: core_pattern={:?}, parent_hard={}, expected_rlimit={}",
        core_pattern.trim(),
        parent_hard_str,
        computed_expected
    );

    let mut work = HandoffDir::new("no-core-dump").expect("handoff dir");

    for policy in [
        CgroupPolicy::RequireSystemdUserScope,
        CgroupPolicy::ForceFallbackNoCgroup,
    ] {
        // 1. Verify worker /proc/self/limits Max core file size equals configured limit.
        let clock = ManualClock::new(10);
        let backend = HostBackend::new(
            clock.fork(),
            HostBackendConfig::new(policy, default_limits()),
            |_| {
                HostCommandSpec::new("/bin/sh")
                    .with_args(["-c", r#"grep "^Max core file size" /proc/self/limits"#])
                    .with_forward_budget_args(false)
            },
        )
        .expect("backend");
        let expected_limit = backend.core_rlimit_bytes();
        assert_eq!(
            expected_limit, computed_expected,
            "core_rlimit_bytes mismatch (core_pattern={core_pattern:?}, parent_hard={parent_hard_str})"
        );
        assert_eq!(
            backend.core_dump_suppression_caveat().is_some(),
            expect_caveat
        );
        let mut layer = JobLayer::new(backend, clock);
        let session = layer.open_session().expect("session");
        let job = layer
            .submit_single(
                JobSpec::single(session, Versions::new(1, 0, 0)),
                WorkerRoleConfig::Run(RunRoleConfig::new()),
                JobBudget::new(1, 500),
                sample_digest(0x71),
            )
            .expect("submit");
        drain_until(&mut layer, Duration::from_secs(20), |l| {
            l.terminal(job).is_some()
        });
        assert_eq!(
            layer.terminal(job),
            Some(TerminalState::Completed(CompletedOutcome::Succeeded(
                CompletionKind::Standard
            )))
        );
        let line = layer
            .backend()
            .record(job)
            .and_then(|r| r.stdout_snapshot.as_ref())
            .map(|s| s.head.clone())
            .unwrap_or_default();
        let rest = line
            .strip_prefix("Max core file size")
            .unwrap_or_else(|| panic!("missing core limit line under {policy:?}: {line:?}"));
        let fields: Vec<&str> = rest.split_whitespace().collect();
        assert!(
            fields.len() >= 2,
            "unexpected /proc/self/limits format under {policy:?}: {line:?}"
        );
        let expected_str = expected_limit.to_string();
        assert_eq!(
            (fields[0], fields[1]),
            (expected_str.as_str(), expected_str.as_str()),
            "core rlimit mismatch under {policy:?} (core_pattern={core_pattern:?}): {line:?}"
        );
        assert!(layer.shutdown().is_empty());

        // 2. Abort worker with SIGABRT and verify signal, core_dumped, and zero core* files.
        let run_dir = work.path().join(format!("{policy:?}"));
        fs::create_dir(&run_dir).expect("mkdir run_dir");
        let clock = ManualClock::new(10);
        let wd = run_dir.clone();
        let backend = HostBackend::new(
            clock.fork(),
            HostBackendConfig::new(policy, default_limits()),
            move |_| {
                HostCommandSpec::new("/bin/sh")
                    .with_args(["-c", "kill -ABRT $$"])
                    .with_working_dir(&wd)
                    .with_forward_budget_args(false)
            },
        )
        .expect("backend");
        let mut layer = JobLayer::new(backend, clock);
        let session = layer.open_session().expect("session");
        let job = layer
            .submit_single(
                JobSpec::single(session, Versions::new(1, 0, 0)),
                WorkerRoleConfig::Run(RunRoleConfig::new()),
                JobBudget::new(1, 500),
                sample_digest(0x72),
            )
            .expect("submit");
        drain_until(&mut layer, Duration::from_secs(20), |l| {
            l.terminal(job).is_some()
        });
        assert_eq!(
            layer.terminal(job),
            Some(TerminalState::Failed(FailureReason::WorkerCrash))
        );
        let rec = layer.backend().record(job).expect("record");
        assert_eq!(rec.termination_signal, Some(libc::SIGABRT));
        if policy == CgroupPolicy::ForceFallbackNoCgroup {
            assert_eq!(rec.core_dumped, Some(false));
        } else {
            assert_eq!(rec.core_dumped, None);
        }
        let core_files: Vec<_> = fs::read_dir(&run_dir)
            .expect("read run_dir")
            .filter_map(Result::ok)
            .filter(|e| e.file_name().to_string_lossy().starts_with("core"))
            .collect();
        assert!(
            core_files.is_empty(),
            "unexpected core files created under {policy:?}: {core_files:?}"
        );
        assert!(layer.shutdown().is_empty());
    }

    work.cleanup().expect("cleanup");
}

#[test]
fn check_role_rejects_parse_sideband_report_false_before_spawn() {
    let _guard = lock_subprocess_tests();
    let mut work = HandoffDir::new("check-no-sideband").expect("handoff");
    let marker = work.path().join("spawned");
    let marker_str = marker.to_string_lossy().into_owned();
    let clock = ManualClock::new(10);
    let backend = HostBackend::new(
        clock.fork(),
        HostBackendConfig::new(CgroupPolicy::ForceFallbackNoCgroup, default_limits()),
        move |_| {
            HostCommandSpec::new("/bin/sh")
                .with_args(["-c", &format!("touch '{marker_str}' && exit 0")])
                .with_forward_budget_args(false)
                .with_parse_sideband_report(false)
        },
    )
    .expect("backend");
    let mut layer = JobLayer::new(backend, clock);
    let session = layer.open_session().expect("session");
    let job = layer
        .submit_single(
            JobSpec::single(session, Versions::new(1, 0, 0)),
            WorkerRoleConfig::Check(CheckRoleConfig::new()),
            JobBudget::new(1, 500),
            sample_digest(0x73),
        )
        .expect("submit");
    drain_until(&mut layer, Duration::from_secs(10), |l| {
        l.terminal(job).is_some()
    });
    assert!(layer.backend().is_job_settled(job));
    assert_eq!(
        layer.terminal(job),
        Some(TerminalState::Failed(FailureReason::InvalidRoleDeclaration))
    );
    let rec = layer.backend().record(job).expect("record");
    assert!(
        rec.teardown_note
            .as_deref()
            .is_some_and(|n| n.contains("parse_sideband_report")),
        "expected parse_sideband_report rejection note, got {:?}",
        rec.teardown_note
    );
    assert!(!marker.exists(), "check worker must never spawn");
    assert!(layer.shutdown().is_empty());
    work.cleanup().expect("cleanup");
}

#[test]
fn parse_sideband_report_false_rejects_structured_report_and_handoff_root() {
    let _guard = lock_subprocess_tests();
    let mut work = HandoffDir::new("no-sideband-incompat").expect("handoff");
    let marker = work.path().join("spawned");
    let handoff = work.path().join("handoff");
    fs::create_dir(&handoff).expect("mkdir handoff");

    for (idx, use_handoff) in [false, true].into_iter().enumerate() {
        let marker_str = marker.to_string_lossy().into_owned();
        let handoff_clone = handoff.clone();
        let clock = ManualClock::new(10);
        let backend = HostBackend::new(
            clock.fork(),
            HostBackendConfig::new(CgroupPolicy::ForceFallbackNoCgroup, default_limits()),
            move |_| {
                let mut spec = HostCommandSpec::new("/bin/sh")
                    .with_args(["-c", &format!("touch '{marker_str}' && exit 0")])
                    .with_forward_budget_args(false)
                    .with_parse_sideband_report(false);
                if use_handoff {
                    spec = spec.with_handoff_root(&handoff_clone);
                } else {
                    spec = spec.with_require_structured_report(true);
                }
                spec
            },
        )
        .expect("backend");
        let mut layer = JobLayer::new(backend, clock);
        let session = layer.open_session().expect("session");
        let job = layer
            .submit_single(
                JobSpec::single(session, Versions::new(idx as u64 + 1, 0, 0)),
                WorkerRoleConfig::Run(RunRoleConfig::new()),
                JobBudget::new(1, 500),
                sample_digest(0x74 + idx as u8),
            )
            .expect("submit");
        drain_until(&mut layer, Duration::from_secs(10), |l| {
            l.terminal(job).is_some()
        });
        assert!(layer.backend().is_job_settled(job));
        assert_eq!(
            layer.terminal(job),
            Some(TerminalState::Failed(FailureReason::InternalError))
        );
        let rec = layer.backend().record(job).expect("record");
        assert!(
            rec.teardown_note
                .as_deref()
                .is_some_and(|n| n.contains("parse_sideband_report")),
            "expected incompatibility note for use_handoff={use_handoff}, got {:?}",
            rec.teardown_note
        );
        assert!(
            !marker.exists(),
            "incompatible spec must never spawn (use_handoff={use_handoff})"
        );
        assert!(layer.shutdown().is_empty());
    }
    work.cleanup().expect("cleanup");
}

#[test]
fn is_job_settled_true_on_pre_record_submit_failure() {
    let _guard = lock_subprocess_tests();
    let clock = ManualClock::new(10);
    let mut backend = HostBackend::new(
        clock.fork(),
        HostBackendConfig::new(CgroupPolicy::ForceFallbackNoCgroup, default_limits()),
        |_| HostCommandSpec::new("/bin/true").with_forward_budget_args(false),
    )
    .expect("backend");
    let job = JobId::new(1).expect("job id");
    let session = SessionId::new(1).expect("session id");
    let req = BackendJobRequest::new(
        job,
        session,
        Versions::new(1, 0, 0),
        WorkerRoleConfig::Run(RunRoleConfig::new()),
        JobBudget::new(0, 500),
        sample_digest(0x76),
        1,
    );
    backend.submit(req);
    assert!(
        backend.record(job).is_none(),
        "pre-record budget rejection must not insert a HostJobRecord"
    );
    assert!(
        backend.is_job_settled(job),
        "pre-record submit rejection must immediately report is_job_settled"
    );
    assert_eq!(
        backend.try_next_event(),
        Some(BackendEvent::Finished {
            job,
            report: FinishReport::Failed(FailureReason::InternalError),
        })
    );
    backend.shutdown();
}

fn create_test_fifo(path: &Path) {
    let _ = fs::remove_file(path);
    let status = Command::new("mkfifo")
        .arg(path)
        .status()
        .expect("spawn mkfifo");
    assert!(
        status.success(),
        "mkfifo {} failed with {status}",
        path.display()
    );
}

fn spawn_fallback_detached_pipe_holder_job(
    label: &str,
) -> (
    JobLayer<HostBackend, ManualClock>,
    JobId,
    PathBuf,
    PathBuf,
    PathBuf,
    fs::File,
) {
    let worker_pid_file = unique_temp_path(&format!("{label}-worker.pid"));
    let holder_pid_file = unique_temp_path(&format!("{label}-holder.pid"));
    let gate_fifo = unique_temp_path(&format!("{label}-gate.fifo"));
    let _ = fs::remove_file(&worker_pid_file);
    let _ = fs::remove_file(&holder_pid_file);
    create_test_fifo(&gate_fifo);
    let gate_rw = OpenOptions::new()
        .read(true)
        .write(true)
        .open(&gate_fifo)
        .expect("open gate fifo O_RDWR");

    let w_str = worker_pid_file.to_string_lossy().into_owned();
    let h_str = holder_pid_file.to_string_lossy().into_owned();
    let f_str = gate_fifo.to_string_lossy().into_owned();
    let clock = ManualClock::new(10);
    let backend = HostBackend::new(
        clock.fork(),
        HostBackendConfig::new(CgroupPolicy::ForceFallbackNoCgroup, default_limits()),
        move |_| {
            HostCommandSpec::new("/bin/sh")
                .with_args([
                    "-c",
                    concat!(
                        "printf '%s\\n' \"$$\" > \"$1.tmp\" && mv \"$1.tmp\" \"$1\"\n",
                        "setsid /bin/sh -c ",
                        "'exec 3< \"$2\"; printf \"%s\\n\" \"$$\" > \"$1.tmp\" && mv \"$1.tmp\" \"$1\"; ",
                        "read -r _ <&3' ",
                        "krino-pipe-holder \"$2\" \"$3\" </dev/null &\n",
                        "while [ ! -e \"$2\" ]; do sleep 0.005; done\n",
                        "exit 0\n",
                    ),
                    "krino-pipe-worker",
                    &w_str,
                    &h_str,
                    &f_str,
                ])
                .with_extra_env([("PATH", "/usr/bin:/bin")])
                .with_forward_budget_args(false)
                .with_parse_sideband_report(false)
        },
    )
    .expect("fallback backend");
    assert!(!backend.uses_cgroup_v2());
    let mut layer = JobLayer::new(backend, clock);
    let session = layer.open_session().expect("session");
    let job = layer
        .submit_single(
            JobSpec::single(session, Versions::new(1, 0, 0)),
            WorkerRoleConfig::Run(RunRoleConfig::new()),
            JobBudget::new(1, 200),
            sample_digest(0x77),
        )
        .expect("submit fallback pipe-holder job");
    (
        layer,
        job,
        worker_pid_file,
        holder_pid_file,
        gate_fifo,
        gate_rw,
    )
}

fn cleanup_detached_pipe_holder(
    holder_pid: u32,
    worker_pid_file: &Path,
    holder_pid_file: &Path,
    gate_fifo: &Path,
) {
    let deadline = Instant::now() + Duration::from_secs(3);
    while is_pid_alive(holder_pid) && Instant::now() < deadline {
        let _ = reap_adopted_child_if_owned(holder_pid);
        std::thread::sleep(Duration::from_millis(10));
    }
    let _ = reap_adopted_child_if_owned(holder_pid);
    assert!(
        !is_pid_alive(holder_pid),
        "detached pipe holder {holder_pid} must exit and be reaped"
    );
    let _ = fs::remove_file(worker_pid_file);
    let _ = fs::remove_file(holder_pid_file);
    let _ = fs::remove_file(gate_fifo);
}

#[test]
fn fallback_persistent_open_pipe_times_out_as_unconfirmed() {
    let _guard = lock_subprocess_tests();
    let (mut layer, job, worker_pid_file, holder_pid_file, gate_fifo, mut gate_rw) =
        spawn_fallback_detached_pipe_holder_job("fb-persistent-eof");

    // Wait until the worker has exited and been reaped by HostBackend while the
    // detached holder continues holding the inherited pipe open past the grace window.
    let wait_deadline = Instant::now() + Duration::from_secs(10);
    let (holder_pid, last_before_reap) = loop {
        let before_poll = Instant::now();
        layer.poll_backend();
        if worker_pid_file.exists() && holder_pid_file.exists() {
            let w_pid = read_pid_file(&worker_pid_file);
            let h_pid = read_pid_file(&holder_pid_file);
            if !Path::new(&format!("/proc/{w_pid}/stat")).exists() {
                break (h_pid, before_poll);
            }
        }
        assert!(
            Instant::now() < wait_deadline,
            "timed out waiting for fallback worker to exit and be reaped"
        );
        std::thread::sleep(Duration::from_millis(2));
    };
    assert!(is_pid_alive(holder_pid));

    drain_until(&mut layer, Duration::from_secs(5), |l| {
        l.terminal(job).is_some()
    });
    // Lower-bound guard proving the production 150 ms grace window actually ran
    // (load can only extend elapsed time, never shorten it).
    assert!(
        last_before_reap.elapsed() >= Duration::from_millis(150),
        "fallback teardown finalized in {:?}, before the 150 ms pipe-EOF grace window",
        last_before_reap.elapsed()
    );
    assert_eq!(
        layer.terminal(job),
        Some(TerminalState::Completed(CompletedOutcome::Succeeded(
            CompletionKind::Standard
        )))
    );
    let rec = layer.backend().record(job).expect("fallback record");
    assert_eq!(rec.teardown_scope, TeardownScope::Unconfirmed);
    assert_eq!(rec.stop_timeline.last_worker_stopped_ns, None);
    assert_eq!(rec.stop_timeline.reusable_ns, None);
    assert!(
        rec.teardown_note
            .as_deref()
            .is_some_and(|n| n.contains("inherited pipes remained open")),
        "expected open-pipe teardown note, got {:?}",
        rec.teardown_note
    );
    assert!(layer.shutdown().is_empty());

    // Now release the detached holder and reap it cleanly.
    gate_rw.write_all(b"go\n").expect("signal holder");
    gate_rw.flush().expect("flush gate fifo");
    drop(gate_rw);
    cleanup_detached_pipe_holder(holder_pid, &worker_pid_file, &holder_pid_file, &gate_fifo);
}
