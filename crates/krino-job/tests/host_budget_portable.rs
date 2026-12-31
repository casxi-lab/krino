//! Portable unit and integration tests for host budget derivation,
//! memory-enforcement display, stop-timeline monotonicity, and host records.

#![forbid(unsafe_code)]

use krino_job::{
    BudgetError, ExecutionMode, HostJobRecord, JobBudget, JobId, MemoryEnforcement, StopTimeline,
    TeardownScope, WorkerBudgetEnv,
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
    assert!(record.stop_timeline.is_monotonic());
}
