//! Integration test verifying that `-j <parallelism>` propagated through
//! [`krino_job::WorkerBudgetEnv`] bounds `lean`'s worker thread pool.

#![cfg(target_os = "linux")]
#![forbid(unsafe_code)]

use std::fs;
use std::path::{Path, PathBuf};
use std::time::{Duration, Instant};

use krino_job::{
    CgroupPolicy, CompileRoleConfig, CompletedOutcome, CompletionKind, HandoffDir, HostBackend,
    HostBackendConfig, HostCommandSpec, JobBudget, JobClock, JobLayer, JobSpec, ManualClock,
    OutputLimits, SnapshotDigest, StreamLimit, StreamSnapshot, TerminalState, Versions,
    WorkerBudgetEnv, WorkerRoleConfig,
};

const PARALLEL_TASKS_LEAN: &str = "\
def main : IO Unit := do
  let mut tasks : Array (Task (Except IO.Error Unit)) := #[]
  for _ in [:8] do
    let t ← IO.asTask (do IO.sleep 300)
    tasks := tasks.push t
  for t in tasks do
    let _ ← IO.ofExcept (← IO.wait t)
";

fn run_lean_with_parallelism(
    toolchain_dir: &Path,
    source_file: &Path,
    parallelism: u32,
) -> Duration {
    let lean_bin = toolchain_dir.join("bin").join("lean");
    let sysroot = toolchain_dir.to_string_lossy().into_owned();
    let src_arg = source_file.to_string_lossy().into_owned();
    let clock = ManualClock::new(0);
    let limits = OutputLimits::new(StreamLimit::new(64 * 1024), 64, 512, 32, 512, 100);
    let backend = HostBackend::new(
        clock.fork(),
        HostBackendConfig::new(CgroupPolicy::AutoWithFallback, limits),
        move |req| {
            let mut args = WorkerBudgetEnv::from_budget(&req.budget)
                .expect("valid budget")
                .cli_args();
            args.push("--run".to_owned());
            args.push(src_arg.clone());
            HostCommandSpec::new(&lean_bin)
                .with_args(args)
                .with_forward_budget_args(false)
                .with_extra_env([("LEAN_SYSROOT", sysroot.as_str())])
        },
    )
    .expect("host backend");

    let mut layer = JobLayer::new(backend, clock);
    let session = layer.open_session().expect("session");
    let budget = JobBudget::new(parallelism, 500);
    let started = Instant::now();
    let job = layer
        .submit_single(
            JobSpec::single(session, Versions::new(1, 0, 0)),
            WorkerRoleConfig::Compile(CompileRoleConfig::document_default()),
            budget,
            SnapshotDigest::zero(),
        )
        .expect("submit lean job");

    let deadline = Instant::now() + Duration::from_secs(30);
    while layer.terminal(job).is_none() && Instant::now() < deadline {
        let _ = layer.poll_backend();
        if layer.terminal(job).is_none() {
            let _ = layer.wait_one_event();
        }
    }
    let elapsed = started.elapsed();

    let rec = layer.backend().record(job).cloned();
    assert_eq!(
        layer.terminal(job),
        Some(TerminalState::Completed(CompletedOutcome::Succeeded(
            CompletionKind::Standard
        ))),
        "lean -j {parallelism} did not succeed; stdout={:?}, stderr={:?}",
        rec.as_ref()
            .and_then(|r| r.stdout_snapshot.as_ref())
            .map(StreamSnapshot::render_with_marker),
        rec.as_ref()
            .and_then(|r| r.stderr_snapshot.as_ref())
            .map(StreamSnapshot::render_with_marker),
    );
    assert!(layer.shutdown().is_empty());
    elapsed
}

#[test]
#[ignore = "requires pinned Lean toolchain"]
fn lean_j_flag_bounds_worker_thread_pool() {
    let toolchain_dir = PathBuf::from(
        std::env::var_os("KRINO_LEAN_TOOLCHAIN_DIR")
            .expect("KRINO_LEAN_TOOLCHAIN_DIR must be set to an unpacked pinned Lean toolchain"),
    );
    assert!(
        !toolchain_dir.as_os_str().is_empty(),
        "KRINO_LEAN_TOOLCHAIN_DIR must not be empty"
    );
    assert!(
        toolchain_dir.join("bin").join("lean").is_file(),
        "missing bin/lean under '{}'",
        toolchain_dir.display()
    );

    let mut dir = HandoffDir::new("lean-thread-budget").expect("handoff dir");
    let source_file = dir.path().join("threads.lean");
    fs::write(&source_file, PARALLEL_TASKS_LEAN).expect("write lean snippet");

    let dt_j1 = run_lean_with_parallelism(&toolchain_dir, &source_file, 1);
    let dt_j4 = run_lean_with_parallelism(&toolchain_dir, &source_file, 4);

    assert!(
        dt_j1 >= Duration::from_millis(1800),
        "expected -j 1 to serialize 8x300ms tasks (>= 1800 ms), took {} ms",
        dt_j1.as_millis()
    );
    assert!(
        dt_j4 < Duration::from_millis(1500),
        "expected -j 4 to execute 8x300ms tasks concurrently (< 1500 ms), took {} ms",
        dt_j4.as_millis()
    );
    assert!(
        dt_j1 > dt_j4 + Duration::from_millis(800),
        "expected -j 4 ({} ms) to be significantly faster than -j 1 ({} ms)",
        dt_j4.as_millis(),
        dt_j1.as_millis()
    );

    dir.cleanup().expect("cleanup");
}
