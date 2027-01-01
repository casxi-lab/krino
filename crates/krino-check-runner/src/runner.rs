//! Linux host orchestration for serial dual-checker and single-checker runs
//! over `krino-job`'s [`HostBackend`] and [`JobLayer`].

#![cfg(target_os = "linux")]

use std::fs;
use std::os::unix::fs::DirBuilderExt;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex};

use krino_check::checker::{
    CheckerKind, ConRonOutcome, MAX_CHECKER_BINARY_BYTES, ParanoidOutcome, StagedBinary,
    SynthesisResult, con_ron_args, leanchecker_paranoid_args, stage_verified_binary_with_digest,
    stage_verified_checker_binary, synthesize,
};
use krino_check::seal::CheckedHandoff;
use krino_check::sha256::Digest;
use krino_job::{
    BackendJobRequest, CancelDetail, CancelReason, CheckRoleConfig, EventOutcome, HandoffDir,
    HostBackend, HostCommandSpec, HostJobRecord, JobBackend, JobBudget, JobClock, JobId, JobLayer,
    JobSpec, ScratchCleanup, SessionId, SnapshotDigest, TeardownScope, TerminalState, Versions,
    WorkerRole, WorkerRoleConfig,
};

use crate::budget::{CheckerBudget, DEFAULT_GRACE_PERIOD_NS};
use crate::protocol::{
    read_and_validate_worker_result, read_launch_marker, reclassify_con_ron_outcome,
    reclassify_paranoid_outcome,
};
use crate::{
    CheckRunOutcome, CheckRunRequest, CheckRunnerError, CheckerBinarySpec, CheckerResourceUsage,
    CheckerRunRecord, DualCheckReport, SingleCheckOutcome, SingleCheckReport, SingleCheckRequest,
    SingleCheckerVerdict,
};

#[derive(Clone, Debug, Default)]
pub struct CheckDispatch {
    slot: Arc<Mutex<Option<HostCommandSpec>>>,
}
impl CheckDispatch {
    pub fn new() -> Self {
        Self::default()
    }
    pub fn is_empty(&self) -> bool {
        self.slot
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .is_none()
    }
    fn set(&self, spec: HostCommandSpec) {
        *self.slot.lock().unwrap_or_else(|e| e.into_inner()) = Some(spec);
    }
    fn take(&self) -> Option<HostCommandSpec> {
        self.slot.lock().unwrap_or_else(|e| e.into_inner()).take()
    }
}
pub fn make_check_resolver(
    d: &CheckDispatch,
) -> impl Fn(&BackendJobRequest) -> HostCommandSpec + 'static {
    let cell = d.clone();
    move |_| {
        cell.take()
            .unwrap_or_else(|| HostCommandSpec::new("/bin/false").with_forward_budget_args(false))
    }
}
const fn user_cancel() -> CancelDetail {
    CancelDetail {
        reason: CancelReason::UserStop,
        forced: false,
        budget_note: None,
    }
}
fn err_cfg(msg: impl Into<String>) -> CheckRunnerError {
    CheckRunnerError::InvalidConfig(msg.into())
}
fn validate_worker_bin(path: &Path) -> Result<(), CheckRunnerError> {
    if !path.is_absolute() {
        return Err(err_cfg(format!(
            "worker_bin '{}' must be absolute",
            path.display()
        )));
    }
    let meta = fs::symlink_metadata(path).map_err(|e| err_cfg(format!("worker_bin: {e}")))?;
    if !meta.file_type().is_file() {
        return Err(err_cfg(format!(
            "worker_bin '{}' is not a regular file",
            path.display()
        )));
    }
    Ok(())
}
fn staging_root(configured: Option<&Path>) -> Result<PathBuf, CheckRunnerError> {
    let root = configured
        .map(Path::to_path_buf)
        .unwrap_or_else(std::env::temp_dir);
    if !root.is_absolute() {
        return Err(err_cfg(format!(
            "staging_parent '{}' must be absolute",
            root.display()
        )));
    }
    let root: PathBuf = root.components().collect();
    let meta = fs::symlink_metadata(&root)
        .map_err(|e| err_cfg(format!("staging_parent '{}': {e}", root.display())))?;
    if !meta.file_type().is_dir() {
        return Err(err_cfg(format!(
            "staging_parent '{}' is not a directory",
            root.display()
        )));
    }
    Ok(root)
}
fn stage_outside_cgroup(
    checker: CheckerKind,
    binary: &CheckerBinarySpec,
    parent: &Path,
) -> Result<StagedBinary, krino_check::checker::BinaryVerifyError> {
    if binary.expected_sha256 == checker.expected_digest() {
        stage_verified_checker_binary(checker, &binary.path, parent)
    } else {
        let (name, max) = (checker.binary_name(), MAX_CHECKER_BINARY_BYTES);
        stage_verified_binary_with_digest(name, &binary.path, parent, binary.expected_sha256, max)
    }
}
fn cleanup_pair(handoff_dir: Option<&mut HandoffDir>, staged: Option<StagedBinary>) -> Vec<String> {
    let mut errs = Vec::new();
    if let Some(d) = handoff_dir
        && let Err(e) = d.cleanup()
    {
        errs.push(format!("handoff dir cleanup failed: {e}"));
    }
    if let Some(b) = staged
        && let Err(e) = b.close()
    {
        errs.push(format!("staged binary cleanup failed: {e}"));
    }
    errs
}
fn cleanup_suffix(errs: &[String]) -> String {
    if errs.is_empty() {
        String::new()
    } else {
        format!("; {}", errs.join("; "))
    }
}
fn collect_job_cleanup_errors(host_record: Option<&HostJobRecord>) -> Vec<String> {
    let Some(rec) = host_record else {
        return vec!["host job record absent after terminal state; teardown status unknown".into()];
    };
    let mut errs = Vec::new();
    let started = rec.stdout_snapshot.is_some()
        || rec.stderr_snapshot.is_some()
        || rec.output_summary.is_some()
        || rec.stop_timeline.killed;
    if started && rec.teardown_scope == TeardownScope::Unconfirmed {
        let msg = match rec.teardown_note.as_deref() {
            Some(note) if !note.is_empty() => format!("unconfirmed job teardown: {note}"),
            _ => "unconfirmed job teardown".to_owned(),
        };
        errs.push(msg);
    }
    match &rec.scratch_cleanup {
        ScratchCleanup::CleanupFailed { path, error } => {
            errs.push(format!("job scratch cleanup failed ({path}): {error}"));
        }
        ScratchCleanup::RetainedUnconfirmedTeardown { path } => {
            errs.push(format!(
                "job scratch retained after unconfirmed teardown ({path})"
            ));
        }
        ScratchCleanup::Cleaned | ScratchCleanup::Pending => {}
    }
    errs
}
fn append_cleanup_to_err(err: CheckRunnerError, errs: &[String]) -> CheckRunnerError {
    if errs.is_empty() {
        return err;
    }
    let sfx = cleanup_suffix(errs);
    match err {
        CheckRunnerError::InvalidConfig(m) => CheckRunnerError::InvalidConfig(format!("{m}{sfx}")),
        CheckRunnerError::UnwiredDispatch(m) => {
            CheckRunnerError::UnwiredDispatch(format!("{m}{sfx}"))
        }
        CheckRunnerError::JobLayerError(m) => CheckRunnerError::JobLayerError(format!("{m}{sfx}")),
    }
}
fn drain_job_record<C: JobClock>(
    layer: &mut JobLayer<HostBackend, C>,
    id: JobId,
) -> Option<HostJobRecord> {
    for _ in 0..500 {
        if let Some(rec) = layer.backend_mut().take_record(id) {
            return Some(rec);
        }
        layer.tick_clock();
        layer.poll_backend();
        let _ = layer.wait_one_event();
    }
    layer.backend_mut().take_record(id)
}
fn cancel_parent_if_active<B: JobBackend, C: JobClock>(
    layer: &mut JobLayer<B, C>,
    parent: JobId,
) -> bool {
    if layer.terminal(parent).is_none() {
        layer.cancel(parent, CancelReason::SessionClosed);
        true
    } else {
        false
    }
}
fn try_commit_accepted_parent<B: JobBackend, C: JobClock>(
    layer: &mut JobLayer<B, C>,
    parent_id: JobId,
    synthesis: SynthesisResult,
) -> (SynthesisResult, bool, Option<String>) {
    if !synthesis.is_accepted() {
        cancel_parent_if_active(layer, parent_id);
        return (synthesis, false, None);
    }
    let gate = layer.commit_gate(parent_id);
    let committed_ok = layer
        .terminal(parent_id)
        .is_some_and(TerminalState::is_check_committed);
    let count = layer
        .committed_conclusions()
        .iter()
        .filter(|&&id| id == parent_id)
        .count();
    if gate == EventOutcome::Applied && committed_ok && count == 1 {
        (synthesis, true, None)
    } else {
        cancel_parent_if_active(layer, parent_id);
        let degraded = synthesize(ConRonOutcome::Error, synthesis.leanchecker_paranoid());
        let note =
            format!("parent commit_gate failed (outcome={gate:?}, ok={committed_ok}, n={count})");
        (degraded, false, Some(note))
    }
}
struct OneCheckerInput<'a> {
    session: SessionId,
    versions: Versions,
    parent: Option<JobId>,
    handoff: &'a CheckedHandoff,
    checker: CheckerKind,
    binary: &'a CheckerBinarySpec,
    budget: CheckerBudget,
    worker_bin: &'a Path,
    staging_parent: &'a Path,
}
enum OneCheckerOutcome {
    Cancelled {
        detail: CancelDetail,
        cleanup_errors: Vec<String>,
    },
    Completed {
        verdict: SingleCheckerVerdict,
        terminal: Option<TerminalState>,
        record: Box<CheckerRunRecord>,
    },
}
fn matched_pinned_revision(
    checker: CheckerKind,
    binary: &CheckerBinarySpec,
) -> Option<&'static str> {
    (binary.expected_sha256 == checker.expected_digest()).then_some(checker.pinned_revision())
}
fn base_record(
    checker: CheckerKind,
    pinned_revision: Option<&'static str>,
    argv: Vec<String>,
    parallelism: u32,
    elapsed_clock_ns: u64,
) -> CheckerRunRecord {
    CheckerRunRecord {
        checker,
        pinned_revision,
        verified_binary_sha256: None,
        argv,
        job_id: None,
        terminal_state: None,
        exit_code: None,
        signal: None,
        stdout: String::new(),
        stdout_truncated: false,
        stderr: String::new(),
        stderr_truncated: false,
        zero_declarations: false,
        checker_launched: false,
        resource_usage: CheckerResourceUsage {
            elapsed_clock_ns,
            worker_elapsed_ms: None,
            peak_memory_bytes: None,
            parallelism,
        },
        diagnostic_notes: Vec::new(),
        cleanup_errors: Vec::new(),
        host_record: None,
    }
}
fn error_verdict(checker: CheckerKind) -> SingleCheckerVerdict {
    match checker {
        CheckerKind::ConRon => SingleCheckerVerdict::ConRon(ConRonOutcome::Error),
        CheckerKind::LeanCheckerParanoid => {
            SingleCheckerVerdict::LeanCheckerParanoid(ParanoidOutcome::Error)
        }
    }
}
struct PreparedCheck {
    proof_sha256: Digest,
    frozen_argv: Vec<String>,
    staged: StagedBinary,
    handoff_dir: HandoffDir,
    result_path: PathBuf,
    spec: HostCommandSpec,
}
fn prep_err(
    argv: Vec<String>,
    msg: impl Into<String>,
    ce: Vec<String>,
) -> (Vec<String>, String, Vec<String>) {
    (argv, msg.into(), ce)
}
fn prepare_check(
    input: &OneCheckerInput<'_>,
) -> Result<PreparedCheck, (Vec<String>, String, Vec<String>)> {
    let proof_sha256 = input.handoff.manifest().proof.sha256;
    let proof_str = input.handoff.proof_path().to_str().ok_or_else(|| {
        prep_err(
            Vec::new(),
            "sealed proof path is not valid UTF-8",
            Vec::new(),
        )
    })?;
    let frozen_argv = match input.checker {
        CheckerKind::ConRon => con_ron_args(input.budget.parallelism, proof_str),
        CheckerKind::LeanCheckerParanoid => leanchecker_paranoid_args(proof_str),
    }
    .map_err(|e| {
        prep_err(
            Vec::new(),
            format!("frozen argument construction failed: {e}"),
            Vec::new(),
        )
    })?;

    let staged =
        stage_outside_cgroup(input.checker, input.binary, input.staging_parent).map_err(|e| {
            prep_err(
                frozen_argv.clone(),
                format!("pre-stage binary verification failed: {e}"),
                Vec::new(),
            )
        })?;
    let mut handoff_dir = match HandoffDir::new_in(
        input.staging_parent,
        &format!("check-{}", input.checker.binary_name()),
    ) {
        Ok(d) => d,
        Err(e) => {
            let ce = cleanup_pair(None, Some(staged));
            return Err(prep_err(
                frozen_argv,
                format!("create handoff dir failed: {e}"),
                ce,
            ));
        }
    };
    let work_dir = handoff_dir.path().join("work");
    if let Err(e) = fs::DirBuilder::new().mode(0o700).create(&work_dir) {
        let ce = cleanup_pair(Some(&mut handoff_dir), Some(staged));
        return Err(prep_err(
            frozen_argv,
            format!("create working dir failed: {e}"),
            ce,
        ));
    }

    let mut args = Vec::with_capacity(18);
    let result_path = handoff_dir.path().join("result.json");
    for (k, v) in [
        ("--checker", input.checker.binary_name().to_owned()),
        (
            "--staged-binary",
            staged.exec_path().to_string_lossy().into_owned(),
        ),
        (
            "--expected-sha256",
            input.binary.expected_sha256.to_string(),
        ),
        ("--proof", proof_str.to_owned()),
        ("--proof-sha256", proof_sha256.to_string()),
        ("--result-file", result_path.to_string_lossy().into_owned()),
        ("--stdout-cap", input.budget.stdout_cap_bytes.to_string()),
        ("--stderr-cap", input.budget.stderr_cap_bytes.to_string()),
    ] {
        args.extend([k.to_owned(), v]);
    }
    if input.checker == CheckerKind::ConRon {
        args.extend(["--jobs".to_owned(), input.budget.parallelism.to_string()]);
    }
    let mut spec = HostCommandSpec::new(input.worker_bin)
        .with_args(args)
        .with_working_dir(&work_dir)
        .with_forward_budget_args(false)
        .with_parse_sideband_report(true)
        .with_require_structured_report(true);
    if input.checker == CheckerKind::LeanCheckerParanoid {
        spec = spec.with_extra_env([("LEAN_NUM_THREADS", "1")]);
    }
    Ok(PreparedCheck {
        proof_sha256,
        frozen_argv,
        staged,
        handoff_dir,
        result_path,
        spec,
    })
}
fn run_one_checker_job<C: JobClock>(
    layer: &mut JobLayer<HostBackend, C>,
    dispatch: &CheckDispatch,
    input: &OneCheckerInput<'_>,
    cancel: &AtomicBool,
    on_poll: &mut impl FnMut(&mut JobLayer<HostBackend, C>, CheckerKind, JobId),
) -> Result<OneCheckerOutcome, CheckRunnerError> {
    if cancel.load(Ordering::Acquire) {
        return Ok(OneCheckerOutcome::Cancelled {
            detail: user_cancel(),
            cleanup_errors: Vec::new(),
        });
    }
    let start_ns = layer.clock_mut().now_ns();
    let pinned_rev = matched_pinned_revision(input.checker, input.binary);
    let mut prep = match prepare_check(input) {
        Ok(p) => p,
        Err((argv, note, ce)) => {
            let elapsed = layer.clock_mut().now_ns().saturating_sub(start_ns);
            let mut rec = base_record(
                input.checker,
                pinned_rev,
                argv,
                input.budget.parallelism,
                elapsed,
            );
            rec.diagnostic_notes.push(note);
            rec.diagnostic_notes.extend(ce.iter().cloned());
            rec.cleanup_errors = ce;
            return Ok(OneCheckerOutcome::Completed {
                verdict: error_verdict(input.checker),
                terminal: None,
                record: Box::new(rec),
            });
        }
    };
    let staged_digest = prep.staged.digest();
    let job_budget = input
        .budget
        .to_job_budget(input.checker)
        .map_err(|e| err_cfg(e.to_string()))?;
    let mut job_spec = JobSpec::single(input.session, input.versions);
    if let Some(p) = input.parent {
        job_spec = job_spec.with_parent(p);
    }
    let snap = SnapshotDigest::new(*prep.proof_sha256.as_bytes());
    let role = WorkerRoleConfig::Check(CheckRoleConfig::new());
    dispatch.set(prep.spec);
    let submit_res = layer.submit_single(job_spec, role, job_budget, snap);
    let unconsumed = dispatch.take().is_some();

    let job_id = match submit_res {
        Ok(id) => id,
        Err(err) => {
            let ce = cleanup_pair(Some(&mut prep.handoff_dir), Some(prep.staged));
            let sfx = cleanup_suffix(&ce);
            return Err(CheckRunnerError::JobLayerError(format!(
                "submit {} failed: {err}{sfx}",
                input.checker
            )));
        }
    };
    if unconsumed && layer.backend().record(job_id).is_some() {
        layer.poll_backend();
        if layer.terminal(job_id).is_none() {
            layer.cancel(job_id, CancelReason::UserStop);
        }
        while layer.terminal(job_id).is_none() {
            layer.tick_clock();
            layer.poll_backend();
            let _ = layer.wait_one_event();
        }
        let _ = layer.take_terminal(job_id);
        let unwired_rec = drain_job_record(layer, job_id);
        let mut ce = cleanup_pair(Some(&mut prep.handoff_dir), Some(prep.staged));
        ce.extend(collect_job_cleanup_errors(unwired_rec.as_ref()));
        let sfx = cleanup_suffix(&ce);
        return Err(CheckRunnerError::UnwiredDispatch(format!(
            "CheckDispatch not consumed{sfx}"
        )));
    }

    let mut cancel_sent = false;
    let mut send_cancel_if_set = |l: &mut JobLayer<HostBackend, C>| {
        if cancel.load(Ordering::Acquire) && !cancel_sent {
            l.cancel(job_id, CancelReason::UserStop);
            cancel_sent = true;
        }
    };
    loop {
        send_cancel_if_set(layer);
        on_poll(layer, input.checker, job_id);
        send_cancel_if_set(layer);
        layer.tick_clock();
        layer.poll_backend();
        if layer.terminal(job_id).is_some() {
            on_poll(layer, input.checker, job_id);
            break;
        }
        let _ = layer.wait_one_event();
    }

    let terminal = layer
        .take_terminal(job_id)
        .expect("terminal state present after loop");
    let host_record = if unconsumed {
        layer.backend_mut().take_record(job_id)
    } else {
        drain_job_record(layer, job_id)
    };
    let elapsed_ns = layer.clock_mut().now_ns().saturating_sub(start_ns);
    let parsed =
        read_and_validate_worker_result(&prep.result_path, input.checker, prep.proof_sha256);
    let checker_launched = read_launch_marker(&prep.result_path);
    let mut cleanup_errors = cleanup_pair(Some(&mut prep.handoff_dir), Some(prep.staged));
    cleanup_errors.extend(collect_job_cleanup_errors(host_record.as_ref()));

    if let TerminalState::Cancelled(detail) = terminal {
        return Ok(OneCheckerOutcome::Cancelled {
            detail,
            cleanup_errors,
        });
    }

    let sha = prep.proof_sha256;
    let hr = host_record.as_ref().and_then(|r| r.handoff_report.as_ref());
    let mut rec = base_record(
        input.checker,
        pinned_rev,
        prep.frozen_argv,
        input.budget.parallelism,
        elapsed_ns,
    );
    rec.job_id = Some(job_id);
    rec.terminal_state = Some(terminal);
    rec.checker_launched = checker_launched;

    let (verdict, has_discrepancy) = match input.checker {
        CheckerKind::ConRon => {
            let r = reclassify_con_ron_outcome(terminal, hr, sha, &rec.argv, parsed.as_ref());
            let disc = r.discrepancy.is_some();
            rec.zero_declarations = r.zero_declarations;
            rec.diagnostic_notes.extend(r.discrepancy);
            (SingleCheckerVerdict::ConRon(r.outcome), disc)
        }
        CheckerKind::LeanCheckerParanoid => {
            let r = reclassify_paranoid_outcome(terminal, hr, sha, &rec.argv, parsed.as_ref());
            let disc = r.discrepancy.is_some();
            rec.diagnostic_notes.extend(r.discrepancy);
            (SingleCheckerVerdict::LeanCheckerParanoid(r.outcome), disc)
        }
    };
    if let Some(note) = host_record
        .as_ref()
        .and_then(|r| r.teardown_note.as_deref())
    {
        rec.diagnostic_notes.push(format!("teardown: {note}"));
    }
    rec.diagnostic_notes.extend(cleanup_errors.iter().cloned());
    rec.cleanup_errors = cleanup_errors;

    let is_exhausted = matches!(terminal, TerminalState::ResourceExhausted(_));
    match parsed {
        Ok(rf) => {
            if !is_exhausted && !has_discrepancy && rf.pre_exec_error.is_none() {
                rec.verified_binary_sha256 = Some(staged_digest);
            }
            rec.diagnostic_notes.extend(rf.pre_exec_error);
            rec.diagnostic_notes.extend(rf.spawn_error);
            if !is_exhausted {
                (rec.exit_code, rec.signal) = (rf.exit_code, rf.signal);
            }
            (rec.stdout, rec.stdout_truncated) = (rf.stdout, rf.stdout_truncated);
            (rec.stderr, rec.stderr_truncated) = (rf.stderr, rf.stderr_truncated);
            rec.resource_usage.worker_elapsed_ms = Some(rf.elapsed_ms);
            rec.resource_usage.peak_memory_bytes = rf.peak_memory_bytes;
        }
        Err(err) => {
            rec.diagnostic_notes.push(err.to_string());
            if !is_exhausted {
                rec.signal = host_record.as_ref().and_then(|r| r.termination_signal);
            }
        }
    }
    rec.host_record = host_record;
    Ok(OneCheckerOutcome::Completed {
        verdict,
        terminal: Some(terminal),
        record: Box::new(rec),
    })
}

fn merge_cleanup(mut a: Vec<String>, b: Vec<String>) -> Vec<String> {
    a.extend(b);
    a
}
fn dual_cancelled(detail: CancelDetail, cleanup_errors: Vec<String>) -> CheckRunOutcome {
    CheckRunOutcome::Cancelled {
        detail,
        cleanup_errors,
    }
}
fn single_cancelled(detail: CancelDetail, cleanup_errors: Vec<String>) -> SingleCheckOutcome {
    SingleCheckOutcome::Cancelled {
        detail,
        cleanup_errors,
    }
}
type DualSideOk = (
    SingleCheckerVerdict,
    Option<TerminalState>,
    Box<CheckerRunRecord>,
);
type DualSideCancel = (CancelDetail, Vec<String>);
fn run_dual_side<C: JobClock>(
    layer: &mut JobLayer<HostBackend, C>,
    dispatch: &CheckDispatch,
    input: &OneCheckerInput<'_>,
    parent_id: JobId,
    cancel: &AtomicBool,
    on_poll: &mut impl FnMut(&mut JobLayer<HostBackend, C>, CheckerKind, JobId),
) -> Result<Result<DualSideOk, DualSideCancel>, CheckRunnerError> {
    match run_one_checker_job(layer, dispatch, input, cancel, on_poll) {
        Ok(OneCheckerOutcome::Cancelled {
            detail,
            cleanup_errors,
        }) => {
            cancel_parent_if_active(layer, parent_id);
            Ok(Err((detail, cleanup_errors)))
        }
        Ok(OneCheckerOutcome::Completed {
            verdict,
            terminal,
            record,
        }) => Ok(Ok((verdict, terminal, record))),
        Err(err) => {
            cancel_parent_if_active(layer, parent_id);
            Err(err)
        }
    }
}

/// Runs `con-ron` followed serially by `leanchecker-paranoid` over a sealed [`CheckedHandoff`].
pub fn run_dual_check<C: JobClock>(
    layer: &mut JobLayer<HostBackend, C>,
    dispatch: &CheckDispatch,
    request: &CheckRunRequest<'_>,
    cancel: &AtomicBool,
) -> Result<CheckRunOutcome, CheckRunnerError> {
    run_dual_check_with_hook(layer, dispatch, request, cancel, |_, _, _| {})
}

/// Variant of [`run_dual_check`] accepting a per-poll hook for injected-clock tests.
///
/// `on_poll` is intended for advancing an injected clock and observing job
/// state; cooperative cancellation should be triggered via `cancel`. Calling
/// `cancel_session` directly from `on_poll` after a child job has already
/// reached a terminal state is not guaranteed to produce `Cancelled` (use the
/// `cancel` flag instead).
pub fn run_dual_check_with_hook<C: JobClock>(
    layer: &mut JobLayer<HostBackend, C>,
    dispatch: &CheckDispatch,
    request: &CheckRunRequest<'_>,
    cancel: &AtomicBool,
    mut on_poll: impl FnMut(&mut JobLayer<HostBackend, C>, CheckerKind, JobId),
) -> Result<CheckRunOutcome, CheckRunnerError> {
    request
        .options
        .budgets
        .validate()
        .map_err(|e| err_cfg(e.to_string()))?;
    validate_worker_bin(&request.options.worker_bin)?;
    let staging = staging_root(request.options.staging_parent.as_deref())?;
    if cancel.load(Ordering::Acquire) {
        return Ok(dual_cancelled(user_cancel(), Vec::new()));
    }
    let (proof_sha256, seal_digest) = (
        request.handoff.manifest().proof.sha256,
        request.handoff.seal_digest(),
    );
    let parent_id = layer
        .submit_composite(
            JobSpec::check_parent(request.session, request.versions, 2),
            WorkerRole::Check,
            JobBudget::new(1, DEFAULT_GRACE_PERIOD_NS),
            SnapshotDigest::new(*proof_sha256.as_bytes()),
        )
        .map_err(|e| CheckRunnerError::JobLayerError(format!("submit check parent failed: {e}")))?;

    let mk = |checker, parent, binary, budget| OneCheckerInput {
        session: request.session,
        versions: request.versions,
        parent,
        handoff: request.handoff,
        checker,
        binary,
        budget,
        worker_bin: &request.options.worker_bin,
        staging_parent: &staging,
    };

    // 1. Run `con-ron` first as child 1 of composite parent `P`.
    let cr_in = mk(
        CheckerKind::ConRon,
        Some(parent_id),
        &request.binaries.con_ron,
        request.options.budgets.con_ron,
    );
    let (verdict, term, mut cr_rec) =
        match run_dual_side(layer, dispatch, &cr_in, parent_id, cancel, &mut on_poll)? {
            Ok(v) => v,
            Err((d, ce)) => return Ok(dual_cancelled(d, ce)),
        };
    let cr_out = match verdict {
        SingleCheckerVerdict::ConRon(o) => o,
        SingleCheckerVerdict::LeanCheckerParanoid(_) => ConRonOutcome::Error,
    };
    let mut runner_cancelled_parent = false;
    let par_parent = if cr_out == ConRonOutcome::Accepted {
        Some(parent_id)
    } else {
        if term.is_none_or(TerminalState::is_succeeded) {
            runner_cancelled_parent |= cancel_parent_if_active(layer, parent_id);
        }
        None
    };
    if cancel.load(Ordering::Acquire) {
        cancel_parent_if_active(layer, parent_id);
        return Ok(dual_cancelled(user_cancel(), cr_rec.cleanup_errors));
    }
    if !runner_cancelled_parent
        && let Some(TerminalState::Cancelled(detail)) = layer.terminal(parent_id)
    {
        return Ok(dual_cancelled(detail, cr_rec.cleanup_errors));
    }

    // 2. Run `leanchecker-paranoid` serially as child 2 of `P` or standalone leaf.
    let par_in = mk(
        CheckerKind::LeanCheckerParanoid,
        par_parent,
        &request.binaries.leanchecker_paranoid,
        request.options.budgets.leanchecker_paranoid,
    );
    let (verdict, _, par_rec) =
        match run_dual_side(layer, dispatch, &par_in, parent_id, cancel, &mut on_poll) {
            Ok(Ok(v)) => v,
            Ok(Err((d, ce))) => {
                return Ok(dual_cancelled(d, merge_cleanup(cr_rec.cleanup_errors, ce)));
            }
            Err(err) => return Err(append_cleanup_to_err(err, &cr_rec.cleanup_errors)),
        };
    let par_out = match verdict {
        SingleCheckerVerdict::LeanCheckerParanoid(o) => o,
        SingleCheckerVerdict::ConRon(_) => ParanoidOutcome::Error,
    };
    if par_parent.is_some() && par_out != ParanoidOutcome::Accepted {
        runner_cancelled_parent |= cancel_parent_if_active(layer, parent_id);
    }

    // 3. Re-verify the sealed handoff before synthesizing or committing `P`.
    let reverify = request.handoff.reverify_after_check();
    if reverify.is_err() || cancel.load(Ordering::Acquire) {
        cancel_parent_if_active(layer, parent_id);
        let cleanup_errors = merge_cleanup(cr_rec.cleanup_errors, par_rec.cleanup_errors);
        return Ok(match reverify {
            Err(error) => CheckRunOutcome::Invalidated {
                error,
                cleanup_errors,
            },
            Ok(()) => dual_cancelled(user_cancel(), cleanup_errors),
        });
    }
    if !runner_cancelled_parent
        && let Some(TerminalState::Cancelled(detail)) = layer.terminal(parent_id)
    {
        let cleanup_errors = merge_cleanup(cr_rec.cleanup_errors, par_rec.cleanup_errors);
        return Ok(dual_cancelled(detail, cleanup_errors));
    }

    // 4. Synthesize via `krino-check` and commit `P` strictly when accepted.
    let (synthesis, committed, note) =
        try_commit_accepted_parent(layer, parent_id, synthesize(cr_out, par_out));
    cr_rec.diagnostic_notes.extend(note);
    let parent_terminal = layer.terminal(parent_id).expect("parent must be terminal");
    Ok(CheckRunOutcome::Synthesized(Box::new(DualCheckReport {
        proof_sha256,
        seal_digest,
        parent_job_id: parent_id,
        parent_terminal,
        conclusion_committed: committed,
        synthesis,
        con_ron: *cr_rec,
        leanchecker_paranoid: *par_rec,
    })))
}

/// Runs a single checker over a sealed [`CheckedHandoff`] for measurement or
/// diagnostic purposes without synthesizing or committing any dual-checker
/// acceptance conclusion.
pub fn run_single_checker<C: JobClock>(
    layer: &mut JobLayer<HostBackend, C>,
    dispatch: &CheckDispatch,
    request: &SingleCheckRequest<'_>,
    cancel: &AtomicBool,
) -> Result<SingleCheckOutcome, CheckRunnerError> {
    run_single_checker_with_hook(layer, dispatch, request, cancel, |_, _, _| {})
}

/// Variant of [`run_single_checker`] accepting a per-poll hook for injected-clock tests.
///
/// `on_poll` is intended for advancing an injected clock and observing job
/// state; cooperative cancellation should be triggered via `cancel`. Calling
/// `cancel_session` directly from `on_poll` after a child job has already
/// reached a terminal state is not guaranteed to produce `Cancelled` (use the
/// `cancel` flag instead).
pub fn run_single_checker_with_hook<C: JobClock>(
    layer: &mut JobLayer<HostBackend, C>,
    dispatch: &CheckDispatch,
    request: &SingleCheckRequest<'_>,
    cancel: &AtomicBool,
    mut on_poll: impl FnMut(&mut JobLayer<HostBackend, C>, CheckerKind, JobId),
) -> Result<SingleCheckOutcome, CheckRunnerError> {
    request
        .options
        .budget
        .to_job_budget(request.checker)
        .map_err(|e| CheckRunnerError::InvalidConfig(e.to_string()))?;
    validate_worker_bin(&request.options.worker_bin)?;
    let staging = staging_root(request.options.staging_parent.as_deref())?;
    if cancel.load(Ordering::Acquire) {
        return Ok(single_cancelled(user_cancel(), Vec::new()));
    }
    let input = OneCheckerInput {
        session: request.session,
        versions: request.versions,
        parent: None,
        handoff: request.handoff,
        checker: request.checker,
        binary: request.binary,
        budget: request.options.budget,
        worker_bin: &request.options.worker_bin,
        staging_parent: &staging,
    };
    let (verdict, record) =
        match run_one_checker_job(layer, dispatch, &input, cancel, &mut on_poll)? {
            OneCheckerOutcome::Cancelled {
                detail,
                cleanup_errors,
            } => return Ok(single_cancelled(detail, cleanup_errors)),
            OneCheckerOutcome::Completed {
                verdict, record, ..
            } => (verdict, record),
        };

    if let Err(error) = request.handoff.reverify_after_check() {
        return Ok(SingleCheckOutcome::Invalidated {
            error,
            cleanup_errors: record.cleanup_errors,
        });
    }
    if cancel.load(Ordering::Acquire) {
        return Ok(single_cancelled(user_cancel(), record.cleanup_errors));
    }

    Ok(SingleCheckOutcome::Completed(Box::new(SingleCheckReport {
        proof_sha256: request.handoff.manifest().proof.sha256,
        seal_digest: request.handoff.seal_digest(),
        verdict,
        record: *record,
    })))
}

#[cfg(test)]
mod tests {
    use super::*;
    use krino_check::checker::CombinedVerdict;
    use krino_job::{
        ControllableBackend, ManualClock, MemoryEnforcement, OutputLimits, OutputPipeline,
        StreamLimit, WorkerBudgetEnv,
    };

    fn sample_host_record(
        teardown_scope: TeardownScope,
        teardown_note: Option<&str>,
        scratch_cleanup: ScratchCleanup,
    ) -> HostJobRecord {
        let env = WorkerBudgetEnv::from_budget(&JobBudget::new(1, DEFAULT_GRACE_PERIOD_NS))
            .expect("valid budget");
        let mut rec = HostJobRecord::new(
            JobId::new(1).expect("nonzero job id"),
            MemoryEnforcement::UnenforcedNoCgroup {
                reason: "test fallback".to_owned(),
            },
            env,
        );
        rec.teardown_scope = teardown_scope;
        rec.teardown_note = teardown_note.map(str::to_owned);
        rec.scratch_cleanup = scratch_cleanup;
        rec
    }

    #[test]
    fn collect_job_cleanup_errors_matrix() {
        // 1. Confirmed cgroup process-tree teardown + cleaned scratch -> empty.
        let mut confirmed = sample_host_record(
            TeardownScope::ProcessTreeConfirmed,
            None,
            ScratchCleanup::Cleaned,
        );
        confirmed.stop_timeline.killed = false;
        assert!(collect_job_cleanup_errors(Some(&confirmed)).is_empty());

        // 2. Fallback normal teardown with FALLBACK_CLOSED_STDIO_NOTE -> empty.
        let mut normal_fallback = sample_host_record(
            TeardownScope::ProcessGroupOnly,
            Some("fallback mode: process group closed stdio"),
            ScratchCleanup::Cleaned,
        );
        normal_fallback.stop_timeline.killed = true;
        assert!(collect_job_cleanup_errors(Some(&normal_fallback)).is_empty());

        // 3. Started job (killed == true) + Unconfirmed teardown -> reported.
        let mut started_unconfirmed = sample_host_record(
            TeardownScope::Unconfirmed,
            Some("cgroup.kill failed"),
            ScratchCleanup::Cleaned,
        );
        started_unconfirmed.stop_timeline.killed = true;
        let errs = collect_job_cleanup_errors(Some(&started_unconfirmed));
        assert_eq!(errs, ["unconfirmed job teardown: cgroup.kill failed"]);

        // 3b. Started job via output_summary (killed == false) + Unconfirmed +
        //     RetainedUnconfirmedTeardown -> reports both errors.
        let mut started_via_summary = sample_host_record(
            TeardownScope::Unconfirmed,
            None,
            ScratchCleanup::RetainedUnconfirmedTeardown {
                path: "scratch-c".to_owned(),
            },
        );
        started_via_summary.stop_timeline.killed = false;
        let mut pipeline =
            OutputPipeline::new(OutputLimits::new(StreamLimit::new(64), 4, 64, 4, 64, 1))
                .expect("valid output limits");
        started_via_summary.output_summary = Some(pipeline.finish_summary());
        let errs = collect_job_cleanup_errors(Some(&started_via_summary));
        assert_eq!(errs.len(), 2);
        assert!(errs[0].contains("unconfirmed job teardown"));
        assert!(errs[1].contains("retained after unconfirmed teardown"));

        // 4. Never-started default record (no snapshots/summary, killed == false,
        //    Unconfirmed, Pending) -> empty (no false-positive leak warning).
        let unstarted_default =
            sample_host_record(TeardownScope::Unconfirmed, None, ScratchCleanup::Pending);
        assert!(collect_job_cleanup_errors(Some(&unstarted_default)).is_empty());

        // 5. Both scratch failure variants reported even when job never started.
        let failed_scratch = sample_host_record(
            TeardownScope::Unconfirmed,
            None,
            ScratchCleanup::CleanupFailed {
                path: "scratch-b".to_owned(),
                error: "permission denied".to_owned(),
            },
        );
        let errs = collect_job_cleanup_errors(Some(&failed_scratch));
        assert_eq!(errs.len(), 1);
        assert!(errs[0].contains("scratch cleanup failed"));
        assert!(errs[0].contains("permission denied"));

        let retained_scratch = sample_host_record(
            TeardownScope::Unconfirmed,
            None,
            ScratchCleanup::RetainedUnconfirmedTeardown {
                path: "scratch-a".to_owned(),
            },
        );
        let errs = collect_job_cleanup_errors(Some(&retained_scratch));
        assert_eq!(errs.len(), 1);
        assert!(errs[0].contains("retained after unconfirmed teardown"));

        // 6. Absent HostJobRecord -> reports missing record / unknown teardown status.
        let missing = collect_job_cleanup_errors(None);
        assert_eq!(missing.len(), 1);
        assert!(missing[0].contains("absent"));
        assert!(missing[0].contains("unknown"));
    }

    #[test]
    fn append_cleanup_to_err_preserves_messages_and_empty_noop() {
        let orig_cfg = CheckRunnerError::InvalidConfig("bad cfg".to_owned());
        assert_eq!(append_cleanup_to_err(orig_cfg.clone(), &[]), orig_cfg);

        let errs = ["err-a".to_owned(), "err-b".to_owned()];
        assert_eq!(
            append_cleanup_to_err(CheckRunnerError::InvalidConfig("cfg".to_owned()), &errs),
            CheckRunnerError::InvalidConfig("cfg; err-a; err-b".to_owned())
        );
        assert_eq!(
            append_cleanup_to_err(
                CheckRunnerError::UnwiredDispatch("unwired".to_owned()),
                &errs
            ),
            CheckRunnerError::UnwiredDispatch("unwired; err-a; err-b".to_owned())
        );
        assert_eq!(
            append_cleanup_to_err(CheckRunnerError::JobLayerError("submit".to_owned()), &errs),
            CheckRunnerError::JobLayerError("submit; err-a; err-b".to_owned())
        );
    }

    #[test]
    fn commit_gate_failure_degrades_accepted_synthesis_to_error() {
        let mut layer = JobLayer::new(ControllableBackend::new(), ManualClock::new(0));
        let session = layer.open_session().expect("open session");
        let parent = layer
            .submit_composite(
                JobSpec::check_parent(session, Versions::new(1, 0, 0), 2),
                WorkerRole::Check,
                JobBudget::new(1, DEFAULT_GRACE_PERIOD_NS),
                SnapshotDigest::zero(),
            )
            .expect("submit parent");
        let accepted = synthesize(ConRonOutcome::Accepted, ParanoidOutcome::Accepted);
        let (degraded, committed, note) = try_commit_accepted_parent(&mut layer, parent, accepted);
        assert!(!committed && degraded.verdict() == CombinedVerdict::Error && note.is_some());
        assert!(layer.committed_conclusions().is_empty());
        assert!(matches!(
            layer.terminal(parent),
            Some(TerminalState::Cancelled(_))
        ));
    }
}
