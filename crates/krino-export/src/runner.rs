//! Linux host orchestration driving `krino-job`'s [`HostBackend`] and
//! [`JobLayer`] for proof-side export, span extraction, trusted rewriting, and
//! independent statement-side export and sealing.

#![cfg(target_os = "linux")]

use std::fs::{self, OpenOptions};
use std::io::Write;
use std::os::unix::fs::OpenOptionsExt;
use std::path::Path;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex};

use krino_check::export::validate_export_stream;
use krino_check::rewrite::{rewrite_proof_spans_to_sorry, validate_rewrite_spans};
use krino_check::seal::{SealBundleRequest, seal_export_bundle};
use krino_check::sha256::sha256;
use krino_job::{
    BackendJobRequest, CancelDetail, CancelReason, CompileRoleConfig, CompletedOutcome,
    CompletionKind, FinalReportKind, HandoffDir, HostBackend, HostCommandSpec, HostJobRecord,
    JobClock, JobId, JobLayer, JobSpec, ScratchCleanup, SemanticError, SessionId, SnapshotDigest,
    TeardownScope, TerminalState, Versions, WorkerRoleConfig,
};

use crate::{
    ExportOptions, ExportOutcome, ExportRequest, ExportRunError, ExportSide, ExportSideOutput,
    MAX_SPAN_REPORT_BYTES, StatementSideMode, ToolchainPaths, WORKER_EXIT_EXPORT_OVERSIZED,
    WORKER_EXIT_EXPORT_TRUNCATED, WORKER_EXIT_SPAN_EXTRACTOR_ERROR, bound_diagnostics,
    budget_memory_mb, parse_and_verify_extracted_spans, read_handoff_file_checked,
    validate_export_targets, validate_module_name,
};

/// Single-slot command-dispatch cell connecting [`export_and_seal`] to a
/// caller-owned [`HostBackend`] built with [`make_export_resolver`].
///
/// Using a single slot (always cleared immediately after `submit_single`)
/// guarantees that an early failure inside `HostBackend::submit` before calling
/// the resolver can never leave a stale command spec for a later job.
#[derive(Clone, Debug, Default)]
pub struct ExportDispatch {
    slot: Arc<Mutex<Option<HostCommandSpec>>>,
}

impl ExportDispatch {
    /// Creates an empty single-slot dispatch cell.
    pub fn new() -> Self {
        Self::default()
    }
    /// Returns `true` when no pending command spec is waiting in the slot.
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

/// Builds a [`HostBackend`] command resolver backed by `dispatch`.
pub fn make_export_resolver(
    dispatch: &ExportDispatch,
) -> impl Fn(&BackendJobRequest) -> HostCommandSpec + 'static {
    let cell = dispatch.clone();
    move |_req: &BackendJobRequest| {
        cell.take()
            .unwrap_or_else(|| HostCommandSpec::new("/bin/false").with_forward_budget_args(false))
    }
}

struct WorkerJobOutput {
    bytes: Vec<u8>,
    job_id: JobId,
    host_record: HostJobRecord,
}

fn write_private_file(path: &Path, bytes: &[u8]) -> Result<(), ExportRunError> {
    let mut f = OpenOptions::new()
        .write(true)
        .create_new(true)
        .mode(0o600)
        .open(path)
        .map_err(|e| ExportRunError::IoError(format!("create '{}': {e}", path.display())))?;
    f.write_all(bytes)
        .and_then(|()| f.flush())
        .map_err(|e| ExportRunError::IoError(format!("write '{}': {e}", path.display())))
}

fn extract_bounded_diagnostics(
    rec: Option<&HostJobRecord>,
    include_routine_teardown: bool,
) -> String {
    let Some(rec) = rec else {
        return String::new();
    };
    let mut combined = Vec::new();
    let push_line = |buf: &mut Vec<u8>, bytes: &[u8]| {
        if !bytes.is_empty() {
            if !buf.is_empty() && !buf.ends_with(b"\n") {
                buf.push(b'\n');
            }
            buf.extend_from_slice(bytes);
        }
    };
    if let Some(pe) = rec
        .handoff_report
        .as_ref()
        .and_then(|h| h.protocol_error.as_deref())
    {
        push_line(&mut combined, format!("protocol_error: {pe}").as_bytes());
    }
    let cleanup_failed = matches!(rec.scratch_cleanup, ScratchCleanup::CleanupFailed { .. });
    if include_routine_teardown
        || rec.teardown_scope == TeardownScope::Unconfirmed
        || cleanup_failed
    {
        if let Some(note) = rec.teardown_note.as_deref() {
            push_line(&mut combined, format!("teardown: {note}").as_bytes());
        }
        if let ScratchCleanup::CleanupFailed { path, error } = &rec.scratch_cleanup
            && !rec
                .teardown_note
                .as_deref()
                .is_some_and(|n| n.contains("scratch cleanup failed"))
        {
            push_line(
                &mut combined,
                format!("teardown: scratch cleanup failed for '{path}': {error}").as_bytes(),
            );
        }
    }
    for snap in [&rec.stderr_snapshot, &rec.stdout_snapshot]
        .into_iter()
        .flatten()
    {
        push_line(&mut combined, snap.head.as_bytes());
        push_line(&mut combined, snap.tail.as_bytes());
    }
    bound_diagnostics(&combined)
}

fn check_cancelled(cancel: &AtomicBool, side: ExportSide) -> Result<(), ExportRunError> {
    if cancel.load(Ordering::Acquire) {
        return Err(ExportRunError::JobFailed {
            side,
            terminal: TerminalState::Cancelled(CancelDetail {
                reason: CancelReason::UserStop,
                forced: false,
                budget_note: None,
            }),
            detail: "cancelled by caller".to_owned(),
        });
    }
    Ok(())
}

/// Polls until `HostBackend` finalizes `job_id`'s teardown record.
///
/// The 500-iteration cap avoids hanging indefinitely while scaling with the
/// backend's configured `poll_slice_ms` (default 10 ms -> ~5 s, matching the
/// backend kill grace window).
fn drain_job_record<C: JobClock>(
    layer: &mut JobLayer<HostBackend, C>,
    job_id: JobId,
) -> Option<HostJobRecord> {
    for _ in 0..500 {
        if let Some(rec) = layer.backend_mut().take_record(job_id) {
            return Some(rec);
        }
        layer.tick_clock();
        layer.poll_backend();
        let _ = layer.wait_one_event();
    }
    layer.backend_mut().take_record(job_id)
}

fn cleanup_err(handoff_dir: &mut HandoffDir) -> Option<String> {
    handoff_dir
        .cleanup()
        .err()
        .map(|e| format!("handoff cleanup failed: {e}"))
}

fn append_note(base: String, note: Option<String>) -> String {
    match note {
        Some(n) if base.is_empty() => n,
        Some(n) => format!("{base}\n{n}"),
        None => base,
    }
}

#[allow(clippy::too_many_arguments)]
fn build_worker_args(
    mode: &str,
    toolchain: &ToolchainPaths,
    include_exporter: bool,
    module_name: &str,
    src_path: &Path,
    handoff: &Path,
    output_file: &str,
    limit_flag: &str,
    max_bytes: u64,
    options: &ExportOptions,
    targets: &[&str],
) -> Vec<String> {
    let mut args = vec![
        mode.to_owned(),
        "--toolchain-root".to_owned(),
        toolchain.root.to_string_lossy().into_owned(),
        "--lean".to_owned(),
        toolchain.lean.to_string_lossy().into_owned(),
    ];
    if include_exporter {
        args.push("--leanexport".to_owned());
        args.push(toolchain.leanexport.to_string_lossy().into_owned());
    }
    args.extend([
        "--module".to_owned(),
        module_name.to_owned(),
        "--source".to_owned(),
        src_path.to_string_lossy().into_owned(),
        "--handoff-dir".to_owned(),
        handoff.to_string_lossy().into_owned(),
        "--output-file".to_owned(),
        output_file.to_owned(),
        limit_flag.to_owned(),
        max_bytes.to_string(),
        "--parallelism".to_owned(),
        options.budget.parallelism.max(1).to_string(),
    ]);
    if let Some(mb) = budget_memory_mb(&options.budget) {
        args.extend(["--memory-mb".to_owned(), mb.to_string()]);
    }
    if let Some(hb) = options.budget.max_heartbeats {
        args.extend(["--max-heartbeats".to_owned(), hb.to_string()]);
    }
    args.push("--".to_owned());
    args.extend(targets.iter().map(|t| (*t).to_owned()));
    args
}

#[allow(clippy::too_many_arguments)]
fn run_worker_job<C: JobClock>(
    layer: &mut JobLayer<HostBackend, C>,
    dispatch: &ExportDispatch,
    session: SessionId,
    versions: Versions,
    options: &ExportOptions,
    side: ExportSide,
    source_bytes: &[u8],
    output_filename: &str,
    max_artifact_bytes: u64,
    build_args: impl FnOnce(&Path, &Path) -> Vec<String>,
    cancel: &AtomicBool,
) -> Result<WorkerJobOutput, ExportRunError> {
    let mut handoff_dir = HandoffDir::new(&format!("krino-{side}"))
        .map_err(|e| ExportRunError::IoError(format!("create handoff dir: {e}")))?;
    let source_path = handoff_dir.path().join(".input-source.lean");
    if let Err(err) = write_private_file(&source_path, source_bytes) {
        let note = cleanup_err(&mut handoff_dir);
        return Err(match err {
            ExportRunError::IoError(msg) => ExportRunError::IoError(append_note(msg, note)),
            other => other,
        });
    }

    // Structured reporting is enforced on success (`final_kind == Ok` with validated export)
    // and on elaboration errors (`final elaboration_error`); worker-specific non-zero exits
    // (oversized / truncated) intentionally omit a report file so `HostBackend` preserves
    // their exact `NonZeroExit` code rather than collapsing them to `ProtocolError`.
    let spec = HostCommandSpec::new(&options.worker_bin)
        .with_args(build_args(&source_path, handoff_dir.path()))
        .with_forward_budget_args(false)
        .with_require_structured_report(false)
        .with_handoff_root(handoff_dir.path())
        .with_max_export_bytes(max_artifact_bytes);
    dispatch.set(spec);

    let snap = SnapshotDigest::new(*sha256(source_bytes).as_bytes());
    let role = WorkerRoleConfig::Compile(CompileRoleConfig::document_default());
    let submit_res = layer.submit_single(
        JobSpec::single(session, versions),
        role,
        options.budget,
        snap,
    );
    // Always clear the single dispatch slot immediately after `submit_single` returns so an
    // early error inside `HostBackend::submit` before calling the resolver never leaks a stale spec.
    let unconsumed = dispatch.take().is_some();
    let job_id = match submit_res {
        Ok(id) => id,
        Err(e) => {
            let note = cleanup_err(&mut handoff_dir);
            return Err(ExportRunError::IoError(append_note(
                format!("submit {side} job failed: {e}"),
                note,
            )));
        }
    };
    if unconsumed && layer.backend().record(job_id).is_some() {
        // `HostBackend::submit` inserts `HostJobRecord` immediately before calling
        // its resolver; earlier pre-launch failures never insert a record.
        // Checking `record(job_id).is_some()` therefore separates an unwired
        // `ExportDispatch` from a pre-launch failure independent of exit timing.
        layer.poll_backend();
        if layer.terminal(job_id).is_none() {
            layer.cancel(job_id, CancelReason::UserStop);
        }
        loop {
            layer.tick_clock();
            layer.poll_backend();
            if layer.terminal(job_id).is_some() {
                break;
            }
            let _ = layer.wait_one_event();
        }
        let _ = layer.take_terminal(job_id);
        let rec = drain_job_record(layer, job_id);
        let mut msg = "ExportDispatch was not consumed by HostBackend resolver".to_owned();
        if rec.is_none() {
            msg.push_str(&format!(
                "; worker process was not confirmed stopped before cleanup of '{}'",
                handoff_dir.path().display()
            ));
        }
        let note = cleanup_err(&mut handoff_dir);
        return Err(ExportRunError::InvalidRequest(append_note(msg, note)));
    }

    let mut cancel_sent = false;
    loop {
        if cancel.load(Ordering::Acquire) && !cancel_sent {
            layer.cancel(job_id, CancelReason::UserStop);
            cancel_sent = true;
        }
        layer.tick_clock();
        layer.poll_backend();
        if layer.terminal(job_id).is_some() {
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
    let final_path = handoff_dir.path().join(output_filename);

    if !matches!(
        terminal,
        TerminalState::Completed(CompletedOutcome::Succeeded(CompletionKind::Standard))
    ) {
        let leaked_final = fs::symlink_metadata(&final_path).is_ok();
        let stop_note = if unconsumed {
            Some("job failed before worker launch".to_owned())
        } else if host_record.is_none() {
            Some(format!(
                "worker process was not confirmed stopped before cleanup of '{}'",
                handoff_dir.path().display()
            ))
        } else {
            None
        };
        let is_job_failed = leaked_final
            || !matches!(
                terminal,
                TerminalState::Completed(CompletedOutcome::SemanticError(
                    SemanticError::ElaborationError
                        | SemanticError::NonZeroExit(
                            WORKER_EXIT_EXPORT_OVERSIZED
                                | WORKER_EXIT_EXPORT_TRUNCATED
                                | WORKER_EXIT_SPAN_EXTRACTOR_ERROR
                        )
                ))
            );
        let clean_note = cleanup_err(&mut handoff_dir);
        let diag = bound_diagnostics(
            append_note(
                append_note(
                    extract_bounded_diagnostics(host_record.as_ref(), is_job_failed),
                    stop_note,
                ),
                clean_note,
            )
            .as_bytes(),
        );
        if leaked_final {
            return Err(ExportRunError::JobFailed {
                side,
                terminal,
                detail: format!(
                    "worker left unexpected final artifact '{output_filename}' on non-success exit (cleaned up): {diag}"
                ),
            });
        }
        return match terminal {
            TerminalState::Completed(CompletedOutcome::SemanticError(
                SemanticError::ElaborationError,
            )) => Err(ExportRunError::ElaborationFailed {
                side,
                diagnostics: diag,
            }),
            TerminalState::Completed(CompletedOutcome::SemanticError(
                SemanticError::NonZeroExit(WORKER_EXIT_EXPORT_OVERSIZED),
            )) => Err(ExportRunError::ExportOversized {
                side,
                max_bytes: max_artifact_bytes,
            }),
            TerminalState::Completed(CompletedOutcome::SemanticError(
                SemanticError::NonZeroExit(WORKER_EXIT_EXPORT_TRUNCATED),
            )) => Err(ExportRunError::ExportTruncated { side, detail: diag }),
            TerminalState::Completed(CompletedOutcome::SemanticError(
                SemanticError::NonZeroExit(WORKER_EXIT_SPAN_EXTRACTOR_ERROR),
            )) => Err(ExportRunError::SpanExtractionFailed(diag)),
            other => Err(ExportRunError::JobFailed {
                side,
                terminal: other,
                detail: diag,
            }),
        };
    }

    let Some(rec) = host_record else {
        let note = cleanup_err(&mut handoff_dir);
        return Err(ExportRunError::IoError(append_note(
            format!("missing HostJobRecord for completed {side} job {job_id}"),
            note,
        )));
    };
    let Some(hr) = rec.handoff_report.as_ref() else {
        let note = cleanup_err(&mut handoff_dir);
        return Err(ExportRunError::IoError(append_note(
            format!("missing HandoffReport for completed {side} job {job_id}"),
            note,
        )));
    };
    if hr.final_kind != Some(FinalReportKind::Ok) {
        let note = cleanup_err(&mut handoff_dir);
        return Err(ExportRunError::IoError(append_note(
            format!(
                "completed {side} job {job_id} had unexpected final_kind {:?}",
                hr.final_kind
            ),
            note,
        )));
    }
    let (Some(rel), Some(reported_size)) = (hr.export_relpath.as_deref(), hr.export_size) else {
        let note = cleanup_err(&mut handoff_dir);
        return Err(ExportRunError::IoError(append_note(
            format!("completed {side} job {job_id} omitted export path or size in sideband report"),
            note,
        )));
    };
    if rel != output_filename {
        let note = cleanup_err(&mut handoff_dir);
        return Err(ExportRunError::IoError(append_note(
            format!("completed {side} job {job_id} reported '{rel}', expected '{output_filename}'"),
            note,
        )));
    }
    if reported_size > max_artifact_bytes {
        let _ = cleanup_err(&mut handoff_dir);
        return Err(ExportRunError::ExportOversized {
            side,
            max_bytes: max_artifact_bytes,
        });
    }

    let bytes_res = read_handoff_file_checked(&final_path, Some(reported_size), max_artifact_bytes);
    let clean_note = cleanup_err(&mut handoff_dir);
    let bytes = match bytes_res {
        Ok(b) => b,
        Err(ExportRunError::IoError(msg)) => {
            return Err(ExportRunError::IoError(append_note(msg, clean_note)));
        }
        Err(other) => return Err(other),
    };
    if let Some(note) = clean_note {
        return Err(ExportRunError::IoError(note));
    }
    Ok(WorkerJobOutput {
        bytes,
        job_id,
        host_record: rec,
    })
}

/// Orchestrates proof-side export, optional statement-side span extraction,
/// trusted `krino-check` source rewriting, independent statement-side export,
/// and canonical `krino.seal/0` sealing using a caller-owned [`JobLayer`].
#[allow(clippy::too_many_arguments)]
pub fn export_and_seal<C: JobClock>(
    layer: &mut JobLayer<HostBackend, C>,
    dispatch: &ExportDispatch,
    session: SessionId,
    versions: Versions,
    toolchain: &ToolchainPaths,
    options: &ExportOptions,
    request: &ExportRequest<'_>,
    cancel: &AtomicBool,
) -> Result<ExportOutcome, ExportRunError> {
    validate_module_name(request.module_name)?;
    validate_export_targets(request.targets)?;
    options
        .budget
        .validate()
        .map_err(|e| ExportRunError::InvalidRequest(format!("invalid job budget: {e}")))?;
    if request.source.contains(&b'\r') {
        return Err(ExportRunError::InvalidRequest(
            "source contains forbidden carriage-return byte (0x0D)".to_owned(),
        ));
    }
    if std::str::from_utf8(request.source).is_err() {
        return Err(ExportRunError::InvalidRequest(
            "source is not valid UTF-8".to_owned(),
        ));
    }
    let worker_meta = fs::symlink_metadata(&options.worker_bin).map_err(|e| {
        ExportRunError::ToolchainMissing(format!(
            "worker binary '{}': {e}",
            options.worker_bin.display()
        ))
    })?;
    if !worker_meta.file_type().is_file() {
        return Err(ExportRunError::ToolchainMissing(format!(
            "worker binary '{}' is not a regular file",
            options.worker_bin.display()
        )));
    }
    toolchain.verify_digests()?;

    // 1. Proof-side compile + export job.
    check_cancelled(cancel, ExportSide::Proof)?;
    let proof_job = run_worker_job(
        layer,
        dispatch,
        session,
        versions,
        options,
        ExportSide::Proof,
        request.source,
        "proof.ndjson",
        options.limits.max_total_bytes,
        |src, handoff| {
            build_worker_args(
                "compile-and-export",
                toolchain,
                true,
                request.module_name,
                src,
                handoff,
                "proof.ndjson",
                "--max-export-bytes",
                options.limits.max_total_bytes,
                options,
                request.targets,
            )
        },
        cancel,
    )?;
    let mut proof_cursor = proof_job.bytes.as_slice();
    let proof_validated =
        validate_export_stream(&mut proof_cursor, request.targets, options.limits).map_err(
            |error| ExportRunError::InvalidExport {
                side: ExportSide::Proof,
                error,
            },
        )?;

    // 2. Optional statement side: extract spans -> trusted rewrite -> independent clean Compile job.
    let mut statement_job_out: Option<(WorkerJobOutput, u64)> = None;
    let mut rewrite_spans = None;
    let mut statement_source = None;

    if request.statement_mode == StatementSideMode::RewriteToSorry {
        check_cancelled(cancel, ExportSide::SpanExtraction)?;
        let span_job = run_worker_job(
            layer,
            dispatch,
            session,
            versions,
            options,
            ExportSide::SpanExtraction,
            request.source,
            "spans.json",
            MAX_SPAN_REPORT_BYTES as u64,
            |src, handoff| {
                build_worker_args(
                    "extract-spans",
                    toolchain,
                    false,
                    request.module_name,
                    src,
                    handoff,
                    "spans.json",
                    "--max-report-bytes",
                    MAX_SPAN_REPORT_BYTES as u64,
                    options,
                    request.targets,
                )
            },
            cancel,
        )?;
        let spans =
            parse_and_verify_extracted_spans(&span_job.bytes, request.targets, request.source)?;
        validate_rewrite_spans(request.source, &spans).map_err(ExportRunError::RewriteFailed)?;
        let rewritten = rewrite_proof_spans_to_sorry(request.source, &spans)
            .map_err(ExportRunError::RewriteFailed)?;
        check_cancelled(cancel, ExportSide::Statement)?;

        let stmt_job = run_worker_job(
            layer,
            dispatch,
            session,
            versions,
            options,
            ExportSide::Statement,
            &rewritten,
            "statement.ndjson",
            options.limits.max_total_bytes,
            |src, handoff| {
                build_worker_args(
                    "compile-and-export",
                    toolchain,
                    true,
                    request.module_name,
                    src,
                    handoff,
                    "statement.ndjson",
                    "--max-export-bytes",
                    options.limits.max_total_bytes,
                    options,
                    request.targets,
                )
            },
            cancel,
        )?;
        let mut stmt_cursor = stmt_job.bytes.as_slice();
        let stmt_validated =
            validate_export_stream(&mut stmt_cursor, request.targets, options.limits).map_err(
                |error| ExportRunError::InvalidExport {
                    side: ExportSide::Statement,
                    error,
                },
            )?;
        statement_job_out = Some((stmt_job, stmt_validated.lines));
        rewrite_spans = Some(spans);
        statement_source = Some(rewritten);
    }

    // 3. Seal proof (and optional statement) into one canonical krino.seal/0 manifest.
    let final_side = if request.statement_mode == StatementSideMode::RewriteToSorry {
        ExportSide::Statement
    } else {
        ExportSide::Proof
    };
    check_cancelled(cancel, final_side)?;
    let stmt_pair = statement_job_out
        .as_ref()
        .map(|(j, _)| ("statement.ndjson", j.bytes.as_slice()));
    let bundle = seal_export_bundle(&SealBundleRequest {
        output_dir: request.output_dir,
        proof_filename: "proof.ndjson",
        proof_bytes: &proof_job.bytes,
        statement: stmt_pair,
        targets: request.targets,
        rewrite_spans: rewrite_spans.clone(),
        source_sha256: sha256(request.source),
        exporter_sha256: toolchain.expected_leanexport_sha256,
        compile_job_id: proof_job.job_id.get(),
        limits: options.limits,
    })
    .map_err(ExportRunError::SealFailed)?;

    Ok(ExportOutcome {
        bundle,
        proof: ExportSideOutput {
            filename: "proof.ndjson".to_owned(),
            bytes: proof_validated.bytes,
            lines: proof_validated.lines,
            sha256: proof_validated.sha256,
            compile_job_id: proof_job.job_id,
            host_record: proof_job.host_record,
        },
        statement: statement_job_out.map(|(job, lines)| ExportSideOutput {
            filename: "statement.ndjson".to_owned(),
            bytes: job.bytes.len() as u64,
            lines,
            sha256: sha256(&job.bytes),
            compile_job_id: job.job_id,
            host_record: job.host_record,
        }),
        rewrite_spans,
        statement_source,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use krino_job::{JobBudget, MemoryEnforcement, WorkerBudgetEnv};

    fn base_record() -> HostJobRecord {
        HostJobRecord::new(
            JobId::new(1).expect("non-zero job id"),
            MemoryEnforcement::UnenforcedNoCgroup {
                reason: "unit test".to_owned(),
            },
            WorkerBudgetEnv::from_budget(&JobBudget::new(1, 1024)).expect("budget env"),
        )
    }

    #[test]
    fn extract_bounded_diagnostics_reports_scratch_cleanup_failure_on_non_job_failed_errors() {
        // Confirmed teardown + clean scratch omits routine teardown note when include_routine=false.
        let mut clean = base_record();
        clean.teardown_scope = TeardownScope::ProcessTreeConfirmed;
        clean.scratch_cleanup = ScratchCleanup::Cleaned;
        clean.teardown_note = Some("routine fallback note".to_owned());
        let diag_clean = extract_bounded_diagnostics(Some(&clean), false);
        assert!(
            !diag_clean.contains("routine fallback note"),
            "routine note should stay omitted: {diag_clean:?}"
        );

        // Confirmed teardown + CleanupFailed attaches teardown_note even when include_routine=false.
        let mut failed_with_note = base_record();
        failed_with_note.teardown_scope = TeardownScope::ProcessTreeConfirmed;
        failed_with_note.scratch_cleanup = ScratchCleanup::CleanupFailed {
            path: "work-scratch-1".to_owned(),
            error: "permission denied".to_owned(),
        };
        failed_with_note.teardown_note =
            Some("scratch cleanup failed for 'work-scratch-1': permission denied".to_owned());
        let diag_failed = extract_bounded_diagnostics(Some(&failed_with_note), false);
        assert!(
            diag_failed.contains("teardown: scratch cleanup failed for 'work-scratch-1'"),
            "expected cleanup failure note in {diag_failed:?}"
        );
        assert_eq!(
            diag_failed.matches("scratch cleanup failed").count(),
            1,
            "existing cleanup failure note must not be duplicated: {diag_failed:?}"
        );

        // Defensive fallback: CleanupFailed with teardown_note == None still reports path & error.
        let mut failed_no_note = base_record();
        failed_no_note.teardown_scope = TeardownScope::ProcessTreeConfirmed;
        failed_no_note.scratch_cleanup = ScratchCleanup::CleanupFailed {
            path: "work-scratch-2".to_owned(),
            error: "device busy".to_owned(),
        };
        failed_no_note.teardown_note = None;
        let diag_fallback = extract_bounded_diagnostics(Some(&failed_no_note), false);
        assert!(
            diag_fallback
                .contains("teardown: scratch cleanup failed for 'work-scratch-2': device busy"),
            "expected fallback cleanup failure detail in {diag_fallback:?}"
        );

        // When teardown_note carries unrelated text (e.g. spawn failure), CleanupFailed still
        // appends the cleanup path and error without dropping the original note.
        let mut failed_other_note = base_record();
        failed_other_note.teardown_scope = TeardownScope::ProcessTreeConfirmed;
        failed_other_note.scratch_cleanup = ScratchCleanup::CleanupFailed {
            path: "work-scratch-3".to_owned(),
            error: "read-only fs".to_owned(),
        };
        failed_other_note.teardown_note = Some("worker spawn failed: ENOENT".to_owned());
        let diag_both = extract_bounded_diagnostics(Some(&failed_other_note), false);
        assert!(
            diag_both.contains("teardown: worker spawn failed: ENOENT"),
            "original teardown note missing in {diag_both:?}"
        );
        assert!(
            diag_both
                .contains("teardown: scratch cleanup failed for 'work-scratch-3': read-only fs"),
            "appended cleanup failure missing in {diag_both:?}"
        );
        assert_eq!(
            diag_both.matches("scratch cleanup failed").count(),
            1,
            "expected single cleanup failure note in {diag_both:?}"
        );
    }
}
