//! Per-unit elaboration progress tracking, bounded active-range coalescing,
//! and fail-closed handling for fatal errors, terminal commands, and crashes.
//!
//! `UnitElabState::Elaborated` means ONLY that interactive frontend elaboration
//! finished for that unit at its current [`VersionStamp`]. It is never a
//! proof-checking verdict and never claims that a proof is valid.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::fmt;

use crate::json::{JsonValue, MAX_JSON_DEPTH, truncate_for_error};
use crate::lsp::{
    FileProgressKind, FileProgressNotification, LSP_ERROR_WORKER_CRASHED, LSP_ERROR_WORKER_EXITED,
    LspError, PublishDiagnosticsNotification, parse_document_symbol_spans,
};
use crate::position::{ByteRange, PositionError};
use crate::problem::{
    AssembledModule, AttributedDiagnostic, AttributedDiagnosticsBatch, DiagnosticBucket,
    DiagnosticOwner, attribute_diagnostics,
};
use crate::segment::UnitId;
use crate::session::SettledSourceResponse;
use crate::version::{
    ContextVersion, DepDigest, FilterDecision, LspVersionEntry, SourceVersion, VersionError,
    VersionFilter, VersionStamp, Versioned,
};

/// Frozen upper bound on active (or fatal) progress intervals retained per unit (`256`).
///
/// When Lean reports more than `256` non-overlapping intervals within one unit,
/// adjacent intervals with the smallest gap are coalesced so the union covers
/// every active byte without exceeding the cap.
pub const MAX_ACTIVE_PROGRESS_RANGES: usize = 256;

/// Typed reason why a unit could not reach [`UnitElabState::Elaborated`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum UnitFailureReason {
    ImportOrHeaderFatal {
        detail: String,
    },
    FatalProgressRange,
    TruncatedByTerminalCommand {
        source_unit: UnitId,
        command: &'static str,
    },
    SwallowedByPriorUnit {
        source_unit: UnitId,
        reason: &'static str,
    },
    UnterminatedBlockComment,
    WorkerCrashed {
        detail: String,
    },
    RequestFailed {
        code: Option<i64>,
        detail: String,
    },
    DecodeOrAttributionFailed {
        detail: String,
    },
    OutputLimitExceeded {
        method: String,
    },
}

/// Interactive frontend elaboration state for a single proof unit.
///
/// `Elaborated` indicates only that Lean's frontend finished elaborating the
/// unit for the active version; it is NOT a checking or proof verdict.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum UnitElabState {
    Pending,
    Processing,
    Elaborated,
    Failed(UnitFailureReason),
}

/// Bounded sorted list of non-overlapping unit-local byte ranges (`<= 256`).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ActiveProgressRanges {
    ranges: Vec<ByteRange>,
    coalesced_count: usize,
}

impl ActiveProgressRanges {
    pub fn empty() -> Self {
        Self::default()
    }

    /// Normalizes and coalesces `raw` ranges to satisfy `ranges.len() <= MAX_ACTIVE_PROGRESS_RANGES`.
    pub fn from_raw(mut raw: Vec<ByteRange>) -> Self {
        if raw.is_empty() {
            return Self::empty();
        }
        raw.sort_by_key(|r| (r.start(), r.end()));
        let mut merged: Vec<ByteRange> = Vec::with_capacity(raw.len());
        for r in raw {
            if let Some(last) = merged.last_mut()
                && r.start() <= last.end()
            {
                let end = last.end().max(r.end());
                *last = ByteRange::new(last.start(), end).expect("sorted range invariant");
                continue;
            }
            merged.push(r);
        }

        let mut coalesced_count = 0usize;
        if merged.len() > MAX_ACTIVE_PROGRESS_RANGES * 2 {
            let group_size = merged.len().div_ceil(MAX_ACTIVE_PROGRESS_RANGES * 2);
            let mut reduced = Vec::with_capacity(merged.len().div_ceil(group_size));
            for chunk in merged.chunks(group_size) {
                let first = chunk.first().expect("non-empty chunk");
                let last = chunk.last().expect("non-empty chunk");
                reduced.push(ByteRange::new(first.start(), last.end()).expect("sorted chunk"));
                coalesced_count += chunk.len() - 1;
            }
            merged = reduced;
        }

        while merged.len() > MAX_ACTIVE_PROGRESS_RANGES {
            let mut best_idx = 0usize;
            let mut best_gap = usize::MAX;
            for i in 0..merged.len() - 1 {
                let gap = merged[i + 1].start().saturating_sub(merged[i].end());
                if gap < best_gap {
                    best_gap = gap;
                    best_idx = i;
                }
            }
            let combined = ByteRange::new(merged[best_idx].start(), merged[best_idx + 1].end())
                .expect("sorted adjacent ranges");
            merged[best_idx] = combined;
            merged.remove(best_idx + 1);
            coalesced_count += 1;
        }

        Self {
            ranges: merged,
            coalesced_count,
        }
    }

    pub fn ranges(&self) -> &[ByteRange] {
        &self.ranges
    }

    pub const fn coalesced_count(&self) -> usize {
        self.coalesced_count
    }

    pub fn is_empty(&self) -> bool {
        self.ranges.is_empty()
    }

    pub fn len(&self) -> usize {
        self.ranges.len()
    }
}

/// Per-unit elaboration progress payload (always returned wrapped in [`Versioned`]).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UnitProgress {
    state: UnitElabState,
    active_ranges: ActiveProgressRanges,
    fatal_ranges: ActiveProgressRanges,
    diagnostics_complete: bool,
}

impl UnitProgress {
    pub fn state(&self) -> &UnitElabState {
        &self.state
    }

    pub fn active_ranges(&self) -> &ActiveProgressRanges {
        &self.active_ranges
    }

    pub fn fatal_ranges(&self) -> &ActiveProgressRanges {
        &self.fatal_ranges
    }

    /// True only when current-version `$/lean/fileProgress` has cleared,
    /// current-version `textDocument/waitForDiagnostics` has returned without
    /// error, current-version `textDocument/documentSymbol` sentinel
    /// verification has passed, the unit did not fail, and neither this unit's
    /// bucket nor `Header`/`CrossBoundary` was truncated at
    /// [`crate::lsp::MAX_DIAGNOSTICS_PER_UNIT`].
    pub const fn diagnostics_complete(&self) -> bool {
        self.diagnostics_complete
    }
}

/// Problem-wide attributed diagnostics batch permanently paired with its
/// [`LspVersionEntry`].
///
/// Use [`ProblemProgressTracker::latest_diagnostics`] to retrieve `Header` and
/// `CrossBoundary` diagnostics that do not belong to a single unit while
/// preserving version binding.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct VersionedDiagnosticsBatch<'a> {
    version: &'a LspVersionEntry,
    batch: &'a AttributedDiagnosticsBatch,
}

impl<'a> VersionedDiagnosticsBatch<'a> {
    pub const fn version(&self) -> &'a LspVersionEntry {
        self.version
    }

    pub const fn batch(&self) -> &'a AttributedDiagnosticsBatch {
        self.batch
    }
}

/// Typed errors returned by [`ProblemProgressTracker`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ProgressError {
    Version(VersionError),
    Position(PositionError),
    Lsp(LspError),
    UnitSetMismatch,
}

impl fmt::Display for ProgressError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Version(e) => write!(f, "progress version error: {e}"),
            Self::Position(e) => write!(f, "progress position error: {e}"),
            Self::Lsp(e) => write!(f, "progress LSP decode error: {e}"),
            Self::UnitSetMismatch => {
                f.write_str("assembled module unit IDs do not match unit_sources map")
            }
        }
    }
}

impl std::error::Error for ProgressError {}

impl From<VersionError> for ProgressError {
    fn from(err: VersionError) -> Self {
        Self::Version(err)
    }
}

impl From<PositionError> for ProgressError {
    fn from(err: PositionError) -> Self {
        Self::Position(err)
    }
}

impl From<LspError> for ProgressError {
    fn from(err: LspError) -> Self {
        Self::Lsp(err)
    }
}

#[derive(Clone, Debug)]
struct UnitTrackState {
    stamp: VersionStamp,
    active_ranges: ActiveProgressRanges,
    fatal_ranges: ActiveProgressRanges,
    ever_processed: bool,
    state: UnitElabState,
    diagnostics_complete: bool,
}

#[derive(Clone, Debug, Default)]
struct DiagnosticFailureSignals {
    header_fatal: Option<String>,
    unterminated_comment_unit: Option<usize>,
    earliest_cutoff: Option<(usize, UnitFailureReason)>,
}

#[derive(Clone, Debug)]
struct ActiveVersionState {
    version_entry: LspVersionEntry,
    assembled: AssembledModule,
    unit_order: Vec<UnitId>,
    units: BTreeMap<UnitId, UnitTrackState>,
    progress_cleared: bool,
    wait_for_diagnostics_received: bool,
    document_symbols_received: bool,
    fatal_header_progress: Option<String>,
    missing_separator_cutoff: Option<(usize, UnitFailureReason)>,
    worker_crashed: Option<String>,
    request_failed: Option<(Option<i64>, String)>,
    decode_error: Option<String>,
    output_overflowed: Option<String>,
    diag_signals: DiagnosticFailureSignals,
    latest_diagnostics: Option<AttributedDiagnosticsBatch>,
}

/// Stateful per-unit elaboration progress tracker gated by [`VersionFilter`].
///
/// Enforces that:
/// - `$/lean/fileProgress` clearing (`processing == []`), current-version
///   `textDocument/waitForDiagnostics` completing without a server JSON-RPC
///   error, AND current-version `textDocument/documentSymbol` verifying
///   `_krino_hdr` and every `_krino_sep` boundary must ALL arrive (in any
///   order) before any non-failed unit reaches `Elaborated`.
/// - Stale notifications or stale `waitForDiagnostics` / `documentSymbol`
///   responses never mark the current version `Elaborated`.
/// - Header/import fatal errors, fatal progress ranges, worker crashes,
///   output-limit overflows, `#exit` / mid-file `import` truncation, and
///   unclosed `/-` or string literals mark affected/subsequent units `Failed`
///   rather than `Elaborated`.
#[derive(Clone, Debug, Default)]
pub struct ProblemProgressTracker {
    filter: VersionFilter,
    active: Option<ActiveVersionState>,
}

impl ProblemProgressTracker {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn filter(&self) -> &VersionFilter {
        &self.filter
    }

    pub fn filter_mut(&mut self) -> &mut VersionFilter {
        &mut self.filter
    }

    /// Returns true once current-version `$/lean/fileProgress` has cleared (`[]`).
    pub fn is_progress_cleared(&self) -> bool {
        self.active.as_ref().is_some_and(|a| a.progress_cleared)
    }

    /// Starts tracking a newly edited virtual-module version.
    pub fn begin_version(
        &mut self,
        lsp_version: i64,
        context: ContextVersion,
        deps: DepDigest,
        assembled: AssembledModule,
        unit_sources: BTreeMap<UnitId, SourceVersion>,
    ) -> Result<(), ProgressError> {
        let unit_order: Vec<UnitId> = assembled
            .unit_bounds()
            .iter()
            .map(|b| b.id.clone())
            .collect();
        if unit_order.len() != unit_sources.len()
            || !unit_order.iter().all(|id| unit_sources.contains_key(id))
        {
            return Err(ProgressError::UnitSetMismatch);
        }
        let version_entry = self
            .filter
            .record_edit(lsp_version, context, deps, unit_sources.clone())?
            .clone();

        let mut units = BTreeMap::new();
        for id in &unit_order {
            let src = unit_sources[id];
            units.insert(
                id.clone(),
                UnitTrackState {
                    stamp: VersionStamp::new(id.clone(), src, context, deps),
                    active_ranges: ActiveProgressRanges::empty(),
                    fatal_ranges: ActiveProgressRanges::empty(),
                    ever_processed: false,
                    state: UnitElabState::Pending,
                    diagnostics_complete: false,
                },
            );
        }

        self.active = Some(ActiveVersionState {
            version_entry,
            assembled,
            unit_order,
            units,
            progress_cleared: false,
            wait_for_diagnostics_received: false,
            document_symbols_received: false,
            fatal_header_progress: None,
            missing_separator_cutoff: None,
            worker_crashed: None,
            request_failed: None,
            decode_error: None,
            output_overflowed: None,
            diag_signals: DiagnosticFailureSignals::default(),
            latest_diagnostics: None,
        });
        Ok(())
    }

    /// Applies an inbound `$/lean/fileProgress` notification through Layer-2 filtering.
    pub fn on_file_progress(
        &mut self,
        notif: &FileProgressNotification,
    ) -> Result<FilterDecision, ProgressError> {
        let decision = self.filter.check_notification_version(notif.version)?;
        if decision != FilterDecision::Admit {
            return Ok(decision);
        }
        let Some(active) = self.active.as_mut() else {
            return Ok(decision);
        };
        if active.worker_crashed.is_some()
            || active.output_overflowed.is_some()
            || active.decode_error.is_some()
        {
            return Ok(decision);
        }

        let mut per_unit_active: BTreeMap<UnitId, Vec<ByteRange>> = BTreeMap::new();
        let mut per_unit_fatal: BTreeMap<UnitId, Vec<ByteRange>> = BTreeMap::new();
        let hdr_end = active.assembled.header_sentinel_range().end();

        if notif.processing.is_empty() {
            active.progress_cleared = true;
        } else {
            active.progress_cleared = false;
            for item in &notif.processing {
                let vr = active
                    .assembled
                    .index()
                    .source()
                    .lsp_range_to_utf8_lenient(item.range)
                    .value;
                if item.kind == FileProgressKind::FatalError && vr.start() < hdr_end {
                    active.fatal_header_progress =
                        Some("fatal elaboration progress range in problem header".to_owned());
                }
                let mut matched_unit = false;
                for bound in active.assembled.unit_bounds() {
                    if let Some(local) = intersect_to_unit_local(vr, bound.unit_virtual_range) {
                        matched_unit = true;
                        match item.kind {
                            FileProgressKind::Processing => {
                                per_unit_active
                                    .entry(bound.id.clone())
                                    .or_default()
                                    .push(local);
                            }
                            FileProgressKind::FatalError => {
                                per_unit_fatal
                                    .entry(bound.id.clone())
                                    .or_default()
                                    .push(local);
                            }
                        }
                    }
                }
                if !matched_unit
                    && item.kind == FileProgressKind::FatalError
                    && vr.start() >= hdr_end
                    && let Ok(DiagnosticOwner::Unit { range, .. }) =
                        active.assembled.attribute_virtual_range(vr)
                {
                    per_unit_fatal
                        .entry(range.unit)
                        .or_default()
                        .push(range.range);
                }
            }
        }

        for id in &active.unit_order {
            if let Some(u) = active.units.get_mut(id) {
                u.active_ranges =
                    ActiveProgressRanges::from_raw(per_unit_active.remove(id).unwrap_or_default());
                if !u.active_ranges.is_empty() {
                    u.ever_processed = true;
                }
                if let Some(fatal_vec) = per_unit_fatal.remove(id) {
                    let mut combined = u.fatal_ranges.ranges().to_vec();
                    combined.extend(fatal_vec);
                    u.fatal_ranges = ActiveProgressRanges::from_raw(combined);
                }
            }
        }
        recompute_states(active);
        Ok(decision)
    }

    /// Applies an inbound `textDocument/publishDiagnostics` notification through Layer-2 filtering.
    ///
    /// Failure signals (`ImportOrHeaderFatal`, `#exit`, mid-file `import`,
    /// unterminated string/comment) are scanned across the full pre-truncation
    /// notification so errors beyond [`crate::lsp::MAX_DIAGNOSTICS_PER_UNIT`]
    /// are never missed. Any attribution error latches the version failed so it
    /// can never reach `Elaborated`.
    pub fn on_diagnostics(
        &mut self,
        notif: &PublishDiagnosticsNotification,
    ) -> Result<FilterDecision, ProgressError> {
        let decision = self.filter.check_notification_version(notif.version)?;
        if decision != FilterDecision::Admit {
            return Ok(decision);
        }
        let Some(active) = self.active.as_mut() else {
            return Ok(decision);
        };
        if active.worker_crashed.is_some()
            || active.output_overflowed.is_some()
            || active.decode_error.is_some()
        {
            return Ok(decision);
        }
        let batch = match attribute_diagnostics(&active.assembled, notif) {
            Ok(b) => b,
            Err(err) => {
                active.decode_error = Some(err.to_string());
                recompute_states(active);
                return Err(ProgressError::Position(err));
            }
        };
        let signals =
            match scan_diagnostic_failure_signals(&active.assembled, &active.unit_order, notif) {
                Ok(s) => s,
                Err(err) => {
                    active.decode_error = Some(err.to_string());
                    recompute_states(active);
                    return Err(ProgressError::Position(err));
                }
            };
        active.diag_signals = signals;
        active.latest_diagnostics = Some(batch);
        recompute_states(active);
        Ok(decision)
    }

    /// Applies a `textDocument/waitForDiagnostics` reply bound to the
    /// `(issued_lsp_version, issued_generation)` captured at send time.
    pub fn on_wait_for_diagnostics(
        &mut self,
        issued_lsp_version: i64,
        issued_generation: u64,
    ) -> Result<FilterDecision, ProgressError> {
        let decision = self
            .filter
            .check_response_version(issued_lsp_version, issued_generation)?;
        if decision != FilterDecision::Admit {
            return Ok(decision);
        }
        let Some(active) = self.active.as_mut() else {
            return Ok(decision);
        };
        if active.worker_crashed.is_some()
            || active.output_overflowed.is_some()
            || active.decode_error.is_some()
        {
            return Ok(decision);
        }
        active.wait_for_diagnostics_received = true;
        recompute_states(active);
        Ok(decision)
    }

    /// Applies a settled `textDocument/waitForDiagnostics` worker response:
    /// `workerExited` (`-32901`) and `workerCrashed` (`-32902`) errors clear
    /// `LspVersionMap` (retaining the restart floor) and fail incomplete units
    /// with `WorkerCrashed`; other server JSON-RPC error codes fail incomplete
    /// units with `RequestFailed` without clearing `LspVersionMap`.
    pub fn on_wait_for_diagnostics_settled(
        &mut self,
        settled: &SettledSourceResponse,
        issued_lsp_version: i64,
        issued_generation: u64,
    ) -> Result<FilterDecision, ProgressError> {
        if let Some(err_val) = settled.server_rpc_error() {
            return self.handle_server_rpc_error(err_val, issued_lsp_version, issued_generation);
        }
        if settled.is_completed_ok() {
            return self.on_wait_for_diagnostics(issued_lsp_version, issued_generation);
        }
        let decision = self
            .filter
            .check_response_version(issued_lsp_version, issued_generation)?;
        Ok(decision)
    }

    /// Verifies assembled header and unit separator symbols (`_krino_hdr` and
    /// each `_krino_sep`) recursively in a `textDocument/documentSymbol` result
    /// so units silently swallowed with zero diagnostics (such as unclosed
    /// `/- ... -/` or `" ... "` spanning a separator) fail closed rather than
    /// reaching `Elaborated`. Any decode error latches the version failed.
    pub fn on_document_symbols(
        &mut self,
        issued_lsp_version: i64,
        issued_generation: u64,
        result: &JsonValue,
    ) -> Result<FilterDecision, ProgressError> {
        let decision = self
            .filter
            .check_response_version(issued_lsp_version, issued_generation)?;
        if decision != FilterDecision::Admit {
            return Ok(decision);
        }
        let Some(active) = self.active.as_mut() else {
            return Ok(decision);
        };
        if active.worker_crashed.is_some()
            || active.output_overflowed.is_some()
            || active.decode_error.is_some()
        {
            return Ok(decision);
        }
        let spans = match parse_document_symbol_spans(result, MAX_JSON_DEPTH) {
            Ok(s) => s,
            Err(err) => {
                active.decode_error = Some(err.to_string());
                recompute_states(active);
                return Err(ProgressError::Lsp(err));
            }
        };
        let virtual_spans: Vec<(String, ByteRange)> = spans
            .into_iter()
            .map(|(name, r)| {
                let vr = active
                    .assembled
                    .index()
                    .source()
                    .lsp_range_to_utf8_lenient(r)
                    .value;
                (name, vr)
            })
            .collect();

        let hdr_range = active.assembled.header_sentinel_range();
        let has_hdr = virtual_spans
            .iter()
            .any(|(name, vr)| name == "_krino_hdr" && range_contained_in(*vr, hdr_range));
        let mut cutoff = if !has_hdr {
            Some((
                0usize,
                UnitFailureReason::ImportOrHeaderFatal {
                    detail: "header sentinel symbol missing from document symbols".to_owned(),
                },
            ))
        } else {
            None
        };

        if cutoff.is_none() {
            let bounds = active.assembled.unit_bounds();
            for k in 1..bounds.len() {
                let sep_start = bounds[k - 1].unit_virtual_range.end();
                let sep_end = bounds[k].unit_virtual_range.start();
                let Ok(sep_range) = ByteRange::new(sep_start, sep_end) else {
                    continue;
                };
                let has_sep = virtual_spans
                    .iter()
                    .any(|(name, vr)| name == "_krino_sep" && range_contained_in(*vr, sep_range));
                if !has_sep {
                    cutoff = Some((
                        k - 1,
                        UnitFailureReason::SwallowedByPriorUnit {
                            source_unit: active.unit_order[k - 1].clone(),
                            reason: "unit separator symbol missing from document symbols",
                        },
                    ));
                    break;
                }
            }
        }

        active.document_symbols_received = true;
        active.missing_separator_cutoff = cutoff;
        recompute_states(active);
        Ok(decision)
    }

    /// Applies a settled `textDocument/documentSymbol` worker response:
    /// `workerExited` (`-32901`) and `workerCrashed` (`-32902`) errors clear
    /// `LspVersionMap` and fail incomplete units with `WorkerCrashed`; other
    /// JSON-RPC error codes fail incomplete units with `RequestFailed` without
    /// clearing `LspVersionMap`; missing `result` latches `DecodeOrAttributionFailed`.
    pub fn on_document_symbols_settled(
        &mut self,
        settled: &SettledSourceResponse,
        issued_lsp_version: i64,
        issued_generation: u64,
    ) -> Result<FilterDecision, ProgressError> {
        if let Some(err_val) = settled.server_rpc_error() {
            return self.handle_server_rpc_error(err_val, issued_lsp_version, issued_generation);
        }
        if settled.is_completed_ok() {
            let Some(result) = settled.body.as_ref().and_then(|b| b.get("result")) else {
                let decision = self
                    .filter
                    .check_response_version(issued_lsp_version, issued_generation)?;
                if decision == FilterDecision::Admit {
                    if let Some(active) = self.active.as_mut() {
                        active.decode_error =
                            Some("documentSymbol response missing result".to_owned());
                        recompute_states(active);
                    }
                    return Err(ProgressError::Lsp(LspError::Protocol(
                        "documentSymbol response missing result".into(),
                    )));
                }
                return Ok(decision);
            };
            return self.on_document_symbols(issued_lsp_version, issued_generation, result);
        }
        let decision = self
            .filter
            .check_response_version(issued_lsp_version, issued_generation)?;
        Ok(decision)
    }

    fn handle_server_rpc_error(
        &mut self,
        err_val: &JsonValue,
        issued_lsp_version: i64,
        issued_generation: u64,
    ) -> Result<FilterDecision, ProgressError> {
        let decision = self
            .filter
            .check_response_version(issued_lsp_version, issued_generation)?;
        if decision != FilterDecision::Admit {
            return Ok(decision);
        }
        let code = err_val.get("code").and_then(JsonValue::as_i64);
        let preview = truncate_for_error(&err_val.to_json_string());
        if matches!(
            code,
            Some(LSP_ERROR_WORKER_EXITED | LSP_ERROR_WORKER_CRASHED)
        ) {
            self.on_worker_crashed(format!("server JSON-RPC worker crash: {preview}"));
        } else if let Some(active) = self.active.as_mut() {
            active.request_failed = Some((code, format!("server JSON-RPC error: {preview}")));
            recompute_states(active);
        }
        Ok(decision)
    }

    /// Marks the active session crashed and clears `LspVersionMap` for restart.
    ///
    /// Any unit that had not already finished elaboration transitions to
    /// `Failed(WorkerCrashed)` and can never be reported as `Elaborated`.
    pub fn on_worker_crashed(&mut self, detail: impl Into<String>) {
        let detail = detail.into();
        self.filter.reset_for_restart();
        if let Some(active) = self.active.as_mut() {
            active.worker_crashed = Some(detail);
            recompute_states(active);
        }
    }

    /// Marks the active version failed after an untrusted server output-limit
    /// overflow (such as `MAX_JSON_NODES`, `MAX_LSP_FRAME_BYTES`, or a
    /// notification exceeding `MAX_NOTIFICATION_FILE_BYTES`).
    ///
    /// When `version` is `Some(v)`, stale overflows from older versions are
    /// dropped via Layer-2 filtering without failing the active version; when
    /// `version` is `None` (unparseable frame overflow), the active version
    /// fails closed conservatively.
    pub fn on_output_overflow(
        &mut self,
        method: impl Into<String>,
        version: Option<i64>,
    ) -> Result<FilterDecision, ProgressError> {
        if let Some(ver) = version {
            let decision = self.filter.check_notification_version(Some(ver))?;
            if decision != FilterDecision::Admit {
                return Ok(decision);
            }
        }
        let method = method.into();
        if let Some(active) = self.active.as_mut() {
            active.output_overflowed = Some(method);
            recompute_states(active);
        }
        Ok(FilterDecision::Admit)
    }

    pub fn unit_progress(&self, unit: &UnitId) -> Option<Versioned<UnitProgress>> {
        let active = self.active.as_ref()?;
        let u = active.units.get(unit)?;
        Some(Versioned::new(
            u.stamp.clone(),
            UnitProgress {
                state: u.state.clone(),
                active_ranges: u.active_ranges.clone(),
                fatal_ranges: u.fatal_ranges.clone(),
                diagnostics_complete: u.diagnostics_complete,
            },
        ))
    }

    pub fn all_unit_progress(&self) -> Vec<Versioned<UnitProgress>> {
        let Some(active) = self.active.as_ref() else {
            return Vec::new();
        };
        active
            .unit_order
            .iter()
            .filter_map(|id| self.unit_progress(id))
            .collect()
    }

    /// Returns attributed diagnostics for `unit` wrapped in its mandatory [`VersionStamp`].
    pub fn unit_diagnostics(&self, unit: &UnitId) -> Option<Versioned<Vec<AttributedDiagnostic>>> {
        let active = self.active.as_ref()?;
        let u = active.units.get(unit)?;
        let mut items = Vec::new();
        if let Some(batch) = &active.latest_diagnostics {
            for diag in &batch.diagnostics {
                if matches!(&diag.owner, DiagnosticOwner::Unit { range, .. } if range.unit == *unit)
                {
                    items.push(diag.clone());
                }
            }
        }
        Some(Versioned::new(u.stamp.clone(), items))
    }

    /// Returns the problem-wide attributed diagnostics batch (including `Header`
    /// and `CrossBoundary` diagnostics not scoped to a single unit) permanently
    /// paired with its [`LspVersionEntry`].
    pub fn latest_diagnostics(&self) -> Option<VersionedDiagnosticsBatch<'_>> {
        let active = self.active.as_ref()?;
        let batch = active.latest_diagnostics.as_ref()?;
        Some(VersionedDiagnosticsBatch {
            version: &active.version_entry,
            batch,
        })
    }
}

fn scan_diagnostic_failure_signals(
    assembled: &AssembledModule,
    unit_order: &[UnitId],
    notif: &PublishDiagnosticsNotification,
) -> Result<DiagnosticFailureSignals, PositionError> {
    let mut signals = DiagnosticFailureSignals::default();
    let unit_index = |uid: &UnitId| unit_order.iter().position(|id| id == uid);

    for raw in &notif.diagnostics {
        let target_range = raw.full_range.unwrap_or(raw.range);
        let utf8 = assembled
            .index()
            .source()
            .lsp_range_to_utf8_lenient(target_range);
        let owner = assembled.attribute_virtual_range(utf8.value)?;
        let sev = raw.severity;
        let msg = raw.message.as_str();

        if matches!(owner, DiagnosticOwner::Header { .. })
            && (sev == Some(1)
                || (sev == Some(2) && msg.contains("using 'exit' to interrupt Lean")))
        {
            if signals.header_fatal.is_none() {
                signals.header_fatal = Some(msg.to_owned());
            }
            continue;
        }

        if sev == Some(1) && msg.contains("unterminated comment") {
            let idx = match &owner {
                DiagnosticOwner::Header { .. } => 0,
                DiagnosticOwner::Unit { range, .. } => {
                    unit_index(&range.unit).unwrap_or_else(|| unit_order.len().saturating_sub(1))
                }
                DiagnosticOwner::CrossBoundary { touched_units, .. } => touched_units
                    .first()
                    .and_then(|r| unit_index(&r.unit))
                    .unwrap_or(0),
            };
            signals.unterminated_comment_unit = Some(
                signals
                    .unterminated_comment_unit
                    .map_or(idx, |cur| cur.min(idx)),
            );
            continue;
        }

        let unit_id = match &owner {
            DiagnosticOwner::Unit { range, .. } => Some(&range.unit),
            DiagnosticOwner::CrossBoundary { touched_units, .. } => {
                touched_units.first().map(|r| &r.unit)
            }
            DiagnosticOwner::Header { .. } => None,
        };
        let Some(uid) = unit_id else { continue };
        let Some(idx) = unit_index(uid) else { continue };

        let reason = if sev == Some(1)
            && (msg.contains("unterminated string") || msg.contains("unterminated raw string"))
        {
            Some(UnitFailureReason::SwallowedByPriorUnit {
                source_unit: uid.clone(),
                reason: "unterminated string literal",
            })
        } else if sev == Some(1) && msg.contains("invalid 'import' command") {
            Some(UnitFailureReason::TruncatedByTerminalCommand {
                source_unit: uid.clone(),
                command: "import",
            })
        } else if sev == Some(2) && msg.contains("using 'exit' to interrupt Lean") {
            Some(UnitFailureReason::TruncatedByTerminalCommand {
                source_unit: uid.clone(),
                command: "#exit",
            })
        } else {
            None
        };

        if let Some(r) = reason {
            let replace = match &signals.earliest_cutoff {
                Some((cur_idx, _)) => idx < *cur_idx,
                None => true,
            };
            if replace {
                signals.earliest_cutoff = Some((idx, r));
            }
        }
    }

    Ok(signals)
}

fn range_contained_in(inner: ByteRange, outer: ByteRange) -> bool {
    inner.start() >= outer.start() && inner.end() <= outer.end()
}

fn intersect_to_unit_local(vr: ByteRange, unit_vr: ByteRange) -> Option<ByteRange> {
    if vr.is_empty() {
        if vr.start() >= unit_vr.start() && vr.start() <= unit_vr.end() {
            return Some(ByteRange::point(vr.start() - unit_vr.start()));
        }
        return None;
    }
    if unit_vr.is_empty() {
        if vr.start() <= unit_vr.start() && unit_vr.start() < vr.end() {
            return Some(ByteRange::point(0));
        }
        return None;
    }
    let start = vr.start().max(unit_vr.start());
    let end = vr.end().min(unit_vr.end());
    if start < end {
        ByteRange::new(start - unit_vr.start(), end - unit_vr.start()).ok()
    } else {
        None
    }
}

fn recompute_states(active: &mut ActiveVersionState) {
    if let Some(detail) = &active.worker_crashed {
        for id in &active.unit_order {
            if let Some(u) = active.units.get_mut(id) {
                u.active_ranges = ActiveProgressRanges::empty();
                u.diagnostics_complete = false;
                if !matches!(u.state, UnitElabState::Elaborated) {
                    u.state = UnitElabState::Failed(UnitFailureReason::WorkerCrashed {
                        detail: detail.clone(),
                    });
                }
            }
        }
        return;
    }

    if let Some(method) = &active.output_overflowed {
        for id in &active.unit_order {
            if let Some(u) = active.units.get_mut(id) {
                u.active_ranges = ActiveProgressRanges::empty();
                u.diagnostics_complete = false;
                u.state = UnitElabState::Failed(UnitFailureReason::OutputLimitExceeded {
                    method: method.clone(),
                });
            }
        }
        return;
    }

    if let Some(detail) = &active.decode_error {
        for id in &active.unit_order {
            if let Some(u) = active.units.get_mut(id) {
                u.active_ranges = ActiveProgressRanges::empty();
                u.diagnostics_complete = false;
                u.state = UnitElabState::Failed(UnitFailureReason::DecodeOrAttributionFailed {
                    detail: detail.clone(),
                });
            }
        }
        return;
    }

    if let Some((code, detail)) = &active.request_failed {
        for id in &active.unit_order {
            if let Some(u) = active.units.get_mut(id) {
                u.active_ranges = ActiveProgressRanges::empty();
                u.diagnostics_complete = false;
                if !matches!(u.state, UnitElabState::Elaborated) {
                    u.state = UnitElabState::Failed(UnitFailureReason::RequestFailed {
                        code: *code,
                        detail: detail.clone(),
                    });
                }
            }
        }
        return;
    }

    let header_fatal = active
        .fatal_header_progress
        .clone()
        .or_else(|| active.diag_signals.header_fatal.clone());

    if let Some(detail) = header_fatal {
        for id in &active.unit_order {
            if let Some(u) = active.units.get_mut(id) {
                u.diagnostics_complete = false;
                u.state = UnitElabState::Failed(UnitFailureReason::ImportOrHeaderFatal {
                    detail: detail.clone(),
                });
            }
        }
        return;
    }

    let mut earliest_cutoff = active.diag_signals.earliest_cutoff.clone();

    if let Some((sep_idx, sep_reason)) = &active.missing_separator_cutoff {
        let effective_reason = if active.diag_signals.unterminated_comment_unit.is_some()
            && !matches!(sep_reason, UnitFailureReason::ImportOrHeaderFatal { .. })
        {
            UnitFailureReason::UnterminatedBlockComment
        } else {
            sep_reason.clone()
        };
        let replace = match &earliest_cutoff {
            Some((cur_idx, _)) => *sep_idx < *cur_idx,
            None => true,
        };
        if replace {
            earliest_cutoff = Some((*sep_idx, effective_reason));
        }
    }

    if let Some(comment_idx) = active.diag_signals.unterminated_comment_unit {
        let cutoff_idx = if !active.document_symbols_received {
            0
        } else if active.missing_separator_cutoff.is_some() {
            // Boundary already localized by missing_separator_cutoff above.
            usize::MAX
        } else {
            comment_idx
        };
        if cutoff_idx != usize::MAX {
            let replace = match &earliest_cutoff {
                Some((cur_idx, _)) => cutoff_idx < *cur_idx,
                None => true,
            };
            if replace {
                earliest_cutoff = Some((cutoff_idx, UnitFailureReason::UnterminatedBlockComment));
            }
        }
    }

    let global_truncated = active.latest_diagnostics.as_ref().is_some_and(|b| {
        b.truncated_buckets.contains_key(&DiagnosticBucket::Header)
            || b.truncated_buckets
                .contains_key(&DiagnosticBucket::CrossBoundary)
    });

    let all_done = active.progress_cleared
        && active.wait_for_diagnostics_received
        && active.document_symbols_received;
    for (idx, id) in active.unit_order.iter().enumerate() {
        let Some(u) = active.units.get_mut(id) else {
            continue;
        };
        if let Some((cutoff_idx, reason)) = &earliest_cutoff
            && idx >= *cutoff_idx
        {
            u.diagnostics_complete = false;
            u.state = UnitElabState::Failed(reason.clone());
            continue;
        }
        if !u.fatal_ranges.is_empty() {
            u.diagnostics_complete = false;
            u.state = UnitElabState::Failed(UnitFailureReason::FatalProgressRange);
            continue;
        }
        if all_done {
            let unit_truncated = global_truncated
                || active.latest_diagnostics.as_ref().is_some_and(|b| {
                    b.truncated_buckets
                        .contains_key(&DiagnosticBucket::Unit(id.clone()))
                });
            u.state = UnitElabState::Elaborated;
            u.diagnostics_complete = !unit_truncated;
        } else if !u.active_ranges.is_empty() || u.ever_processed {
            u.state = UnitElabState::Processing;
            u.diagnostics_complete = false;
        } else {
            u.state = UnitElabState::Pending;
            u.diagnostics_complete = false;
        }
    }
}
