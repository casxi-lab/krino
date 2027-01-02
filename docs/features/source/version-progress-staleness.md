# Version Filtering, Elaboration Progress, and Staleness

This document specifies `krino-source`'s version-binding, per-unit progress,
and dependency-staleness layer (`version.rs`, `progress.rs`, `staleness.rs`).
For problem directory layout and virtual-module assembly, see
[problem-format.md](problem-format.md); for worker lifecycle and three-tier
cancellation, see [problem-session.md](problem-session.md).

## Version stamps and Layer-2 filtering

- **Immutable version stamps (`VersionStamp`, `Versioned<T>`)**: every
  unit-scoped diagnostic batch and progress record (and future goal snapshots
  when added) is wrapped in `Versioned<T>`, permanently carrying `(unit:
  UnitId, source: SourceVersion, context: ContextVersion, deps: DepDigest)`
  with private fields and no detaching accessor so consumers cannot drop the
  stamp.
- **Problem-wide diagnostics (`VersionedDiagnosticsBatch`)**:
  `ProblemProgressTracker::unit_diagnostics(&unit)` returns only
  `DiagnosticOwner::Unit` diagnostics (including `Exact`,
  `AttachedToPrecedingUnitEnd`, and `ExtendsIntoSeparator`). Problem-wide
  `DiagnosticOwner::Header` and `DiagnosticOwner::CrossBoundary` diagnostics do
  not belong to a single unit; callers retrieve them through
  `ProblemProgressTracker::latest_diagnostics()`, which returns them permanently
  paired with the problem's `LspVersionEntry`.
- **Monotonic mapping (`LspVersionMap`)**: maps strictly increasing
  virtual-module LSP document versions (`i64 >= 1`) to `(ContextVersion,
  DepDigest, BTreeMap<UnitId, SourceVersion>)`, retaining at most
  `MAX_VERSION_MAP_ENTRIES = 4096` historical entries (evicting the oldest
  non-current entry) and rejecting regressions in LSP version, context version,
  or per-unit source version. Calling `clear_on_restart()` empties the table,
  advances `generation: u64`, and retains the last recorded version as
  `restart_floor_lsp_version`:
  - Post-restart edits must record versions strictly greater than
    `restart_floor_lsp_version`.
  - Queued notifications from the crashed incarnation with `version <=
    restart_floor_lsp_version` (such as `Watchdog`'s post-crash `FatalError`
    `$/lean/fileProgress`) are dropped and counted as stale rather than
    rejected as future versions.
- **Session-side request version checks**: because LSP
  `textDocument/documentSymbol` carries no document version on the wire,
  `SourceElabSession::request_document_symbols` rejects any `lsp_version` other
  than the session's current `source_version` with
  `SourceSessionError::InvalidRequestVersion`. Similarly,
  `request_wait_diagnostics` requires `1 <= lsp_version <= current` so callers
  cannot hang Lean waiting for a future version.
- **Two-layer filtering (`VersionFilter`)**: Lean's `FileWorker` output channel
  filters outdated notifications (`textDocument/publishDiagnostics`,
  `$/lean/fileProgress`), but **does not filter responses** to in-flight
  requests and allows optional version fields on diagnostics. `krino-source`
  therefore enforces krino-side Layer-2 checks on both paths:
  - Older version (`found < current`, or `found <= restart_floor_lsp_version`
    after a restart) or older generation (`found_generation <
    current_generation`): dropped and counted in `FilterStats`
    (`dropped_stale_notifications`, `dropped_stale_responses`).
  - Missing notification version (`version == None`): dropped and counted
    (`dropped_missing_version_notifications`), never displayed.
  - Future version (`found > current` or `found > restart_floor_lsp_version`,
    or `found_generation > current_generation`): returns a typed `VersionError`
    (`FutureLspVersion`, `FutureGeneration`, `FutureStamp`), increments
    `rejected_future_*`, and is never displayed.

## Per-unit elaboration progress

- **States (`UnitElabState`)**: `Pending`, `Processing`, `Elaborated`,
  `Failed(UnitFailureReason)`.
  - `Elaborated` means **only** that interactive frontend elaboration finished
    for that unit at its current `VersionStamp`. It is **not** a proof-checking
    verdict and never implies that a proof is valid, nor does it imply the
    absence of ordinary non-fatal errors: a unit with a normal type error (such
    as `theorem bad : False := trivial`) still reaches `Elaborated` with
    `diagnostics_complete() == true` and carries its error diagnostics in
    `unit_diagnostics(&unit)`. By contrast, any severity-1 error (or `#exit`
    warning) attributed to `DiagnosticOwner::Header` fails the entire problem
    closed with `Failed(ImportOrHeaderFatal)`.
  - Once a unit has observed non-empty `Processing` ranges for the active
    version, it remains `Processing` (rather than regressing to `Pending`) when
    `fileProgress []` arrives before `waitForDiagnostics` and `documentSymbol`
    have both completed.
- **Three-part positive completion condition**: because zero diagnostics and an
  empty progress list do not prove a unit was parsed (silently swallowed units
  and units after `#exit` also emit zero diagnostics), a non-failed unit reaches
  `Elaborated` **only** when all three current-version signals have arrived (in
  any order):
  1. Current-version `$/lean/fileProgress` arrives with an empty `processing`
     array (`[]`), **and**
  2. Current-version `textDocument/waitForDiagnostics` returns
     `FilterDecision::Admit` with no server JSON-RPC error
     (`SettledSourceResponse::is_completed_ok()`), **and**
  3. Current-version `textDocument/documentSymbol` returns
     `FilterDecision::Admit` with positive sentinel verification
     (`on_document_symbols` / `on_document_symbols_settled`), confirming that
     Lean genuinely parsed `_krino_hdr` and every `_krino_sep` separator in its
     assembled byte range.
  Stale `fileProgress []`, `waitForDiagnostics`, or `documentSymbol` replies
  from an older version or generation are dropped by `VersionFilter` and never
  transition the current version to `Elaborated`.
- **Diagnostic truncation and decode errors**:
  - `on_diagnostics` scans failure signals across the full pre-truncation
    notification before per-bucket truncation at `MAX_DIAGNOSTICS_PER_UNIT`
    (`1024`), so terminal commands or header errors beyond diagnostic `#1024`
    still fail affected units closed.
  - When `truncated_buckets` contains `DiagnosticBucket::Unit(id)`, that unit's
    `diagnostics_complete()` remains `false` even if it reaches `Elaborated`.
    When `DiagnosticBucket::Header` or `DiagnosticBucket::CrossBoundary` is
    truncated, `diagnostics_complete()` is `false` for all units.
  - If `attribute_diagnostics` or `parse_document_symbol_spans` returns an
    error (or a completed `documentSymbol` reply omits `result`), the error is
    latched as `Failed(DecodeOrAttributionFailed)` across all units so that
    version can never reach `Elaborated`.
- **Severity-driven failure and synthetic-byte attribution**:
  - Failure classification inspects diagnostic `severity` directly and never
    skips diagnostics with `is_silent == Some(true)`: silent info diagnostics
    (`severity == Some(3)`, such as `"Goals accomplished!"`) do not prevent
    `Elaborated`, whereas silent severity-1 errors trigger the same fail-closed
    transitions as visible errors.
  - Diagnostics attributed to a unit with either synthetic marker
    (`SyntheticAttribution::AttachedToPrecedingUnitEnd` or
    `SyntheticAttribution::ExtendsIntoSeparator`) are treated identically to
    `SyntheticAttribution::Exact` in both `unit_diagnostics` and fail-closed
    classification; `FileProgressKind::FatalError` ranges landing solely on a
    unit separator also attribute `Failed(FatalProgressRange)` to the preceding
    unit.
- **Server JSON-RPC errors and versioned overflows**:
  - `on_wait_for_diagnostics_settled` and `on_document_symbols_settled` inspect
    `SettledSourceResponse::server_rpc_error()`. Lean `Watchdog` worker crash
    codes `LSP_ERROR_WORKER_EXITED` (`-32901`) and `LSP_ERROR_WORKER_CRASHED`
    (`-32902`) clear `LspVersionMap` (preserving `restart_floor_lsp_version`)
    and transition incomplete units to `Failed(WorkerCrashed)`. All other
    JSON-RPC error codes transition incomplete units to `Failed(RequestFailed)`
    without clearing `LspVersionMap`.
  - `ServerNotification::Overflowed` carries `version: Option<i64>` extracted
    from oversized `publishDiagnostics` / `$/lean/fileProgress` notifications
    (`None` for unparseable `lsp_frame_limit` or raw host `TooLarge`).
    `on_output_overflow(method, version)` drops stale versioned overflows
    without poisoning a newer edit, while current-version or unversioned
    overflows fail closed across all units with `Failed(OutputLimitExceeded)`.
- **Recursive `textDocument/documentSymbol` boundary verification**:
  - Callers query `request_document_symbols` for both single-unit and
    multi-unit problems and pass the settled response to
    `on_document_symbols_settled` (or `on_document_symbols`).
  - `parse_document_symbol_spans` recursively traverses `children` (bounded by
    `MAX_JSON_DEPTH` and `MAX_DOCUMENT_SYMBOLS = 16_384`) so `_krino_sep`
    symbols nested inside open user `section`/`namespace` scopes are found.
  - Each `_krino_hdr` / `_krino_sep` span must lie strictly inside the
    assembler's synthetic separator range (preventing user-written sections
    from spoofing a separator). Missing `_krino_hdr` fails all units with
    `ImportOrHeaderFatal`; the first missing `_krino_sep` between `k - 1` and
    `k` locates the boundary failure at `k - 1..` (`SwallowedByPriorUnit`, or
    `UnterminatedBlockComment` when an unterminated comment diagnostic is also
    present; more specific diagnostic cutoffs at the same index such as `#exit`
    or `import` take precedence). When all separators are verified present, an
    `unterminated comment` diagnostic only fails from the owning unit onward
    rather than discarding earlier cleanly-bounded units.
- **Bounded active ranges (`MAX_ACTIVE_PROGRESS_RANGES = 256`)**:
  `ActiveProgressRanges` sorts and unions overlapping ranges per unit; if more
  than `512` (`2 * MAX_ACTIVE_PROGRESS_RANGES`) disjoint ranges remain,
  contiguous chunks are first merged coarsely down to `<= 512`, after which
  adjacent ranges with the smallest gap are coalesced until `len() <= 256`,
  preserving full byte coverage and recording `coalesced_count()`.
- **Fail-closed rules** (units that were truncated, swallowed, fatally errored,
  overflowed, or interrupted by a worker crash are never marked `Elaborated`):

| Sample | Input / event sequence | Expected per-unit state |
| --- | --- | --- |
| Normal 2-unit completion | Non-empty `fileProgress` on `u2`, then `fileProgress []` + `waitForDiagnostics` + `documentSymbol` (any order) | `u1`, `u2`: `Elaborated` (`diagnostics_complete = true`) |
| Ordinary unit type error | Severity-1 `"type mismatch"` on `u1` with all sentinels verified | `u0`, `u1`, `u2`: `Elaborated` (`diagnostics_complete = true`; `u1` carries the error in `unit_diagnostics`) |
| Missing import / header fatal | Severity-1 diagnostic (or `#exit` warning) on `DiagnosticOwner::Header` or `FileProgressKind::FatalError` in header | All units: `Failed(ImportOrHeaderFatal)` |
| `#exit` in `u1` (`u0`, `u1`, `u2`) | Severity-2 `"using 'exit' to interrupt Lean"` attributed to `u1` | `u0`: `Elaborated`; `u1`, `u2`: `Failed(TruncatedByTerminalCommand { source_unit: u1, command: "#exit" })` |
| Mid-file `import` in `u1` | Severity-1 `"invalid 'import' command"` attributed to `u1` | `u0`: `Elaborated`; `u1`, `u2`: `Failed(TruncatedByTerminalCommand { source_unit: u1, command: "import" })` |
| Unclosed string in `u1` | Severity-1 `"unterminated string literal"` attributed to `u1` | `u0`: `Elaborated`; `u1`, `u2`: `Failed(SwallowedByPriorUnit { source_unit: u1, ... })` |
| Silently swallowed `u2` (`"`..`"` or `/-`..`-/`) | Zero diagnostics, `on_document_symbols` observes missing `_krino_sep` before `u2` | `u0`: `Elaborated`; `u1`, `u2`: `Failed(SwallowedByPriorUnit { source_unit: u1, ... })` |
| Unclosed `/-` in `u1` vs last unit `u2` | Missing `_krino_sep` before `u2` localizes cutoff to `u1..`; all separators present localizes to `u2` only | `u0`: `Elaborated`; `u1`, `u2`: `Failed(UnterminatedBlockComment)` (or `u0`, `u1` `Elaborated`, `u2` `Failed` when in `u2`) |
| Worker crash (`-32901`/`-32902`) vs other RPC error | Crash clears `LspVersionMap` (keeping `restart_floor_lsp_version`); other codes do not clear map | Incomplete units `Failed(WorkerCrashed)` vs `Failed(RequestFailed)` |
| Output-limit overflow | Current-version or unversioned `on_output_overflow` | All units: `Failed(OutputLimitExceeded)` (stale versioned overflows dropped) |
| Truncated diagnostic bucket | `> 1024` diagnostics in `u1` (or in `Header`/`CrossBoundary`) | `u1` (or all units): `diagnostics_complete = false`; pre-truncation `#exit` still triggers `Failed` |

## Problem-wide staleness and reserved slots

`DependencyProvenance` is strictly content-addressed over its three active
dimensions:

1. **Toolchain identity (`ToolchainIdentity`)**: `lean_version`, `git_commit`,
   `bignum_backend`, and `artifact_manifest_sha256` (distinguishing native
   ports sharing an upstream commit). Reason code: `toolchain_changed`.
2. **Problem header (`HeaderFingerprint`)**: ordered `imports`, whitelisted
   `options`, and normalized `preamble` SHA-256. Reason code:
   `problem_header_changed`.
3. **Import closure (`ImportClosureDigest`)**: canonical sorted map of
   `module_name -> content_sha256` (core library modules). Reason code:
   `dependencies_changed`.

Any change in any active dimension marks the entire problem
`Freshness::Stale(reasons)` and lists all affected units in
`ProblemFreshnessReport`. Content-identical inputs remain `Freshness::Fresh`
regardless of file modification timestamps or outer package/release labels
whose pinned `ToolchainIdentity` and imported `.olean` content digests are
unchanged. Missing recorded or current provenance always returns
`Freshness::Stale([StaleReason::UnknownProvenance])` (reason code:
`unknown_provenance`).

**Explicit reserved slots**: library sets and Lake project manifests are not
yet implemented or evaluated. `DependencyProvenance` carries `library_set:
ReservedStalenessSlot` and `lake_manifest: ReservedStalenessSlot`, both fixed
to `ReservedStalenessSlot::Unimplemented` (`is_evaluated() == false`), and
`ProblemFreshnessReport::unevaluated_slots()` explicitly reports
`["library_set", "lake_manifest"]` so callers never assume those dimensions
were checked.

| Sample | Provenance comparison | Expected `Freshness` & `code()` |
| --- | --- | --- |
| Identical content (or timestamp / outer package label bump only) | Recorded == current across all 3 content digests and pinned toolchain identity | `Fresh` (`affected_units = []`, `unevaluated_slots = ["library_set", "lake_manifest"]`) |
| Lean version, commit, or native manifest change | `toolchain` differs | `Stale([ToolchainChanged])` (`toolchain_changed`) across all units |
| Header option / import / preamble change | `header` differs | `Stale([ProblemHeaderChanged { ... }])` (`problem_header_changed`) across all units |
| Import `.olean` byte content change | `import_closure` differs on `"Init"` | `Stale([DependenciesChanged { changed_modules: ["Init"] }])` (`dependencies_changed`) across all units |
| Multi-dimension change | Toolchain + header + import closure all differ | `Stale([ToolchainChanged, ProblemHeaderChanged, DependenciesChanged])` across all units |
| Missing recorded or current provenance | `None` on either side | `Stale([UnknownProvenance])` (`unknown_provenance`) across all units |
