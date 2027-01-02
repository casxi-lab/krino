# Export and sealing

`krino-check` holds the trusted export validation, pure-byte source rewriting,
and sealing code for krino, while `krino-export` is the untrusted orchestration
crate that drives `lean` and `leanexport` through `krino-job` and hands bounded
exports to `krino-check`. Their current scope on the host checking bench is
`partial`: today they implement the strict first-line export header parser and
pinned whitelist verifier, streaming Lean export format 3.1.0 body and
dependency-closure validation, FIPS 180-4 SHA-256 and RFC 8785 (JCS) canonical
JSON encoding/verification, `krino.seal/0` handoff sealing, `.olean` path and
magic rejection, safe private handoff opening (`open_for_check`), post-check
reverification (`reverify_after_check`), pure-byte statement-side source
rewriting and verification (`rewrite`), bounded proof-side plus independent
statement-side export orchestration (`krino-export`), and compiled proof-checker
pins, exit-code classification, exhaustive 5x4 six-state synthesis, and
no-follow binary verification and private staging (`checker`; see
[Dual proof checkers and synthesis](dual-checkers.md)), proof-side axiom and
`krino.canon/0` standard-axiom canonical digest analysis, statement-side
comparison, and bounded safe proposition rendering (`analyze`, `compare`,
`render`; see
[Proof analysis and statement comparison](analysis-comparison.md)), as well as
untrusted host dual-checker orchestration and pinned-toolchain frozen-sample
end-to-end checker runs (`krino-check-runner`), plus pure-data acceptance
policy resolution, cross-process analysis facts, and the exhaustive verdict
combination table (`policy`, `facts`, `verdict`; see
[Acceptance policy, check records, and staleness](policy-record-staleness.md)).
Check-record serialization, staleness evaluation, and the host trusted-base
declaration remain planned.

## Trust boundary

`crates/krino-check` is kept separate by both crate structure and repository checks:

- **No unsafe code.** `crates/krino-check/src/lib.rs` and every test target
  enforce `#![forbid(unsafe_code)]`.
- **Minimal third-party dependencies.** `crates/krino-check/Cargo.toml`
  declares no non-target dependencies, dev-dependencies, or build-dependencies,
  and reuses only the already-pinned `libc = "=0.2.192"` under
  `[target.'cfg(unix)'.dependencies]` for safe file-open flags and error
  constants (`O_NOFOLLOW`, `O_NONBLOCK`, and `ELOOP`). Strict RFC 8259 JSON
  parsing, RFC 8785 (JCS) canonicalization, and FIPS 180-4 SHA-256 are
  implemented in pure safe Rust inside `krino-check`.
- **No dependency on `krino-job`.** [Repository layout](../../layout.md#allowed-intra-workspace-dependencies)
  restricts `krino-check` to `none` for intra-workspace path dependencies,
  enforced across all dependency tables by the `deps` step of
  `cargo xtask check`.
- **No process spawning in library code.** Nothing under
  `crates/krino-check/src/` spawns subprocesses (`std::process::Command` is not
  used; `fs_util.rs`, shared by `export.rs`, `seal.rs`, and `checker.rs`,
  queries only `std::process::id()` for unique private directory names); running
  `leanexport` and the proof checkers belongs outside `krino-check`. Any caller
  invoking `leanexport` must explicitly set `LEAN_SYSROOT` to the
  digest-verified toolchain directory: when `LEAN_SYSROOT` is unset,
  `leanexport` resolves the sysroot by running `lean --print-prefix` from
  `PATH`, which may name another installation. Lean refuses compiled files that
  record another commit, but not those of a different build that records the
  same commit, and the first line of the export does not show the difference.
  Because `leanexport` prints line 1 before exporting the body, callers must
  also verify that `leanexport` exits with status 0 before trusting its output.
- **Bounded input parsing.** The first-line reader reads at most
  `MAX_HEADER_LINE_BYTES` (4096 bytes, including `\n`) into a fixed-capacity
  buffer without reallocating, with container nesting capped at
  `MAX_HEADER_NESTING_DEPTH` (8). Streaming body validation bounds every body
  line (`ExportLimits::max_line_bytes`, default 16 MiB), total stream size
  (`ExportLimits::max_total_bytes`, default 256 MiB), and body JSON nesting
  depth (`MAX_BODY_NESTING_DEPTH`, 32). Each body line is parsed into a
  `JsonValue` AST before schema validation, so in-memory usage per line is
  bounded linearly in the line cap, but can substantially exceed raw line byte
  length: deterministic analytical AST estimation (excluding allocator metadata)
  in `crates/krino-check/tests/body_seal_fuzz.rs`
  (`profile_single_line_json_memory_bound`, modeling Rust `std::collections::BTreeMap`
  11-entry leaf nodes at ~632 bytes on 64-bit targets with 6-entry sequential-insert
  splits) bounds long-string lines at `< 2x` input bytes, dense single objects
  (with at least 12 keys) at `< 32x`, dense flat integer arrays at `< 33x`, nested
  arrays at `< 64x`–`80x`, and worst-case dense or 30-deep tiny 1-key objects
  (`{"":0}`) at `< 128x`–`136x` raw line length (plus allocator overhead; downstream
  check-worker budgets must size accordingly rather than assuming raw line size).
  JCS canonicalization and raw-byte verification cap nesting at
  `MAX_JCS_NESTING_DEPTH` (32), and manifest reads and writes are capped at
  `MAX_MANIFEST_BYTES` (1 MiB).

## Pinned first-line export whitelist

Neither proof checker validates the metadata header on line 1 of an export
stream; see [Lean version](../../lean-version.md). `krino-check` therefore
verifies exact string equality on the decoded fields before any downstream
parsing or sealing consumes line 2.

| Field | Constant in [whitelist.rs](../../../crates/krino-check/src/whitelist.rs) | Pinned value | Source key in `toolchain/lean.toml` |
| --- | --- | --- | --- |
| `meta.exporter.name` | `EXPORTER_NAME` | `"lean4export"` | `exporter` |
| `meta.exporter.version` | `EXPORTER_VERSION` | `"3.1.0"` | `exporter-version` |
| `meta.format.version` | `FORMAT_VERSION` | `"3.1.0"` | `export-format` |
| `meta.lean.version` | `LEAN_VERSION` | `"4.37.1"` | `version` |
| `meta.lean.githash` | `LEAN_GITHASH` | `"6be762c4573d467cf3159beda61a8e74cc269a36"` | `commit` |

`toolchain/lean.toml` is the single source of truth. The `pins` step of
`cargo xtask check` parses `crates/krino-check/src/whitelist.rs` and fails if
any constant is missing, duplicated, malformed, or differs from
`toolchain/lean.toml`. Matching is strictly exact: there is no major-version
compatibility, no prefix matching, and no whitespace trimming inside field
values.

## Streaming format 3.1.0 body and closure validation

[export.rs](../../../crates/krino-check/src/export.rs) streams an export from
line 1 through EOF while computing its exact byte count, line count, and
SHA-256 digest on the fly (`validate_export_stream`). Downstream analysis and
statement comparison share this exact same single-pass reader through
`parse_export_stream` (which optionally retains compact `u32`-indexed name,
universe level, expression, declaration, and inductive-block tables in a
`ParsedExport` without changing `validate_export_stream`'s accept/reject
decisions under default limits or its memory footprint) and the `CheckedHandoff`
loaders (`load_proof_from_handoff`, `load_statement_from_handoff`,
`load_handoff_exports`), which check `private_dir` with `ensure_dir`, open each
private copy with `O_NOFOLLOW | O_NONBLOCK`, reject `.olean` paths and magic
bytes, cap streaming at `min(limits.max_total_bytes, manifest_entry.bytes)`,
hash and parse in the same single streaming pass over the open file handle, and
verify `(header, bytes, lines, sha256)` against the sealed manifest before
returning:

- **Framing and strict JSON.** Every line must be LF-terminated UTF-8 with no
  `0x0D` (`\r`), no blank lines, no trailing tokens, no duplicate keys (even
  via `\uXXXX` escapes), and no `meta` record after line 1.
- **Sequential table indices.** Name records (`in`) start at `1` (`0` is
  implicit `Name.anonymous`), universe level records (`il`) start at `1` (`0`
  is implicit `Level.zero`), and expression records (`ie`) start at `0`. Every
  definition must equal the next sequential index (rejecting both duplicates
  and gaps), and every index reference must be strictly smaller than the
  current table length.
- **Strict record schema and safety rules.** Every record kind (`in`, `il`,
  `ie`, `axiom`, `def`, `opaque`, `thm`, `quot`, and `inductive`) is validated
  against exact required keys and types for format 3.1.0 (with `def`
  `hints.regular` bounded to `u32`). `mdata` expression
  records are rejected (`UnsupportedMData`). Any `axiom`, `opaque`, or
  `inductive` type/constructor/recursor with `isUnsafe: true` and any `def`
  whose `safety` is not `"safe"` (including `"unsafe"` and `"partial"`) is
  rejected (`UnsafeDeclaration`).
- **Declaration-line closure settlement.** Constant references are not rejected
  prematurely on `ie` lines; they are settled when a declaration line consumes
  those expressions, using an iterative non-recursive DAG walk (`O(E)` total
  time across shared DAGs):
  - `inductive` blocks register all `types`, `ctors`, and `recs` names first
    (rejecting duplicates), then verify all block constant references and
    expression trees so self-references and mutual inductives resolve while
    missing external dependencies fail.
  - `natVal` literals require a prior structural `Nat` declaration, and
    `strVal` literals require prior structural `Char.ofNat` and `String.ofList`
    declarations (single-segment spoofed names such as `"Char.ofNat"` do not
    match).
  - `proj.typeName` is settled as a constant reference.
  - `def`, `opaque`, and `thm` `all` arrays validate name-table indices without
    requiring mutual siblings to have been declared yet.
- **Non-empty export and unambiguous target resolution.** Duplicate
  declarations are rejected, streams with zero declarations fail with
  `EmptyExport`, targets containing control characters or empty segments fail
  with `InvalidTarget`, and every requested target constant name must be
  structurally declared before EOF. Target resolution maps each `.`-separated
  segment 1-to-1 with zero ambiguity: segments matching canonical non-negative
  decimals (`0` or `[1-9][0-9]*`, fitting in `u64`) resolve exclusively to
  `Name.num`, and all other segments resolve exclusively to `Name.str`. Lean
  names containing literal dots (such as `«a.b»`) or segments that Lean prints
  with guillemet escaping (`«...»`, for example identifiers requiring escaping
  in Lean's name printer) cannot round-trip through dotted target names and fail
  as `MissingTarget`.

Compact table identifiers (`NameId`, `LevelId`, `ExprId`, `BlockId`,
`LevelSlice`, and `LitId`) are meaningful only inside the `ParsedExport`
instance that produced them; passing an identifier into another `ParsedExport`
reads an unrelated node or panics out of bounds.

## Canonical JCS sealing and check handoff

Sealing binds the exact handed-off export bytes (never re-derived bytes) so a
check operates on the exact artifact that was sealed.

- **JCS subset and SHA-256** ([sha256.rs](../../../crates/krino-check/src/sha256.rs),
  [jcs.rs](../../../crates/krino-check/src/jcs.rs)). Canonical JSON follows
  RFC 8785 restricted to ASCII object keys (sorted by ASCII byte / UTF-16 code
  unit order) and exact integers in `[-(2^53 - 1), 2^53 - 1]` (rejecting `-0`,
  fractions, exponents, and out-of-range integers). Shared golden vectors live
  in [canonical-json.json](../../../crates/test-vectors/canonical-json.json).
  `verify_canonical_jcs_bytes` strictly parses raw bytes, re-canonicalizes the
  value, and requires exact byte-for-byte equality with the input.
- **`krino.seal/0` manifest** ([seal.rs](../../../crates/krino-check/src/seal.rs)).
  A `SealManifest` records `schema` (`"krino.seal/0"`), pinned `header`,
  `proof` (`file`, `bytes`, `lines`, `sha256`), optional `statement` (a second
  independent export file in the same bundle), non-empty unique `targets`,
  optional sorted non-overlapping `rewrite_spans` (permitted only when
  `statement` is present; `rewrite_spans` with `"statement": null` is rejected
  as `InvalidManifest`), `source_sha256`, `toolchain` (`version` and `githash`),
  `exporter_sha256`, `compile_job_id`, and `compression` (currently only
  `null`). Absent optional fields (`statement`, `rewrite_spans`, `compression`)
  are always serialized as explicit `null` and never omitted, preventing
  canonical byte ambiguity. The seal digest is `SHA-256(JCS(manifest))`.
  - **Provenance fields and `compile_job_id`.** `krino-check` validates the
    structural format of `source_sha256`, `exporter_sha256`, and
    `compile_job_id` and binds them into the canonical seal digest. When
    orchestrated via `krino-export`, `ToolchainPaths::verify_digests` verifies
    the SHA-256 digests of the `lean` and `leanexport` executables against the
    caller's expected pinned digests (sourced from `toolchain/lean.toml` in
    tests) before launching any job, computes `source_sha256` from the input
    source bytes, and records the **proof-side** `krino-job` `JobId` as the
    manifest's single `compile_job_id` field (the independent statement-side
    `JobId` is returned separately in `ExportSideOutput::compile_job_id`). Note
    that `verify_digests` covers only the two executables themselves (not the
    shared libraries they dynamically load from `lib/lean/`, which are covered
    by the release package digest), and a time-of-check to time-of-use window
    remains between digest verification and process execution on the host.
- **Opening for check (`open_for_check`).** Opens the manifest and each export
  file using `O_NOFOLLOW | O_NONBLOCK` on Unix (rejecting symlinks, FIFOs,
  directories, and other non-regular files without blocking), rejects `.olean`
  paths and magic bytes, requires the manifest file's raw bytes to match
  canonical JCS byte-for-byte and equal the expected seal digest, copies the
  manifest and export file(s) into a newly created private `0o700` directory
  with `0o400` read-only file modes, and re-validates every copied export
  stream against the manifest's `header`, `bytes`, `lines`, `sha256`, and
  `targets`. Unix `O_NOFOLLOW` applies only to the final path component;
  directory checks on `output_dir` (in `seal_export_bundle`), `handoff_dir`,
  `private_parent`, and `private_dir` (in `reverify_after_check`, `close`, and
  the single-pass handoff loaders)
  are check-then-use (`symlink_metadata`) and cannot prevent concurrent
  replacement of intermediate directory components. The
  private `0o700`/`0o400` copy and no-follow opens reduce accidental tampering
  risk; they do not eliminate host TOCTOU races or provide OS or hardware
  isolation.
- **Post-check reverification (`reverify_after_check`) and cleanup (`close`).**
  `reverify_after_check` re-checks `private_dir`, re-opens the private manifest
  and export copies with no-follow opens, rejects `.olean` paths and magic, and
  re-verifies canonical JCS manifest bytes, seal digest, byte lengths, and
  SHA-256 digests so tampering or replacement still present when reverification
  runs is detected before any conclusion is accepted (consistent with host race
  limits, a swap-and-swap-back while checking is in progress is not guaranteed
  to be detected). Callers can call `CheckedHandoff::close` for error-checked
  removal of the private directory (checking that `private_dir` is still a real
  directory before removal; dropping performs best-effort cleanup when `close`
  was not called).

## Cache-only `.olean` rule and two-layer defense

Lean `.olean` files are pointer-bearing runtime memory dumps used only as a
compilation cache; they are never proof objects and must never enter the
checking boundary. Two distinct layers enforce this rule:

1. **Check-worker launch boundary (`krino-job`).** Before launching a check
   worker on a Linux host, `crates/krino-job/src/host/linux.rs` rejects any
   program path, command argument, environment variable, or working-directory
   entry referencing `.olean` artifacts, as well as `--plugin` /
   `--load-dynlib` flags and untrusted loader/Lean environment keys.
2. **Check-input boundary (`krino-check`).** `seal_export_bundle`,
   `open_for_check`, `reverify_after_check`, and the single-pass handoff
   loaders (`load_proof_from_handoff`, `load_statement_from_handoff`,
   `load_handoff_exports`) reject any path component
   matching `.olean`, `*.olean`, or `*.olean.*` (case-insensitive) and reject
   any file whose first five bytes match the Lean `b"olean"` header magic, even
   when renamed to an unrelated extension.

## Trusted source rewriting and untrusted export orchestration

### Pure-byte proof-span rewriting (`krino-check::rewrite`)

[rewrite.rs](../../../crates/krino-check/src/rewrite.rs) stays inside trusted
`krino-check` (`#![forbid(unsafe_code)]`, zero Lean parsing, zero process
spawning):

- **LF-only UTF-8 input.** Both `rewrite_proof_spans_to_sorry` and
  `verify_rewritten_source` reject invalid UTF-8 and any carriage-return byte
  (`0x0D`) up front (`RewriteErrorKind::CarriageReturn`) so Lean's internal
  CRLF-to-LF input normalization cannot shift reported UTF-8 byte offsets.
- **Span validation.** Spans are half-open UTF-8 byte ranges `[start, end)`.
  Empty lists, empty or inverted spans (`start >= end`), out-of-bounds spans,
  unsorted or overlapping spans (`prev.end > next.start`), and offsets not on
  UTF-8 character boundaries are rejected.
- **Independent verification and contract boundary.** Each span is replaced
  with the fixed bytes `:= sorry`, and `verify_rewritten_source` independently
  checks that the rewritten buffer differs from the original exclusively inside
  `spans` with each replaced span equal to `:= sorry`. **Contract boundary:**
  this check guarantees only that edits stay inside `spans`; it does not parse
  Lean or prove that `spans` belong strictly to theorem proof bodies (a span
  covering a `def` body leaves theorem signatures intact while turning a
  depended-on definition into `sorry`). Depended-on definitions are verified
  only when the caller runs `krino-check`'s `compare_handoff` (`compare.rs`);
  sealing and the dual-checker run do not perform statement comparison
  themselves (see
  [Proof analysis and statement comparison](analysis-comparison.md#statement-comparison)).

### Bounded export orchestration (`krino-export`)

[crates/krino-export](../../../crates/krino-export/src/lib.rs) depends on both
`krino-check` and `krino-job` (matching
[Repository layout](../../layout.md#allowed-intra-workspace-dependencies)) and
runs untrusted Lean compilation, span extraction, and exporting through a
caller-owned `JobLayer<HostBackend, C>`:

- **Entry point, clock, cancellation, and failure isolation.** On Linux hosts,
  callers construct a `HostBackend` with `make_export_resolver(&dispatch)`,
  wrap it in their own `JobLayer<HostBackend, C>`, and borrow it into:
  `export_and_seal(&mut layer, &dispatch, session, versions, &toolchain, &options, &request, &cancel)`.
  Polling advances deadlines exclusively through `layer`'s injected `JobClock`
  (no wall-clock reads inside orchestration). `JobBudget::time_limit_ns`
  defaults to `None` and applies per job, so a full three-stage run can take up
  to 3x the per-job limit; the worker drains child stdout/stderr to EOF bounded
  by the job's time limit and cancellation. Setting `cancel: &AtomicBool` to
  `true` cancels before launching any stage, triggers
  `layer.cancel(job_id, CancelReason::UserStop)` while a stage is running, and
  aborts before sealing if set between the final stage and seal write; on
  terminal exit `export_and_seal` waits for the backend teardown record before
  removing the handoff directory and reports cleanup or unconfirmed-stop
  failures in error details rather than discarding them silently (except
  `ExportOversized { side, max_bytes }`, which still attempts handoff cleanup
  but carries only its structured side and byte-limit fields). Proof-side export, span
  extraction, and statement-side export run sequentially as separate
  `WorkerRoleConfig::Compile(CompileRoleConfig::document_default())`
  (`ExecRight::None`) jobs; if an earlier step fails, later steps never launch.
  Note that `krino-export` host tests configure
  `CgroupPolicy::ForceFallbackNoCgroup` while `HostBackendConfig::default()`
  uses `AutoWithFallback`.
- **Fixed arguments, budget forwarding, and clean child environments.**
  `ExportOptions` exposes no caller-supplied extra Lean or exporter flags. The
  dedicated worker binary (`krino-export-worker`) rejects unknown, duplicate,
  non-UTF-8, or malformed flags with exit code `64`. When spawning `lean` or
  `leanexport`, the worker calls `env_clear()` (never inheriting `PATH` or host
  markers such as `KRINO_HOST_MARKER`), invokes explicit digest-verified paths,
  forwards only `LEAN_SYSROOT`, `LEAN_PATH` (set strictly to that job's private
  `0o700` scratch `TMPDIR`), `LEAN_ABORT_ON_PANIC=1`, `TMPDIR` (never `/tmp`),
  and `LEAN_NUM_THREADS` (for `leanexport`), and passes fixed budget flags
  (`-j`, optional `--memory` preferring hard then soft memory budget aligned
  with `krino-job`, and optional `-DmaxHeartbeats=` on compilation jobs; span
  extraction receives `maxHeartbeats` as a script argument rather than capping
  the helper script itself). Neither `--plugin`/`--load-dynlib` nor
  `--export-unsafe`/`--export-mdata`/`--ignore-missing` is ever passed.
- **Embedded span extractor and untrusted report verification.**
  [extract_proof_spans.lean](../../../crates/krino-export/lean/extract_proof_spans.lean)
  is embedded via `include_str!` (`EXTRACT_PROOF_SPANS_LEAN`) and written into
  the span-extraction job's private scratch directory as
  `krino-extract-proof-spans.lean` (a hyphenated filename outside the valid
  ASCII identifier module-name alphabet, preventing collision with any user
  module). It runs via `lean --run`, which interprets the krino helper script,
  accumulates parse and elaboration diagnostics across all commands (with
  `Elab.async` left at its default `false`; if user source enables
  `set_option Elab.async true`, proof-side compilation has already elaborated
  the same source before span extraction runs), and
  elaborates the user source using the forwarded `maxHeartbeats` budget option,
  carrying the same untrusted execution risk tier as normal compilation
  (`Compile(ExecRight::None)`). The extractor recognizes direct `theorem`
  declarations at top level, inside `namespace` / `section`, inside `mutual`
  blocks, and after `... in` command modifiers (such as `open ... in theorem`
  and `set_option ... in theorem`), covering `declValSimple`, `declValEqns`,
  `whereStructInst`, `where`, `termination_by`, `decreasing_by`, and
  `private theorem`; it does not support Lean `module` headers (where
  unannotated theorems default to private), macro-generated theorems, `lemma`
  aliases, or non-`theorem` declarations (`def`, `instance`, `axiom`). If
  another declaration references a local `where` helper defined inside a target
  theorem (such as `T.helper`), rewriting `T`'s `declVal` removes that local
  helper and statement-side elaboration fails with `ElaborationFailed`. Its JSON
  output is treated as untrusted input capped at `MAX_SPAN_REPORT_BYTES`
  (256 KiB), parsed strictly with `krino_check::json::parse_json`, and accepted
  only when the reported theorem names form an exact 1-to-1 bijection with
  `request.targets` (zero extra names, zero omissions, zero duplicates).
  **Target-only name bijection:** checking the report guarantees only that the
  reported theorem name set matches `request.targets` 1-to-1 and that spans are
  valid non-overlapping UTF-8 ranges; it does not prove that reported byte
  ranges lie strictly inside theorem proof bodies rather than definitions
  (depended-on definitions are verified only when the caller runs
  `krino-check`'s `compare_handoff` in `compare.rs`; sealing and the
  dual-checker run do not perform it; see
  [Proof analysis and statement comparison](analysis-comparison.md#statement-comparison)).
- **Independent statement-side job and safe handoff reading.** After
  `krino-check` rewrites and verifies the source, statement-side compilation
  and export run in a fresh `Compile(ExecRight::None)` job with a new empty
  scratch directory and `LEAN_PATH` containing no proof-side `.olean`. Both
  sides stream `leanexport` stdout into a hidden temporary file inside a
  coordinator-owned `HandoffDir` and atomically rename to the final filename
  only after exit status `0`, non-empty LF-terminated output, and byte-limit
  checks pass. For worker-detectable errors (oversized, truncated, non-zero
  exit), the worker deletes the temporary file; for forced kills (`SIGKILL`),
  the parent `export_and_seal` verifies no final filename leaked and removes
  the entire `HandoffDir`. After `HostBackend` validates the sideband
  `KRINO_REPORT_FILE`, the parent re-opens the handoff file via
  `O_NOFOLLOW | O_NONBLOCK`, rejects `.olean` paths/magic, and checks that the
  read length matches the reported size and stays within `max_total_bytes`.
- **Typed failures, worker exit codes, and name boundaries.**
  `validate_module_name` and `validate_export_targets` reject empty, duplicate,
  whitespace/control, and leading-`-` names up front. Failures distinguish
  `ToolchainDigestMismatch`, `ElaborationFailed { side, diagnostics }` (bounded
  to `MAX_ELAB_DIAGNOSTICS_BYTES`, 16 KiB, reserving per-stream head+tail
  budgets plus 2 KiB headroom for worker prefixes and coordinator notes so
  trailing errors and stderr survive single- or dual-stream warning floods
  while draining excess output to EOF without closing child pipes; on
  compilation jobs any non-zero non-signaled exit from `lean` reports
  `ElaborationFailed`, which may also include environment failures such as
  inability to write `.olean`, while on span extraction script exit code `2`
  reports `ElaborationFailed`, other non-zero script exits or signaled `lean`
  exits report `SpanExtractionFailed`, and worker I/O or spawn failures exit
  `1` and report `JobFailed`), `ExportOversized`, `ExportTruncated`,
  `SpanExtractionFailed`, `RewriteFailed`, `InvalidExport`, `SealFailed`, and
  `JobFailed { side, terminal, detail }` preserving the raw
  `krino_job::TerminalState` alongside any `protocol_error` or `teardown_note`
  (routine confirmed fallback teardown notes are attached on `JobFailed` and
  omitted from `ElaborationFailed`, `ExportTruncated`, and
  `SpanExtractionFailed`, while unconfirmed teardown notes and
  `ScratchCleanup::CleanupFailed` teardown notes are always attached).
  `krino-export-worker` isolates its own exit codes from raw child exit codes:
  `0` (success with `final ok`), `1` (generic worker I/O or spawn failure,
  signaled `lean` during compilation, or any non-zero `leanexport` exit), `2`
  (`WORKER_EXIT_ELAB_ERROR` with `final elaboration_error`), `3`
  (`WORKER_EXIT_EXPORT_OVERSIZED`), `4` (`WORKER_EXIT_EXPORT_TRUNCATED`), `5`
  (`WORKER_EXIT_SPAN_EXTRACTOR_ERROR`, covering non-`2` script exits, signaled
  `lean` during extraction, and missing, empty, oversized, or non-regular span
  reports), and `64` (`WORKER_EXIT_USAGE`).
- **Empirical `leanexport` determinism and name behavior.** On the pinned
  4.37.1 AArch64 Linux toolchain, the pinned-toolchain suite
  (`crates/krino-export/tests/leanexport_pipeline.rs`) verifies byte-for-byte
  export determinism across all five `corpus/core/` theorem files (7 theorems)
  under single-threaded runs (`-j 1`, `LEAN_NUM_THREADS=1`) both across
  repeated `leanexport` runs on the same `.olean` and across fresh rebuilds in
  clean directories of different path lengths, plus multi-threaded (`-j 2`,
  `LEAN_NUM_THREADS=2`) clean-rebuild parity across all five files, while
  sealing still binds the exact handed-off bytes. Real numeric name segments appear in private
  theorem names (such as `_private.SyntaxCov.0.hidden_add`) and export cleanly;
  missing or malformed constant names passed after `--` (such as
  `EdgeNames.123`, `NoSuchConstant`, and `Edge..Bad`) trigger Lean panics that
  abort non-zero when `LEAN_ABORT_ON_PANIC=1` is set (as `krino-export-worker`
  always sets) without producing a sealable artifact.

## Interface

- [whitelist.rs](../../../crates/krino-check/src/whitelist.rs): five pinned
  constants, `HeaderField`, and `ExportHeader`.
- [json.rs](../../../crates/krino-check/src/json.rs): `JsonValue`,
  `JsonError`, `JsonErrorKind`, `parse_json_line`, and `parse_json`.
- [header.rs](../../../crates/krino-check/src/header.rs):
  `MAX_HEADER_LINE_BYTES` (`4096`), `MAX_HEADER_NESTING_DEPTH` (`8`),
  `read_and_verify_header`, `parse_and_verify_header_line`, `HeaderError`,
  `HeaderErrorKind`, and `ALL_REJECTION_KINDS`.
- [sha256.rs](../../../crates/krino-check/src/sha256.rs): `Digest`,
  `DigestParseError`, `Sha256`, and `sha256`.
- [jcs.rs](../../../crates/krino-check/src/jcs.rs): `JCS_MAX_SAFE_INT`,
  `JCS_MIN_SAFE_INT`, `MAX_JCS_NESTING_DEPTH` (`32`), `JcsError`,
  `JcsErrorKind`, `canonicalize_value`, `canonicalize_json_bytes`, and
  `verify_canonical_jcs_bytes`.
- [export.rs](../../../crates/krino-check/src/export.rs):
  `MAX_BODY_NESTING_DEPTH` (`32`), `DEFAULT_MAX_LINE_BYTES`,
  `DEFAULT_MAX_TOTAL_BYTES`, `ExportLimits`, `ValidatedExport`, `ExportError`,
  `ExportErrorKind`, `ALL_EXPORT_ERROR_KINDS`, `ExportLoadError`,
  `ExportLoadErrorKind`, `NameId`, `LevelId`, `ExprId`, `BlockId`,
  `LevelSlice`, `LitId`, `NameNode`, `NameComponent`, `LevelNode`,
  `BinderInfo`, `ExprNode`, `QuotKind`, `ReducibilityHints`, `RecursorRule`,
  `InductiveBlock`, `DeclKind`, `DeclRecord`, `ParsedExport`,
  `is_valid_target_name`, `validate_export_stream`, `parse_export_stream`,
  `load_proof_from_handoff`, `load_statement_from_handoff`, and
  `load_handoff_exports`.
- [seal.rs](../../../crates/krino-check/src/seal.rs): `SEAL_SCHEMA`,
  `OLEAN_MAGIC`, `MAX_MANIFEST_BYTES`, `is_forbidden_olean_path`,
  `ExportFileEntry`, `RewriteSpan`, `SealManifest`, `SealBundleRequest`,
  `SealedBundle`, `CheckedHandoff`, `CheckedHandoff::reverify_after_check`,
  `CheckedHandoff::close`, `SealError`, `SealErrorKind`, `seal_export_bundle`,
  and `open_for_check`.
- [rewrite.rs](../../../crates/krino-check/src/rewrite.rs):
  `PROOF_REPLACEMENT`, `RewriteErrorKind`, `ALL_REWRITE_ERROR_KINDS`,
  `RewriteError`, `validate_rewrite_spans`, `rewrite_proof_spans_to_sorry`,
  and `verify_rewritten_source`.
- [krino-export](../../../crates/krino-export/src/lib.rs):
  `EXTRACT_PROOF_SPANS_LEAN`, `MAX_SPAN_REPORT_BYTES`,
  `MAX_ELAB_DIAGNOSTICS_BYTES`, `MAX_SPAN_JSON_DEPTH`,
  `WORKER_EXIT_ELAB_ERROR`, `WORKER_EXIT_EXPORT_OVERSIZED`,
  `WORKER_EXIT_EXPORT_TRUNCATED`, `WORKER_EXIT_SPAN_EXTRACTOR_ERROR`,
  `WORKER_EXIT_USAGE`, `ExportSide`, `StatementSideMode`, `ToolchainPaths`,
  `ExportOptions`, `ExportRequest`, `ExportSideOutput`, `ExportOutcome`,
  `ExportRunError`, `validate_module_name`, `validate_export_targets`,
  `budget_memory_mb`, `build_lean_compile_args`, `build_lean_extract_args`,
  `build_leanexport_args`, `parse_and_verify_extracted_spans`,
  `bound_diagnostics`, `read_handoff_file_checked`, and on Linux
  `ExportDispatch`, `make_export_resolver`, and `export_and_seal`.

```rust
use std::io::BufReader;

use krino_check::export::{ExportLimits, validate_export_stream};

let sample = concat!(
    r#"{"meta":{"exporter":{"name":"lean4export","version":"3.1.0"},"#,
    r#""format":{"version":"3.1.0"},"#,
    r#""lean":{"version":"4.37.1","githash":"6be762c4573d467cf3159beda61a8e74cc269a36"}}}"#,
    "\n",
    r#"{"in":1,"str":{"pre":0,"str":"Demo"}}"#,
    "\n",
    r#"{"ie":0,"sort":0}"#,
    "\n",
    r#"{"axiom":{"name":1,"levelParams":[],"type":0,"isUnsafe":false}}"#,
    "\n",
);
let mut reader = BufReader::new(sample.as_bytes());
let validated = validate_export_stream(&mut reader, &["Demo"], ExportLimits::default())?;
assert_eq!(validated.declaration_count, 1);
```

## Header rejection table

Every invalid or non-whitelisted first line returns a typed `HeaderError` with
one of the following `HeaderErrorKind` values:

| `HeaderErrorKind` | Trigger condition | Security rationale |
| --- | --- | --- |
| `IoError` | Underlying `BufRead` returns an I/O error other than `Interrupted` | Fail closed on stream read failures rather than accepting partial data |
| `EmptyInput` | Zero bytes read before EOF | Reject empty files and truncated pipes immediately |
| `LineTooLong` | The first line, including its `\n`, is longer than 4096 bytes | Bound memory and CPU before JSON parsing starts |
| `MissingNewline` | EOF reached within 4096 bytes without a terminating `\n` | Reject truncated first lines rather than accepting incomplete framing |
| `CarriageReturn` | Byte `0x0D` (`\r`) appears anywhere in the first line | Enforce canonical LF-only export framing and prevent line-splitting ambiguity |
| `InvalidUtf8` | First line bytes are not valid UTF-8 | Prevent encoding confusion before JSON lexical analysis |
| `EmptyLine` | First line contains only JSON spaces (`0x20`) and tabs (`0x09`) | Reject blank leading lines instead of skipping ahead into body records |
| `MalformedJson` | Invalid RFC 8259 JSON syntax (trailing comma, unescaped control byte `0x00..=0x1F`, leading zero in number, UTF-8 BOM, unclosed string/container, non-JSON token) | Prevent parser differentials between `krino-check` and downstream tools |
| `InvalidEscape` | Unknown string escape sequence or malformed `\uXXXX` hex digits | Reject non-standard escapes that another JSON reader might decode differently |
| `LoneSurrogate` | Unpaired UTF-16 high (`0xD800..=0xDBFF`) or low (`0xDC00..=0xDFFF`) surrogate | Reject ill-formed Unicode escape sequences consistently with UTF-8 |
| `NestingTooDeep` | Container (`{` or `[`) nesting exceeds `MAX_HEADER_NESTING_DEPTH` (8) | Prevent stack exhaustion on deeply nested attacker inputs |
| `TrailingContent` | Non-whitespace bytes remain after the top-level JSON value before `\n` | Reject concatenated JSON values smuggled onto line 1 |
| `NotAnObject` | Root value or `meta`, `meta.exporter`, `meta.format`, or `meta.lean` is not a JSON object | Enforce strict schema container types |
| `DuplicateKey` | Any object repeats a decoded key (including Unicode-escaped equivalents such as `"ver\u0073ion"`) | Prevent duplicate-key last-wins vs first-wins parser differentials |
| `UnknownKey` | Unexpected key in root, `meta`, `meta.exporter`, `meta.format`, or `meta.lean` (including non-meta export body records on line 1) | Reject unreviewed metadata extensions and misframed export streams |
| `MissingKey` | Missing `meta`, `exporter`, `format`, `lean`, `name`, `version`, or `githash` | Ensure every pinned identity field is explicitly present |
| `InvalidFieldType` | Any of the five leaf metadata fields is not a JSON string (for example a number, boolean, null, array, or object) | Prevent type coercion such as `3.1` vs `"3.1.0"` |
| `WhitelistMismatch(HeaderField)` | Any of the five decoded string fields (`ExporterName`, `ExporterVersion`, `FormatVersion`, `LeanVersion`, `LeanGithash`) differs from the compiled whitelist | Accept exports only from the exact pinned Lean release, exporter, and format |

## Single-pass handoff load rejection table

Every single-pass handoff load failure (`load_proof_from_handoff`,
`load_statement_from_handoff`, and `load_handoff_exports`) returns a typed
`ExportLoadError` with one of the following `ExportLoadErrorKind` values:

| `ExportLoadErrorKind` | Trigger condition | Security rationale |
| --- | --- | --- |
| `NotFound` | `private_dir` or the private export path referenced by `CheckedHandoff` does not exist when checked or opened | Fail closed rather than proceeding with a missing private handoff copy |
| `SymlinkRejected` | `private_dir` check (`ensure_dir`, check-then-use) or opening the final export path component with `O_NOFOLLOW` (`ELOOP`) encounters a symbolic link | Reduce accidental symlink redirection; Unix `O_NOFOLLOW` constrains only the final component and `ensure_dir` is check-then-use, while content authenticity is enforced by the manifest SHA-256 check |
| `DirectoryRejected` | The private export path resolves to a directory instead of a regular file | Reject directory targets before attempting stream reads |
| `NotRegularFile` | The opened file descriptor is neither a regular file nor a directory (for example a FIFO or device node, opened with `O_NONBLOCK` so writerless FIFOs cannot hang) | Prevent blocking or non-reproducible streaming from non-regular filesystem entries |
| `OleanPathRejected` | The target path matches the forbidden `.olean`, `*.olean`, or `*.olean.*` pattern before opening (defensive on the `CheckedHandoff` path because `open_for_check` rejects `.olean` names first) | Enforce the cache-only `.olean` boundary at the path layer |
| `OleanMagicRejected` | The first five streamed bytes match Lean's `b"olean"` file magic (including across split read chunks) | Reject renamed `.olean` artifacts before any downstream export parsing proceeds |
| `IoError` | An underlying OS open, metadata, or `private_dir` `NotDirectory` error occurs before streaming starts (including opening a Unix domain socket, which fails in `open(2)`) | Fail closed on unexpected filesystem errors |
| `ExportValidation(ExportErrorKind)` | Streaming validation or table construction fails during the single pass over the opened file handle, including mid-stream read I/O errors (`IoError` / `InvalidHeader(IoError)`), caller line/byte limits (`LineTooLong` / `TotalSizeExceeded` when tighter than the manifest length), framing/JSON/schema/safety/index/closure rejections, and missing targets | Propagate exact format 3.1.0 validation and mid-stream read rejections; truncated or corrupted private copies usually fail here before reaching `DigestMismatch` |
| `DigestMismatch` | The stream exceeds the manifest byte length (when `manifest_entry.bytes <= limits.max_total_bytes`) or the single-pass `(header, bytes, lines, sha256)` computed over the consumed bytes disagrees with the sealed manifest entry | Reject valid or oversized replacement files whose metadata or digest disagrees with the sealed manifest; downstream callers must treat every `ExportLoadError` variant as a rejection rather than relying on `DigestMismatch` alone to detect tampering |
| `ManifestInconsistent` | `CheckedHandoff::statement_path()` presence disagrees with `manifest.statement` presence (defensive; unreachable through the public `CheckedHandoff` constructor) | Fail closed if internal handoff metadata and manifest state ever diverge |

## Verification

Verification level: **A1** for trusted code in `crates/krino-check/`.

- **Header unit and deterministic fuzz tests**
  ([header.rs](../../../crates/krino-check/src/header.rs),
  `crates/krino-check/tests/header_fuzz.rs`,
  `crates/krino-check/tests/whitelist_pins.rs`): cover every entry in
  `ALL_REJECTION_KINDS`, 16,384 deterministic fixed-seed fuzz mutations, and
  compiled whitelist parity with `toolchain/lean.toml`.
- **SHA-256 and JCS vector tests** (`crates/krino-check/tests/jcs_sha256.rs`):
  verify NIST FIPS 180-4 SHA-256 vectors (including streaming chunk boundaries
  and the 1,000,000-byte vector), all 12 checked-in vectors in
  [canonical-json.json](../../../crates/test-vectors/canonical-json.json), and
  raw-byte canonical JCS negatives.
- **Export body, closure, and single-pass retention tests**
  (`crates/krino-check/src/export.rs`,
  `crates/krino-check/tests/export_closure.rs`,
  `crates/krino-check/tests/export_retention.rs`):
  exercise every format 3.1.0 record and declaration kind, inductive block
  mutual references, `proj.typeName` and implicit `Nat` / `Char.ofNat` /
  `String.ofList` literal dependencies (including spoofed single-segment name
  rejection), `all` sibling handling, linear-time exponential DAG walking,
  framing, schema, index, `mdata`, safety, duplicate, and target negatives,
  compact `u32`-indexed table retention (`parse_export_stream`), checked `u32`
  overflow rejection, canonical name component disambiguation, field-by-field
  raw-JSON table cross-checking of all five pinned-toolchain corpus exports and
  the string-literal fixture (sharing `parse_json_line` lexing, in
  `crates/krino-check/tests/leanexport_closure_seal.rs`), dual-mode
  validate-vs-parse parity across `export_closure.rs` and all 4,096
  `body_seal_fuzz.rs` samples, and single-pass
  digest-verified `CheckedHandoff` loading (including post-load file swap,
  oversized replacement cap, `private_dir` symlink rejection, `.olean` magic
  across split chunks, symlink, FIFO, and directory rejections).
- **Sealing, handoff, and `.olean` tests**
  (`crates/krino-check/tests/seal_handoff.rs`): verify proof-only and
  proof-plus-statement round-trips, `0o700`/`0o400` permissions on Unix,
  export tampering/truncation/append/swap negatives, symlinks, real OS FIFOs,
  directories, raw-byte non-canonical manifests, omitted optional fields,
  mid-check file/manifest replacement caught by `reverify_after_check`, and
  `.olean` rejection by both filename pattern and `b"olean"` magic bytes.
- **Deterministic body and seal fuzz tests**
  (`crates/krino-check/tests/body_seal_fuzz.rs`): fixed-seed `#[test]` suites
  running inside `cargo xtask check` (4,096 deterministic export body samples,
  of which >70% are randomized body-reaching mutations across all 22 format
  3.1.0 record kinds including `inductive`/`quot`/`opaque`/`strVal`/`proj` and
  the remainder exercise arbitrary raw bytes plus targeted rejection probes
  hitting every entry in `ALL_EXPORT_ERROR_KINDS` at least once; exhaustive
  single-byte tampering of every byte in `manifest.json`, `proof.ndjson`, and
  `statement.ndjson` plus 256 random mutations hitting every `SealErrorKind`
  category; and pure-safe single-line `JsonValue` analytical AST memory
  profiling across flat, nested-array, and 30-deep tiny-object shapes).
- **Pure-byte source rewrite tests** (`crates/krino-check/tests/rewrite_verify.rs`):
  cover valid single/multi/adjacent/multibyte UTF-8 rewrites and every entry in
  `ALL_REWRITE_ERROR_KINDS` including CRLF rejection and out-of-span diffs.
- **Export orchestration unit, mock-host, and pinned-toolchain tests**
  (`crates/krino-export/tests/export_unit.rs`,
  `crates/krino-export/tests/leanexport_pipeline.rs`): verify fixed argv
  construction, name validation, toolchain digest verification, untrusted span
  JSON bijection checks, worker CLI flag rejection, Linux `HostBackend` budget
  forwarding, clean child environments (`PATH` fake-`lean` negative and host
  marker non-leak), oversized/truncated/elaboration-error/forced-kill/cancel
  (including pre-seal cancellation) and `protocol_error:` diagnostics,
  single- and dual-stream multibyte diagnostic flood handling, 5-file export
  determinism (same `.olean`, different-length clean rebuild directories, and
  `-j 2` multi-threaded clean-rebuild parity), dual proof+statement sealing
  with byte-for-byte rewritten `statement_source` checks over all 7 corpus
  theorems and syntax-coverage fixtures (`private`, `where`,
  `termination_by`/`decreasing_by`, `whereStructInst`, `declValEqns`, `mutual`,
  `... in` modifiers, multibyte UTF-8), direct span-extractor elaboration and
  parse error negatives, and `leanexport` numeric/invalid name negatives.
- **Pinned-toolchain integration tests**
  (`crates/krino-check/tests/leanexport_header.rs`,
  `crates/krino-check/tests/leanexport_closure_seal.rs`,
  `crates/krino-check/tests/leanexport_analyze.rs`,
  `crates/krino-check/tests/leanexport_compare.rs`,
  `crates/krino-export/tests/leanexport_pipeline.rs`,
  `crates/krino-check-runner/tests/pinned_corpus_e2e.rs`): marked
  `#[ignore = "requires pinned Lean toolchain"]` and executed automatically by
  the `lean` step of `cargo xtask check` on 64-bit Arm Linux.

Run the non-toolchain test suites for `krino-check` and `krino-export` with:

```sh
cargo test --manifest-path crates/Cargo.toml -p krino-check -p krino-export --locked
```

Run the ignored pinned-toolchain integration tests on 64-bit Arm Linux after
the release package has been unpacked under `target/lean/package`:

```sh
KRINO_LEAN_TOOLCHAIN_DIR="$PWD/target/lean/package" cargo test --manifest-path crates/Cargo.toml -p krino-check -p krino-export -p krino-check-runner --locked --lib --bins --tests -- --ignored
```

## Limits and planned work

- Host orchestration and pinned-toolchain frozen-sample end-to-end runs of
  `con-ron` and `leanchecker-paranoid` are implemented outside `krino-check`
  (which starts no process) in `krino-check-runner`; see
  [Dual proof checkers and synthesis](dual-checkers.md). Proof-side axiom,
  `sorryAx`, `_native`, legacy-native, and standard-axiom canonical digest
  analysis, statement-side comparison (including verifying that depended-on
  definitions match between proof and statement exports), and bounded safe
  proposition rendering are implemented in `krino-check`; see
  [Proof analysis and statement comparison](analysis-comparison.md). Pure-data
  acceptance policy resolution, cross-process analysis facts, and the exhaustive
  verdict combination table are implemented in `krino-check`; see
  [Acceptance policy, check records, and staleness](policy-record-staleness.md).
  Check-record serialization, staleness evaluation, and the host trusted-base
  declaration remain planned. See [Scope](../../scope.md),
  [Repository layout](../../layout.md), and
  [Third-party code and data](../../third-party.md).
- Sealed manifests currently accept only uncompressed exports
  (`"compression": null`).
- Host checking runs and `0o700`/`0o400` private copies are for development
  and accidental-tampering reduction only; they do not provide OS or hardware
  isolation or replace on-device checking.
