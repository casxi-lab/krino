# Acceptance policy, verdicts, and check records

`krino-check` implements Acceptance Policy v0 (`crates/krino-check/src/policy.rs`),
cross-process checking and analysis fact types (`crates/krino-check/src/facts.rs`),
and the exhaustive verdict combination table (`crates/krino-check/src/verdict.rs`).
All code stays inside `crates/krino-check` under `#![forbid(unsafe_code)]`, with
zero added external dependencies, zero subprocess spawning, zero clock reads, and
zero dependency on `krino-job`.

## Implementation status

- **Implemented in `crates/krino-check`**:
  - Acceptance Policy v0 data model, seven named policies, strict `Named` vs.
    `Inline` input separation, partial order and lattice infimum (`meet`),
    three-layer policy resolution (`default`, `document`, `restricted`),
    canonical JCS policy digesting, and opaque `ResolvedPolicy` (`policy.rs`).
  - Cross-process fact types (`SealBinding`, `DualCheckFacts`, `AnalysisFacts`),
    pre-truncation target flags, hard caps, and strict canonical JCS
    `krino.analysis-worker-result/0` codec (`facts.rs`).
  - Exhaustive wildcard-free verdict combination table, anchored `con-ron`
    decline-stderr parser, closed `NotMetReason` (16) and `NotEvaluatedReason`
    (8) enums, unforgeable live verdict tokens (`MetToken`, `RelativeToken`,
    `TargetEvaluation`, `AcceptanceEvaluation`), and separate one-way
    deserializable stored verdict types (`verdict.rs`).
- **Planned in upcoming components**:
  - Check Record v0 canonical JSON schema, serialization, and verification
    (planned in `crates/krino-check/src/record.rs`).
  - Source/toolchain/policy staleness classification rules (planned in
    `crates/krino-check/src/staleness.rs`).
  - Execution-free analysis and statement-comparison worker process wrapping
    (planned in `crates/krino-check-runner`).

## Acceptance policy v0

An `AcceptancePolicy` defines nine semantic fields:

| Field | Type | Default (`krino.default`) | Meaning |
| --- | --- | --- | --- |
| `name` | `String` | `"krino.default"` | Policy identifier |
| `version` | `u32` | `0` | Policy schema version (`POLICY_VERSION`) |
| `allowed_axioms` | `BTreeSet<StandardAxiomKind>` | `{propext, Classical.choice, Quot.sound}` | Subset of digest-matched standard Lean axioms permitted for `Met` |
| `require_checkers` | `BTreeSet<CheckerKind>` | `{con-ron, leanchecker-paranoid}` | Required pinned dual proof checkers |
| `forbid_admitted` | `bool` | `true` | Forbids `sorryAx` |
| `forbid_native` | `bool` | `true` | Forbids `_native` and legacy-native axioms for `Met` |
| `require_statement_match` | `bool` | `true` | Requires statement comparison `Match` |
| `admit_relative` | `bool` | `true` | Permits `HoldsRelativeTo` when only explicit assumptions remain |
| `require_platform` | `PolicyPlatform` | `Host` | Minimum isolation tier (`Host < Device`) |

### Built-in named policies (version `0`)

| Name | `allowed_axioms` | `admit_relative` | `require_platform` |
| --- | --- | --- | --- |
| `krino.default` | `propext`, `Classical.choice`, `Quot.sound` | `true` | `host` |
| `krino.constructive` | `propext`, `Quot.sound` | `true` | `host` |
| `krino.axiom-free` | none | `true` | `host` |
| `krino.restricted-no-relative` | `propext`, `Classical.choice`, `Quot.sound` | `false` | `host` |
| `krino.strict-constructive` | `propext`, `Quot.sound` | `false` | `host` |
| `krino.strict-axiom-free` | none | `false` | `host` |
| `krino.device-default` | `propext`, `Classical.choice`, `Quot.sound` | `true` | `device` |

`lookup_named_policy(name, version)` returns `PolicyError::UnknownPolicy` when
`name` is absent from the table and `PolicyError::UnknownVersion` when a known
name is requested with `version != 0`.

### Input forms, partial order, and three-layer composition

Inputs use two strictly separated forms (`PolicySpec`):

- **`PolicySpec::Named`**: loads fields exclusively from `lookup_named_policy`;
  when `expected_digest` is supplied, any mismatch fails with
  `PolicyError::DigestMismatch`.
- **`PolicySpec::Inline`**: validates that `name` is 1–64 ASCII characters in
  `[a-z0-9._-]` (`InvalidName`, rejecting leading/trailing whitespace,
  uppercase letters, over-length names, and non-ASCII/confusable characters),
  does not begin with `"krino."` (`ReservedNamePrefix`), has `version == 0`
  (`UnknownVersion`), and does not loosen `krino.default` on any of the five
  lower-bounded fields (`allowed_axioms`, `require_checkers`,
  `forbid_admitted`, `forbid_native`, `require_statement_match`; any unknown
  axiom name such as `"choice'"` or `"sorryAx"` counts as loosening
  `allowed_axioms`).

Policies form a bounded meet-semilattice ordered by `stricter_or_equal(a, b)`
(`a` is at least as strict as `b` on every semantic requirement field), with
`krino.default` as top element and `meet_policies(a, b)` computing the
pointwise infimum (intersection of `allowed_axioms`, union of
`require_checkers`, logical OR of `forbid_admitted`/`forbid_native`/
`require_statement_match`, logical AND of `admit_relative`, and `max` of
`require_platform`). Name selection in `meet_policies` is commutative,
associative, and idempotent, assigning `"krino.composed"` (version `0`) when
the effective requirements are strictly stricter than both inputs.

`resolve_policy(document, restricted)` resolves three layers (`default`,
optional `document`, optional `restricted`) into an opaque `ResolvedPolicy`:

1. Validate `restricted` first; any error aborts immediately.
2. Validate `document`; `Named` errors and `Inline` structural errors
   (`InvalidName`, `ReservedNamePrefix`, `UnknownVersion`) abort immediately.
   Only an `Inline` `PolicyError::LoosensDefault` on the document layer is
   rejected non-fatally: it is recorded in
   `ResolvedPolicy::rejected_document_policy()` and resolution falls back to
   `meet(default, restricted)`.
3. Compose effective requirements via `meet_policies`.

Because `ResolvedPolicy` guarantees at construction time that `forbid_admitted`,
`forbid_native`, `require_statement_match`, and `require_checkers` are always at
their strictest (`krino.default`) values, `evaluate_acceptance` does not branch
on those four fields and unconditionally applies the strictest semantics.

`ExecutionPlatform` (`platform` in `DualCheckFacts`) is caller-asserted and is
not authenticated by `krino-check`. Host release `0.1` has no execution path
that can legitimately assert `DeviceIsolated`; Check Record v0 (planned in
`record.rs`) fixes `platform = "host-unisolated"` and must fail closed on
`DeviceIsolated` facts rather than rewriting them as host.

### Canonical policy digest

`AcceptancePolicy::digest()` canonicalizes strictly the nine semantic fields
through RFC 8785 JCS (`crate::jcs::canonicalize_value`) and hashes the resulting
UTF-8 bytes with SHA-256. Composition provenance (`composed_from`) and
`rejected_document_policy` are intentionally excluded so distinct layer
combinations yielding identical effective requirements produce the exact same
`policy_digest`.

## Cross-process analysis facts (`krino.analysis-worker-result/0`)

`crates/krino-check/src/facts.rs` defines the cross-process boundary between
isolated analysis/comparison execution and verdict evaluation:

- **Hard bounds (fail closed)**:
  - `MAX_RECORD_TARGETS = 64` (never silently truncated; `> 64` returns
    `FactsErrorKind::TooManyTargets`).
  - `MAX_AXIOMS_PER_TARGET = 32`, `MAX_ASSUMPTIONS_PER_TARGET = 32`,
    `MAX_SORRY_USERS_PER_TARGET = 32`.
  - `MAX_EXPORT_NON_STANDARD_AXIOMS = 128`.
  - `MAX_ANALYSIS_RESULT_BYTES = 3 MiB` (oversized payloads fail closed with
    `FactsErrorKind::ResultTooLarge` on both encoding and decoding).
- **Pre-truncation flags**: `TargetAxiomFacts` records `standard_axioms_used`,
  `has_sorry_ax`, `has_impersonated_standard`, `has_legacy_native`,
  `has_native`, and `has_custom_other` over the full untruncated target closure
  before capping display lists to `32`, along with `any_name_truncated` on
  `assumptions`. `BoundedExportNonStandardAxioms` sets
  `truncated = (total_count > 128) || any_entry_name_truncated` over all
  non-standard axioms declared anywhere in the export.
- **Exhaustive error classification**: `classify_compare_error_kind` maps all
  25 `CompareErrorKind` variants wildcard-free into 14 semantic
  `CompareMismatchKind` variants and 11 non-semantic `CompareUnavailableKind`
  variants; `AnalysisUnavailableKind::from_analysis_error_kind` maps all 8
  `AnalysisErrorKind` variants wildcard-free.
- **Validated constructors**:
  - `AnalysisFacts::from_in_process` and `AnalysisFacts::from_in_process_inputs`
    verify that `seal_digest` equals the recomputed canonical JCS digest of
    `manifest` and that `proof_export.summary()` (`sha256`, `bytes`, `lines`)
    matches `manifest.proof`, rejecting mismatches with
    `FactsErrorKind::SealMismatch`. Because `ExportAnalysis` and
    `ExportComparison` do not embed export digests, the caller must still
    ensure both were computed from `proof_export` and the statement-side export
    of the same sealed handoff.
  - `DualCheckFacts::from_synthesized` verifies checker kinds
    (`CheckerMismatch`) and exit-status consistency (`InconsistentFlags`):
    either checker reporting `Accepted` must have `exit_code == Some(0)`,
    `signal == None`, and `zero_declarations == false`; `con-ron` reporting
    `Declined` must have `exit_code == Some(2)` and `signal == None`.
- **Strict codec**: `AnalysisFacts::from_worker_json_bytes` enforces the 3 MiB
  ceiling, rejects CR bytes, non-canonical JSON, duplicate/unknown/missing
  keys, unknown schemas, out-of-cap lists and text bounds, invalid digests,
  mismatched per-target names (`targets[i].target` must match the rendered
  `seal_binding.targets()[i]`), inconsistent pre-truncation flags, non-truncated
  `export_non_standard_axioms` missing any target's `sorryAx` or non-truncated
  non-standard axiom names, and any `comparison_targets` shape other than the
  three legal whole-run outcomes: all `Match`, all `Unavailable`, or exactly
  one `Mismatch` with every remaining target `AbortedBySiblingFailure` naming
  that failing target and mismatch kind.

## Exhaustive verdict combination table

`evaluate_acceptance(policy, dual, analysis)` requires matching `SealBinding`s
and non-empty targets, then evaluates every target through a wildcard-free
nine-level precedence order:

1. **Cancelled** on either dual-checker or analysis facts ->
   `EvaluationOutcome::Cancelled`.
2. **Invalidated** on either side -> all targets
   `NotEvaluated(SealInvalidated)`.
3. **Runner error or `CombinedVerdict::Error`** -> all targets
   `NotEvaluated(CheckerExecutionError)` (precedes statement mismatch).
4. **`CombinedVerdict::Rejected` / `NotAccepted`** -> all targets
   `NotMet([CheckerRejected])` or `NotMet([CheckerNotAccepted])`, preserving
   `checker_disagreement`.
5. **`CombinedVerdict::ResourceExhausted`** -> all targets
   `NotMet([CheckerResourceExhausted])` with `retryable_with_larger_budget = true`.
6. **Unpinned checker** under `Accepted` or `Declined` (either checker lacks
   matching `pinned_revision` or `verified_binary_sha256`) -> all targets
   `NotMet([UnpinnedChecker])`.
7. **Statement mismatch** (`TargetComparisonFact::Mismatch`) -> target
   `NotMet([StatementMismatch(kind)])`.
8. **Unavailable analysis or comparison** (including sibling fail-fast abort)
   -> target `NotEvaluated(reason, resource_exhausted)`. When both analysis and
   comparison are unavailable, `AnalysisResourceExhausted` takes priority if
   either side exhausted resources; otherwise analysis unavailability precedes
   comparison unavailability.
9. **`Accepted` or `Declined` + pinned checkers + computed analysis + statement
   `Match`** -> evaluates pre-truncation flags (`Block A`, reasons `[6]..=[10]`)
   and checker-specific rules (`[11]..=[16]`).

### Closed `NotMetReason` table (priority order `1..=16`)

| Priority | Variant | Meaning |
| --- | --- | --- |
| 1 | `CheckerRejected` | `con-ron` rejected the proof export |
| 2 | `CheckerNotAccepted` | `leanchecker-paranoid` did not accept the proof export |
| 3 | `CheckerResourceExhausted` | Dual-checker synthesis ended in `ResourceExhausted` |
| 4 | `UnpinnedChecker` | Missing or mismatched pinned revision or pinned binary SHA-256 |
| 5 | `StatementMismatch(CompareMismatchKind)` | Semantic proof/statement disagreement (14 kinds) |
| 6 | `PlatformNotSatisfied` | Execution platform below `policy.require_platform` |
| 7 | `SorryAxPresent` | Target closure depends on `sorryAx` (pre-truncation flag) |
| 8 | `ImpersonatedStandardAxiom` | Target closure depends on a spoofed standard axiom name |
| 9 | `LegacyNativeAxiom` | Target closure depends on `Lean.trustCompiler`, `Lean.ofReduceNat`, or `Lean.ofReduceBool` |
| 10 | `DisallowedStandardAxiom(StandardAxiomKind)` | Target uses a standard axiom absent from `policy.allowed_axioms` |
| 11 | `NativeAxiomPresent` | Target closure depends on a `_native` axiom |
| 12 | `CustomAxiomPresent` | Target closure depends on an ordinary custom axiom |
| 13 | `AssumptionsIncomplete` | Target assumptions list or any assumption name was truncated |
| 14 | `RelativeDisallowedByPolicy` | Policy sets `admit_relative = false` |
| 15 | `ExportDeclinedByOtherDeclaration` | `con-ron` declined on a non-standard declaration outside this target's closure |
| 16 | `CheckerDeclined` | `con-ron` declined and the cause could not be safely attributed |

### Closed `NotEvaluatedReason` table

| Variant | `is_resource_exhausted()` | Trigger |
| --- | --- | --- |
| `SealInvalidated` | `false` | Post-check seal invalidation on dual-checker or analysis side |
| `CheckerExecutionError` | `false` | Runner failure or `CombinedVerdict::Error` |
| `AnalysisResourceExhausted` | `true` | Analysis or comparison worker exhausted time/memory budget or hit `CompareErrorKind::IndexOverflow` |
| `MemoryLimitUnenforcedForLargeExport` | `false` | Large export refused because host lacked an enforced memory limit |
| `AnalysisResultTooLarge` | `false` | Analysis worker payload exceeded `3 MiB` |
| `AnalysisUnavailable` | `false` | Proof-side analysis unavailable for any other reason |
| `ComparisonAbortedBySiblingFailure` | `false` | Fail-fast comparison stopped on an earlier target's semantic mismatch |
| `ComparisonUnavailable` | `false` | Statement comparison unavailable for any of the remaining 10 non-semantic `CompareErrorKind` variants or worker failure |

### `HoldsRelativeTo`, `con-ron` first-hit caveat, and discrepancy boundary

A target receives `TargetAcceptance::HoldsRelativeTo(RelativeToken)` if and only
if all six conditions hold simultaneously:

1. Dual-checker synthesis is `CombinedVerdict::Declined` (which holds exclusively
   for `(con-ron = Declined, leanchecker-paranoid = Accepted)`) with both
   checkers pinned and digest-checked.
2. Statement comparison for the target is `Match`.
3. `Block A` is empty (platform satisfied, no `sorryAx`, no impersonated
   standard axiom, no legacy-native axiom, and every used standard axiom is
   permitted by policy).
4. `con-ron` stderr is not truncated and matches an exact anchored
   `(--verified) t=<digits>.<3 digits>s` `NonStandardAxiom` line whose
   `con-ron`-rendered name matches an assumption in this target's closure.
5. The target's assumption list is complete (`!truncated && !any_name_truncated`).
6. `policy.effective().admit_relative == true`.

Because `con-ron` scans an export sequentially and stops on the first declined
declaration, a multi-target export containing two targets with different custom
axioms (or one clean target alongside an unused custom axiom or `sorryAx`) can
cause `con-ron` to decline on a declaration outside another target's closure.
When the export-wide non-standard axiom list is complete (`!truncated`) and the
declined axiom belongs to the same export outside the target's closure (and,
for `NonStandardAxiom`, the target's assumptions list was not truncated), the
target is classified as `NotMet` with `ExportDeclinedByOtherDeclaration` and
`checker_analyzer_discrepancy = false`.

`checker_analyzer_discrepancy` is evaluated independently of whether a target
lands in Level 7 (`StatementMismatch`), Level 8 (`ComparisonUnavailable` /
`ComparisonAbortedBySiblingFailure`), or Level 9 (`Match`) whenever Level 6 pin
validation passed and proof-side analysis is `Computed`. When Level 6 fails
(`UnpinnedChecker`), `checker_analyzer_discrepancy` remains `false` because
exit status and stderr from an unpinned or unauthenticated binary cannot
witness a pinned-checker/analyzer discrepancy. On Levels 7–9, the flag is set
to `true` only on genuine unexpected disagreements:

- `CombinedVerdict::Accepted` while proof-side analysis reports `has_sorry_ax`,
  `has_impersonated_standard`, `has_native`, or `has_custom_other` (legacy-native
  axioms alone keep `checker_analyzer_discrepancy = false` because `con-ron`
  intentionally exits `0` on them).
- `CombinedVerdict::Declined` with a recognized `NonStandardAxiom`,
  `SorryAxUse`, or `StandardAxiomShapeMismatch` line whose named axiom is absent
  from a complete, non-truncated `export_non_standard_axioms` list.

### Multi-target summary and live vs. stored verdict isolation

Overall acceptance combines target outcomes by strict priority:
`NotMet > NotEvaluated > HoldsRelativeTo > Met`. When every target is `Met` or
`HoldsRelativeTo` (with at least one `HoldsRelativeTo`), `OverallAcceptance::HoldsRelativeTo`
carries the deduplicated, deterministically sorted union of target assumptions.

`MetToken`, `RelativeToken`, `TargetEvaluation`, and `AcceptanceEvaluation`
keep all fields private so external callers cannot mint live policy-met or
relative outcomes directly (enforced by `compile_fail,E0451` doctests).
`StoredTargetAcceptance` and `StoredOverallAcceptance` support one-way
projection (`to_stored()`) for persistence and intentionally provide no
conversion back into live tokens.
