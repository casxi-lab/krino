# Proof analysis and statement comparison

`krino-check` implements trusted proof-side axiom analysis, statement-side
comparison, and minimal proposition and safe-name rendering over format 3.1.0
exports retained in memory (`crates/krino-check/src/analyze.rs`,
`crates/krino-check/src/canon.rs`, `crates/krino-check/src/compare.rs`, and
`crates/krino-check/src/render.rs`). All host checking-bench analysis and
comparison capabilities -- proof-side axiom, `sorryAx`, `_native`,
legacy-native, and standard-axiom transitive canonical digest analysis,
statement-side comparison (including depended-on definitions), bounded safe
proposition rendering, `con-ron` / `con-ron --compare` cross-check tests,
fixed-seed fuzz and property suites, and dual-side memory modeling -- are
implemented and checked; acceptance policy v0, cross-process analysis facts,
and exhaustive verdict evaluation are implemented in `krino-check` (see
[Acceptance policy, verdicts, and check records](policy-record-staleness.md)),
while check record serialization, staleness rules, and execution-free worker
wrapping remain planned.

## Trust boundary and closure separation

All analysis, statement-comparison, and rendering code lives inside
`crates/krino-check` under `#![forbid(unsafe_code)]`, with zero subprocess
spawning, zero dependency on `krino-job`, and zero added third-party crates.
Process-level isolation (running analysis and comparison in an execution-free
worker process on the host and on the device) belongs to downstream host/device
orchestration rather than `krino-check` itself.

`krino-check` keeps two dependency closures explicitly separate and never
shares a traversal between them:

1. **Proof-side axiom closure (`analyze.rs`, implemented).** Starting from one
   requested target declaration, the analyzer walks the target's type and value
   (including `thm.value`), then transitively walks every reached declaration's
   type, `def`/`opaque`/`thm` value, complete inductive block (`types`,
   `ctors`, `recs`, `all`, `induct`, `rule.ctor`, and every
   `rec.rules[i].rhs`), `proj.typeName`, and implicit literal dependencies
   (`Nat` for `natVal`; `Char.ofNat` and `String.ofList` for `strVal`). The
   walk uses explicit heap stacks and visited bitsets (non-recursive) and runs
   independently for each requested target.
2. **Statement-comparison closure (`compare.rs`, implemented).** Starting
   strictly from the target's type (never its proof value),
   `collect_statement_closure` follows `def`/`opaque` values, complete
   inductive blocks (`types`, `ctors`, `recs`, `all`, `induct`, `rule.ctor`,
   and every `rec.rules[i].rhs`), `proj.typeName`, and implicit literal
   dependencies while treating referenced `thm`, `axiom`, and `quot`
   declarations by type only.

## Canonical digest encoding (`krino.canon/0`)

Standard Lean axioms cannot be trusted by constant name alone: an export can
declare `axiom propext : False`, or preserve `propext`'s syntactic type while
replacing `Iff` with a bogus zero-field inductive type. Both pass
`leanchecker-paranoid --from-export` with exit code `0`.

To close both attacks, `crates/krino-check/src/canon.rs` computes versioned,
domain-tagged (`"krino.canon/0\0"`), injective Merkle SHA-256 digests with
distinct per-kind tags (`KIND_LEVEL = 0x02`, `KIND_EXPR = 0x03`,
`KIND_DECL = 0x04`, `KIND_AXIOM_BUNDLE = 0x05`, `KIND_TARGET_TYPE = 0x06`):

- **Name encoding.** Hierarchical names are length-prefixed component lists
  that tag `NameComponent::Str` (`b'S'`) distinctly from `NameComponent::Num`
  (`b'N'`), preventing collisions between `Name.str("1")` and `Name.num(1)` or
  between `Name.str("a.b")` and `Name.str("a").str("b")`.
- **Order independence and non-recursive DAG hashing.** Export-local `NameId`,
  `LevelId`, and `ExprId` indices are never hashed. Universe level parameters
  are mapped to positional `u32` indices from `decl.level_params()`, failing
  closed on duplicate `levelParams` (`DuplicateLevelParam`) or references to
  undeclared `LevelNode::Param` (`UndeclaredLevelParam`). Within each
  declaration, expressions and universe levels are hashed bottom-up with
  explicit stacks and per-declaration memoization so shared DAGs remain linear
  in node count per declaration, subject to the worst-case boundaries noted
  under Guarantees and non-guarantees (`AnalysisCtx::validated_decls` and
  `CompareCtx`'s per-side validation bitsets cache validated declarations across
  targets within a single call while pruning ground subtrees in `O(1)` via
  `LevelParamMask`).
- **Alpha-equivalence and semantic fields.** Expression digests ignore binder
  names, `binderInfo`, and `letE.nondep`; declaration digests ignore the
  non-semantic mutual-recursion `all` list on `def`/`opaque`/`thm` and treat
  referenced `thm` declarations by type only. Declaration digests include
  `levelParams` arity, canonical type, kind tag, `quot` kind, `def` value and
  `hints`, `opaque` value, and full `inductive` block metadata (`types`,
  `ctors`, `recs`, `all`, `numParams`, `numIndices`, `numNested`, `isRec`,
  `isReflexive`, `induct`, `cidx`, `numFields`, `numMotives`, `numMinors`, `k`,
  and every `rec.rules[i].{ctor, nfields, rhs}`).
- **Transitive bundle ordering.** Every dependency transitively reached from
  the axiom's type is sorted by component-wise canonical name order using a
  single non-recursive pre-order trie rank table (`NameRanks`), then hashed
  with the axiom's own canonical declaration digest.

### Pinned standard-axiom digests (Lean 4.37.1)

The three standard axioms are matched only when **both** the exact canonical
constant name and the transitive `krino.canon/0` bundle digest match the
compiled constants in `crates/krino-check/src/analyze.rs`:

| Standard axiom | Constant | Transitive type-closure dependencies | `krino.canon/0` SHA-256 digest (Lean 4.37.1) |
| --- | --- | --- | --- |
| `propext` | `STD_PROPEXT_DIGEST` | `Eq`, `Eq.rec`, `Eq.refl`, `Iff`, `Iff.intro`, `Iff.rec` | `76ba9c6266db41a5322c3b1d06d4a99e4c83125b14262d90492a44677a3be987` |
| `Classical.choice` | `STD_CLASSICAL_CHOICE_DIGEST` | `Nonempty`, `Nonempty.intro`, `Nonempty.rec` | `1428851423ad42304a5e0a6710662ca718efe7a377312ea5d53340ed2cee5cfd` |
| `Quot.sound` | `STD_QUOT_SOUND_DIGEST` | `Eq`, `Eq.rec`, `Eq.refl`, `Quot`, `Quot.mk` | `61bb9443c5d90079af7a344540c50dfb36b8243080d43071e89a493409629364` |

Pinned-toolchain integration testing (`crates/krino-check/tests/leanexport_analyze.rs`)
verifies that each standard axiom produces one identical canonical digest
across all Lean 4.37.1 exports and matches `expected_standard_axiom_digest`.
When the pinned Lean release changes, these three digests are re-verified
alongside `toolchain/lean.toml`.

## Axiom classification

Every `DeclKind::Axiom` reached in a target's proof-side axiom closure is
assigned exactly one `AxiomClass`, sorted deterministically by canonical name
order:

| Class | Matching rule | Notes |
| --- | --- | --- |
| `AxiomClass::Standard(kind)` | Exact name (`propext`, `Classical.choice`, `Quot.sound`) **and** transitive `krino.canon/0` digest matches compiled constant | Only class permitted by `TargetAxiomAnalysis::has_only_standard_axioms()` |
| `AxiomClass::SorryAx` | Exact name `sorryAx` | Populates `SorryAxReport` listing every declaration in the target's closure whose own type, value, or recursor rule `rhs` directly references `sorryAx` (including `proj.typeName`, computed by an `O(E)` topological bottom-up pass so shared DAG nodes attribute every direct user accurately). Targeting `sorryAx` itself yields an empty `direct_users` list, and inductive-block metadata links pull declarations into the closure without counting as expression-level direct users |
| `AxiomClass::Native` | Any text component equals `"_native"` (e.g. `foo._native.native_decide.ax_1_1`, `foo._native.decide.ax_1_1`, `foo._native.bv_decide.ax_1`) | **Report-only classification, never an allowlist.** Carries each axiom's transitive `krino.canon/0` bundle digest via `AxiomRecord::canonical_digest()` and `TargetAxiomAnalysis::native_records()` (`NativeAxiomRecord`, alongside `native()`). Proofs depending on `_native` axioms rest on the Lean compiler / external decision procedures; substring near-misses such as `my_native` or `_native_like` are classified as `Other`, not `Native` |
| `AxiomClass::Other { impersonated_standard, legacy_native }` | All remaining axioms | Carries each axiom's transitive `krino.canon/0` bundle digest in both `AxiomRecord::canonical_digest()` and `OtherAxiomRecord::canonical_digest()`; sets `impersonated_standard = true` when a standard name's canonical digest disagrees with the pinned constant; sets `legacy_native = true` for `Lean.trustCompiler`, `Lean.ofReduceNat`, and `Lean.ofReduceBool` |

Every non-`sorryAx` axiom (`Standard`, `Native`, and `Other`) carries its
transitive `krino.canon/0` bundle digest (`AxiomRecord::canonical_digest()` is
`None` only for `SorryAx`). In addition to per-target results,
`ExportAnalysis::export_declared_non_standard_axioms()` returns every
`DeclKind::Axiom` declared anywhere in the proof-side export other than genuine
digest-matched standard axioms (explicitly including `sorryAx`, `_native`,
legacy-native, impersonated standard, and ordinary custom axioms), sorted in
canonical component-wise name order.

### Legacy native axioms and downstream acceptance policy

On Lean 4.37.1, both `leanchecker-paranoid --from-export` and `con-ron` exit
with status `0` on exports declaring `Lean.trustCompiler`, `Lean.ofReduceNat`,
or `Lean.ofReduceBool`. Only `krino-check`'s proof-side analyzer flags them as
`AxiomClass::Other { impersonated_standard: false, legacy_native: true }`.
Downstream acceptance-policy evaluation must explicitly combine checker
verdicts with `TargetAxiomAnalysis` and `ExportComparison` and reject (or apply
explicit policy to) any proof whose axiom list contains non-standard axioms --
including `legacy_native`, `impersonated_standard`, `Native`, `SorryAx`, and
ordinary custom `Other` axioms -- rather than accepting on checker exit code
`0` alone.

### Separating "axiom-free" from "uncomputed" and fail-closed errors

`AnalysisState` separates `AnalysisState::Uncomputed` from
`AnalysisState::Computed(ExportAnalysis)` at the type level, and
`ComparisonState` similarly separates `ComparisonState::Uncomputed` from
`ComparisonState::Computed(ExportComparison)`. An analyzed target with zero
axioms in its closure produces `Ok` with `is_axiom_free() == true` and empty
classification lists; any loading, target-validation, level-parameter,
structural, or comparison failure returns `Err` and never produces a default
pass or empty axiom summary.

## Statement comparison

`crates/krino-check/src/compare.rs` compares a proof-side `ParsedExport`
against an independently elaborated statement-side `ParsedExport` (or loads
both in a single digest-verified pass from a sealed `CheckedHandoff` via
`compare_handoff`). Every completed `ExportComparison` records its
`ComparisonScope`:

- `ComparisonScope::AllManifestTargets` (`compare_handoff`): verified every
  target listed in the sealed manifest.
- `ComparisonScope::AllExportTargets` (`compare_exports`): verified that both
  exports have non-empty, identical target lists and compared every target.
- `ComparisonScope::SelectedTargets` (`compare_export_targets`): verified only
  an explicit non-empty caller-supplied subset so partial checks can never be
  mistaken for full manifest verification.

### Deterministic check order

1. **Target-list and handoff preconditions.** Reject empty target lists
   (`EmptyTargets`), invalid names (`InvalidTarget`), duplicates
   (`DuplicateTarget`), mismatched proof/statement target lists
   (`TargetListMismatch`), or a handoff without a statement-side export
   (`MissingStatementExport`).
2. **Per-target declaration checks.** For each target in order:
   - Require the target to exist and be declared on both sides
     (`MissingTarget`).
   - Require `DeclKind::Thm` on both sides (`TargetKindMismatch`).
   - Require the statement-side theorem's `value` expression to directly
     contain `ExprNode::Const { name: sorryAx, .. }` (`StatementNotAHole`),
     computed in `O(E)` without hardcoding Lean 4.37.1's labeled-`sorryAx`
     wrapper syntax. A statement-side theorem that only references `sorryAx`
     indirectly via a helper `def`, or only inside its `ty`, is rejected.
   - Validate `levelParams` uniqueness and declarations on both target
     declarations (`DuplicateLevelParam`, `UndeclaredLevelParam`).
   - Require matching `levelParams` arity (`TargetLevelParamsMismatch`) and
     alpha-equivalent target types (`TargetTypeMismatch`).
3. **Statement-comparison closure and shared constant comparison.** Compute the
   statement-comparison closure (`collect_statement_closure`) from `target.ty`
   on both exports, map both exports' constant names into a unified structural
   `JointNames` trie (never rendered strings or single-side `NameRanks`), and
   validate `levelParams` on every declaration in both closures in
   deterministic order (shared constants first, then proof-only, then
   statement-only, with each group sorted by `JointNames` rank). Then:
   - Compare **all shared constants in canonical name order first** so a
     tampered or hollowed-out shared definition reports its exact cause before
     any extra transitive dependency it pulled in (per-target errors carry both
     `CompareError::target()` identifying the failing target and
     `CompareError::subject()` identifying the failing constant; list-level
     precondition errors leave `target()` as `None`; once a shared constant
     passes under one target in a multi-target call, its `JointNameId` bit is
     recorded in `verified_shared` so later targets skip re-checking it while
     still reporting their own `compared_dep_count`): declaration kind
     (`DepKindMismatch`), `levelParams` arity (`DepLevelParamsMismatch`), type
     (`DepTypeMismatch`), `def` value (`DefValueMismatch`) **before** `def`
     reducibility hints (`DefHintsMismatch`), `opaque` value
     (`OpaqueValueMismatch`), complete `inductive` block metadata and every
     `rec.rules[i].{ctor, nfields, rhs}` (`InductiveMismatch`), `quot` kind
     (`QuotKindMismatch`), and `thm`/`axiom` type-only. Non-semantic `all`
     lists on `def`/`opaque`/`thm` are ignored; `inductive.all` is compared.
     Literals (`NatVal`, `StrVal`) are compared strictly by content, never by
     export-local `LitId`.
   - Run the defensive set-difference invariant check (`DepOnlyInProof` /
     `DepOnlyInStatement`), which is unreachable end-to-end once identical
     roots and identical shared declarations have passed and is verified by
     direct unit tests.

### Ground vs. parametric union-find and fail-fast state discard

Proof-side and statement-side `NameId`, `ExprId`, and `LevelId` values are
wrapped in distinct compile-time newtypes inside `compare.rs` so indices from
the two exports cannot be mixed. Structural expression and universe-level
equality runs non-recursively with two separate `EpochUnionFind` tables:

- **Ground subtrees** (verified to contain no `LevelNode::Param` via
  `LevelParamMask`) share a persistent `EpochUnionFind` across declarations and
  targets within one comparison call. Because each non-trivial expansion merges
  two equivalence classes, total ground expansions across the entire call are
  bounded strictly linearly by `<= proof.expr_count() + stmt.expr_count()` (and
  `<= proof.level_count() + stmt.level_count()` for universe levels), even on
  adversarial DAGs containing multiple un-interned identical copies per layer.
- **Parametric subtrees** use a separate `EpochUnionFind` that is reset in
  `O(1)` via epoch increment before every declaration pair (`reset_param_memo`).
  A shared parametric subexpression or level validated under one declaration's
  `levelParams` can therefore never leak into another declaration with a
  different `levelParams` order.
- **Fail-fast state discard.** On the first mismatch anywhere in a target or
  dependency, `compare_exports`, `compare_export_targets`, and
  `compare_handoff` immediately return `Err(CompareError)` and drop
  `CompareCtx` together with all union-find tables. Speculative unions from a
  failed comparison can never be observed or reused by any subsequent target.

### Both-sides `sorry` responsibility boundary

When the proof side itself leaves a target theorem as `sorry` (such as
`corpus/core/unfinished.lean`'s `later`) or depends on a `def` written `:= sorry`
whose line number did not shift during statement rewriting, both the proof and
statement exports state the exact same theorem and identical depended-on
definitions. Statement comparison therefore returns `CompareOutcome::Match`,
while proof-side axiom analysis (`analyze.rs`) catches `sorryAx` and lists the
offending target or `def` in `SorryAxReport::direct_users()`.

## Minimal proposition and safe-name rendering

`crates/krino-check/src/render.rs` produces deterministic, safe, bounded text
for diagnostics and downstream check records:

- **Safe name rendering.** Escaping matches `con-ron`'s `display_unsafe_char`
  set (`is_display_unsafe_char`) and follows Lean 4.37.1's finite
  `isIdFirst`/`isIdRest` (`Init/Meta/Defs.lean`) identifier ranges
  (`is_display_id_shaped`), covering C0 controls, `0x7F..=0xA0`, soft hyphen,
  Arabic/Syriac/Mongolian format controls, Unicode whitespace, Bidi override
  and isolate controls (`U+202A..=U+202E`, `U+2066..=U+2069`), BOM, interlinear
  annotations, Kaithi/Egyptian/Shorthand/Musical format chars, and Tag
  characters, while rejecting invisible fillers (`U+3164`), Cyrillic/RTL
  scripts, and non-Lean identifier glyphs (`U+03BB` lambda, `U+03A0`, `U+03A3`,
  `U+00D7`, `U+00F7`, superscript `U+00B2`) from bare printing and allowing
  Lean identifier suffixes such as `?` and `!` (`List.get?`). Greek and other
  Lean letter-like characters (such as Greek capital omicron `U+039F` vs. Latin
  `O`) can still print bare; rendered proposition text is strictly for human
  display, and structural comparison and canonical digests remain the sole
  basis for equivalence. Compared with `con-ron`'s standalone
  name printer, `krino`'s renderer intentionally adds two disambiguation rules
  for embedded proposition display: (1) single-segment names equal to the 8
  proposition keywords (`Prop`, `Type`, `Sort`, `fun`, `forall`, `let`, `in`,
  `proj`) are wrapped in guillemets, and (2) names whose root component is
  numeric (`NameComponent::Num(n)`) are prefixed with `[anonymous].`. Below,
  `\u{00AB}`, `\u{00BB}`, and `\u{2026}` denote the actual Unicode guillemet
  and ellipsis characters themselves (distinct from literal `\u{XXXX}` escape
  sequences emitted inside quoted segments). Non-identifier segments
  (`!is_display_id_shaped`, including numeric-looking strings, dots, `#`,
  spaces, and unsafe characters) and those 8 single-segment keywords are
  wrapped in guillemets (`\u{00AB}...\u{00BB}`) with `\\` and uppercase
  `\u{XXXX}` escapes (including `\u{00BB}` for closing guillemets and
  `\u{0022}` for `"` inside `StrVal`) so constants cannot visually spoof
  built-in syntax (`\u{00AB}Prop\u{00BB}` vs `Prop`, `\u{00AB}Type\u{00BB}` vs
  `Type`). Names whose root component is numeric (`NameComponent::Num(n)`) are
  prefixed with `[anonymous].` (e.g. `[anonymous].5`, `[anonymous].1`) across
  standalone names, constants, and universe level parameters so root numeric
  constants never collide with `natVal` literals (`5`), `Name.str("5")`
  (`\u{00AB}5\u{00BB}`), `Name.str("[anonymous]").num(5)`
  (`\u{00AB}[anonymous]\u{00BB}.5`), or numeric universe levels (`1`), and
  `Name.str("a.b")` (`\u{00AB}a.b\u{00BB}`) never collides with
  `Name.str("a").str("b")` (`a.b`). Dotted target strings rendered for
  missing/duplicate target errors split decimal segments matching `u64` into
  `NameComponent::Num` (matching `ParsedExport::resolve_target`), falling back
  to `NameComponent::Str` if a decimal segment overflows `u64`. Names are
  capped at `MAX_RENDERED_NAME_CHARS = 512` scalar values with atomic escape
  writes (never cutting a `\u{XXXX}` escape mid-sequence, and dropping all
  remaining output once the cap is exceeded) and an exact
  `\u{2026}[N more characters]` suffix counting omitted input characters. Note
  one intentional boundary matching `con-ron`'s `display_acc_component`
  accounting: when a quoted segment's opening guillemet plus escaped body fills
  all `cap` characters so only the closing guillemet (which carries 0 raw input
  characters) does not fit (for example, a 511-character quoted constant name
  at cap `512` or a 63-character quoted binder name at cap `64`),
  `BoundedText::is_truncated()` is `true`, `BoundedText::omitted_chars()` is
  `0`, and the rendered suffix is `\u{2026}[0 more characters]`. Callers must
  always inspect `is_truncated()` rather than `omitted_chars() > 0`.
- **Disambiguated binder rendering and proposition cap.** `render_expr_bounded`
  formats every bound variable as `<safe_binder>#<depth>` with `#<depth>`
  outside guillemets (each binder name capped individually at `64` characters,
  while constant names inside propositions are bounded by the overall
  `4096`-character proposition cap), so shadowed binders (e.g. `forall (x#0 : T),
  (forall (x#1 : T), ...)`) remain unambiguous and syntactically disjoint from
  every constant name (including `False` and a constant literally named
  `False#0`, which renders as `\u{00AB}False#0\u{00BB}`). Binder scopes resolve
  `ty` and `letE.value` outside the new binder and `body` inside it.
  Proposition text stops expanding immediately at
  `MAX_RENDERED_PROPOSITION_CHARS = 4096` scalar values with
  `\u{2026}[truncated]`, preventing exponential output blowup on shared DAGs.
  Because proposition rendering stops early without walking the remaining DAG,
  `BoundedText::omitted_chars()` reports `0` even when `is_truncated()` is
  `true`; callers must always check `is_truncated()` to detect truncation.
  Standalone rendering is exposed via `render_target_proposition(export,
  target) -> Result<RenderedProposition, RenderError>`.
- **Human-display-only caveat.** Rendered proposition text is strictly for
  human display and diagnostics and may be truncated at 4,096 characters.
  Statement equivalence is decided solely by structural comparison in
  `compare.rs`, never by comparing rendered strings.
- **`target_type_digest` caveat for downstream policy.**
  `RenderedProposition::target_type_digest()` hashes only the target's
  `levelParams` arity and canonical type expression under the dedicated
  `krino.canon/0` domain tag `KIND_TARGET_TYPE = 0x06` (disjoint from
  `KIND_DECL = 0x04` and `KIND_AXIOM_BUNDLE = 0x05`). It intentionally excludes
  depended-on definitions; downstream acceptance policy must **never** treat
  `target_type_digest` alone as a standalone statement identity without a
  completed `ExportComparison` (`CompareOutcome::Match`).

## Interface

Downstream host/device orchestration calls `analyze_handoff_proof` and
`compare_handoff` over the same verified `CheckedHandoff` (or `analyze_export`
and `compare_exports` over retained `ParsedExport`s):

```rust,no_run
use krino_check::analyze::{AnalysisState, analyze_handoff_proof};
use krino_check::compare::{CompareOutcome, ComparisonScope, ComparisonState, compare_handoff};
use krino_check::export::ExportLimits;
use krino_check::seal::CheckedHandoff;

fn evaluate_handoff(handoff: &CheckedHandoff) -> Result<(AnalysisState, ComparisonState), String> {
    let limits = ExportLimits::default();
    // Extract any rendered axiom or `sorryAx` direct-user names needed for
    // downstream records (via `render_name_bounded(&proof_export, id)`) before
    // dropping `proof_export`, because `NameId` values belong to the
    // `ParsedExport` that produced them. Dropping `proof_export` before
    // `compare_handoff` keeps peak memory to two exports rather than three.
    let (proof_export, analysis) =
        analyze_handoff_proof(handoff, limits).map_err(|e| e.to_string())?;
    drop(proof_export);
    let comparison = compare_handoff(handoff, limits).map_err(|e| e.to_string())?;
    assert_eq!(comparison.scope(), ComparisonScope::AllManifestTargets);
    assert!(comparison.targets().iter().all(|t| t.outcome() == CompareOutcome::Match));
    Ok((AnalysisState::Computed(analysis), ComparisonState::Computed(comparison)))
}
```

## Rejection tables

### `AnalysisErrorKind`

| Error kind | Trigger condition | End-to-end reachability |
| --- | --- | --- |
| `EmptyTargets` | Empty target slice passed to `analyze_export_targets` (or empty `export.targets()`) | Reachable via `analyze_export_targets` |
| `InvalidTarget` | Target name fails `is_valid_target_name` | Reachable via `analyze_export_targets` |
| `DuplicateTarget` | Duplicate target name in `analyze_export_targets` | Reachable via `analyze_export_targets` |
| `MissingTarget` | Target absent from name table or present as a non-declared name (e.g. binder/level param) | Reachable via `analyze_export_targets` |
| `DuplicateLevelParam` | Reachable declaration (or any exported axiom named `propext`, `Classical.choice`, or `Quot.sound`, or any declaration in its type-dependency closure, even if unreachable from the target) repeats a name in `levelParams` | Reachable on valid format 3.1.0 exports |
| `UndeclaredLevelParam` | Reachable declaration (or any exported axiom named `propext`, `Classical.choice`, or `Quot.sound`, or any declaration in its type-dependency closure, even if unreachable from the target)'s `ty`, `value`, or `rec.rules[i].rhs` references a `LevelNode::Param` absent from `levelParams` | Reachable on valid format 3.1.0 exports |
| `ExportLoad(ExportLoadErrorKind)` | `analyze_handoff_proof` fails single-pass digest-verified proof loading from `CheckedHandoff` (diagnostic message bounded to `512` characters with `\u{XXXX}` unsafe-char escaping via `truncate_diagnostic_text`); see [Export and sealing](export-sealing.md#single-pass-handoff-load-rejection-table) | Reachable via `analyze_handoff_proof` |
| `UndeclaredConstant` | Constant or implicit literal dependency missing from `ParsedExport::decl` | Defensive invariant (unreachable on exports constructed by `parse_export_stream`, which validates constant and implicit literal closure; error-kind mapping and root-constant lookup are unit-tested directly) |

### `CompareErrorKind`

| Error kind | Trigger condition | End-to-end reachability |
| --- | --- | --- |
| `EmptyTargets` | Empty target slice on `compare_export_targets` (defensive guard on `compare_exports`, since `parse_export_stream` already rejects empty targets) | Reachable via `compare_export_targets` |
| `InvalidTarget` | Target name fails `is_valid_target_name` in `compare_export_targets` | Reachable |
| `DuplicateTarget` | Duplicate target name in `compare_export_targets` | Reachable |
| `TargetListMismatch` | `proof.targets()` and `statement.targets()` differ in length, names, or order | Reachable |
| `MissingStatementExport` | `compare_handoff` called on a `CheckedHandoff` with no statement-side export | Reachable |
| `MissingTarget` | Target absent or undeclared in either proof or statement export | Reachable |
| `TargetKindMismatch` | Target declaration is not `DeclKind::Thm` on either side | Reachable |
| `StatementNotAHole` | Statement-side target theorem's `value` does not directly contain `Const(sorryAx, _)` | Reachable |
| `DuplicateLevelParam` | Target or any declaration in either statement closure repeats a `levelParams` name (diagnostic message prefixed with `proof:` or `statement:`) | Reachable |
| `UndeclaredLevelParam` | Target or any declaration in either statement closure references an undeclared `LevelNode::Param` (diagnostic message prefixed with `proof:` or `statement:`) | Reachable |
| `TargetLevelParamsMismatch` | Target `levelParams` counts differ | Reachable |
| `TargetTypeMismatch` | Target theorem types differ structurally | Reachable |
| `DepKindMismatch` | Shared statement-closure constant has different declaration kinds | Reachable |
| `DepLevelParamsMismatch` | Shared statement-closure constant has different `levelParams` counts | Reachable |
| `DepTypeMismatch` | Shared statement-closure constant has differing types | Reachable |
| `DefValueMismatch` | Shared `def` has differing `value` (checked before `hints`) | Reachable |
| `DefHintsMismatch` | Shared `def` has identical `value` but differing `ReducibilityHints` | Reachable |
| `OpaqueValueMismatch` | Shared `opaque` has differing `value` | Reachable |
| `InductiveMismatch` | Shared `inductive` type, ctor, or recursor differs in metadata, block tables, or `rec.rules[i]` | Reachable |
| `QuotKindMismatch` | Shared `quot` has differing `QuotKind` | Reachable |
| `ExportLoad(ExportLoadErrorKind)` | `compare_handoff` fails single-pass digest-verified loading from `CheckedHandoff` (diagnostic message prefixed with `proof:` or `statement:` and bounded to `512` characters with `\u{XXXX}` unsafe-char escaping via `truncate_diagnostic_text`) | Reachable |
| `DepOnlyInProof` | Dependency appears only in proof statement closure after all shared constants match | Defensive invariant (unreachable end-to-end; directly unit-tested in `compare.rs`) |
| `DepOnlyInStatement` | Dependency appears only in statement closure after all shared constants match | Defensive invariant (unreachable end-to-end; directly unit-tested in `compare.rs`) |
| `UndeclaredConstant` | Referenced constant or implicit literal missing from `ParsedExport` | Defensive invariant on `parse_export_stream` outputs (directly unit-tested in `compare.rs`) |
| `IndexOverflow` | Combined proof and statement name, expr, or level table counts exceed `u32::MAX` | Defensive invariant (unreachable under the 256 MiB stream cap; directly unit-tested in `compare.rs`) |

### `RenderErrorKind`

| Error kind | Trigger condition | End-to-end reachability |
| --- | --- | --- |
| `MissingTarget` | Target `NameId` is not declared in `ParsedExport` when calling `render_target_proposition` | Reachable via `render_target_proposition` |
| `DuplicateLevelParam` | Target declaration repeats a name in `levelParams` | Reachable via `render_target_proposition` |
| `UndeclaredLevelParam` | Target declaration's type references a `LevelNode::Param` absent from `levelParams` | Reachable via `render_target_proposition` |

## Guarantees and non-guarantees

- **Guaranteed:**
  - Single-pass `CheckedHandoff` loading (`analyze_handoff_proof`,
    `compare_handoff`) verifies manifest digests, byte lengths, line counts,
    and headers over the exact streams parsed into `ParsedExport`.
  - Per-target independence: an unused axiom declared in the same export file
    never pollutes another target's `TargetAxiomAnalysis`, and partial target
    comparisons carry `ComparisonScope::SelectedTargets`.
  - Proof-side closure matches Lean 4.37.1's `Lean.collectAxioms` across all
    seven frozen core corpus theorems and `unfinished/later`, and additionally
    covers recursor-rule `rhs`, full inductive blocks, `quot` types,
    `proj.typeName`, and implicit `natVal`/`strVal` dependencies.
  - Statement comparison verifies target theorem types and every transitively
    depended-on definition (`def` value and hints, `opaque` value, full
    `inductive` blocks and recursor rules, `quot` kind, and `thm`/`axiom`
    types) using non-recursive traversal, linear ground union-find equivalence,
    per-declaration parametric memo reset, and fail-fast state discard.
  - Safe name and proposition rendering escapes every `display_unsafe_char`
    range with zero raw control or Bidi override leaks and strict character
    bounds (`512` / `4096`).
- **Not guaranteed:**
  - **Line-shifted `sorry` or `panic!` definitions.** Statement-side proof-body
    rewriting replaces multi-line theorem proofs with `:= sorry` without
    preserving line counts. If a depended-on `def` placed *after* a rewritten
    multi-line theorem contains `sorry` or `panic!`, its source line shifts,
    changing Lean's embedded position tag or `mkPanicMessageWithDecl` string;
    statement comparison fails closed with `DefValueMismatch`.
  - **Auxiliary-name stability under `set_option Elab.async false`.** Statement
    comparison relies on Lean's default elaboration settings (`Elab.async`)
    preserving theorem-signature and helper auxiliary names (`_proof_N`,
    `match_N`) when theorem bodies are rewritten to `sorry`; disabling
    `Elab.async` in user source may renumber auxiliary names and fail closed.
  - **First-difference ordering on cascading reducibility heights.** Because
    shared constants are compared in deterministic component-wise canonical
    name order, modifying a root `def` can alter the `regular(h)` reducibility
    height of a lexicographically earlier wrapper `def`, causing comparison to
    report `DefHintsMismatch` on the wrapper before reaching the root `def`.
  - **Five adversarial worst-case complexity boundaries** rely on enclosing job
    time and memory budgets rather than strict linear time in export size:
    (1) deeply nested hierarchical names whose full component chains are
    encoded on each constant/projection occurrence; (2) canonical digest
    encoding of an inductive block of `B` members, which hashes the block's
    member lists once per member declaration (`O(B^2)`); (3) many distinct
    declarations sharing one large expression DAG that contains universe level
    parameters, where each declaration hashes or compares the shared parametric
    DAG under its own `levelParams` positional mapping; (4) many distinct
    targets in one export whose closures overlap heavily, where each target
    performs its own independent closure traversal (while `AnalysisCtx::validated_decls`,
    `CompareCtx`'s ground union-find, and `CompareCtx::verified_shared` still
    reuse already-validated declarations and ground equivalences across
    targets); and (5) an export reaching `A` distinct non-`sorryAx` axioms,
    where `canonical_axiom_bundle_digest` allocates fresh per-axiom visited
    tables and computes each axiom's transitive dependency digests
    independently (`O(A * export_size)` worst-case time/allocation when many
    axioms share a large type-dependency subgraph).
  - **The 256 MiB stream cap alone does not bound peak memory to a small
    multiple of raw input bytes.** Adversarial format 3.1.0 inputs (such as
    minimal `24 B/expr` lines, `27 B` empty-string `strVal` lines, or
    `43 B/name` distinct numeric names on both sides) can exceed `1.2 GiB` to
    `2.7 GiB` (and higher for chained names) in memory under
    `MAX_EXPORT_BYTES = 256 MiB`; enclosing host and device jobs must enforce
    a hard worker memory limit and report resource-budget exhaustion rather
    than emitting a check conclusion when that limit is exceeded.
  - On a mutable host filesystem, `analyze_handoff_proof` and `compare_handoff`
    inherit the host-side TOCTOU boundary documented in
    [Export and sealing](export-sealing.md).
  - `analyze.rs`, `compare.rs`, and `render.rs` produce structured facts and do
    not evaluate an acceptance policy verdict directly; policy resolution and
    verdict evaluation live in `policy.rs`, `facts.rs`, and `verdict.rs` (see
    [Acceptance policy, verdicts, and check records](policy-record-staleness.md)).

## Cross-check against `con-ron`

`crates/krino-check/tests/leanexport_conron_crosscheck.rs` cross-checks
`krino-check`'s proof-side axiom analyzer and statement-side comparator
directly against the pinned `con-ron --verified --jobs=1` (proof-side export)
and `con-ron --verified --jobs=1 --compare` (challenge statement export first,
solution proof export second) binaries on `ubuntu-24.04-arm` CI across all 29
reference samples (7 core corpus theorems with both single-target and
dual-target axiom/comparison runs on `quotient.lean` and `numbers.lean`,
`unfinished.lean`, 8 inline axiom samples, 3 generated format 3.1.0 samples,
and 10 inline statement-comparison samples). `Lean.collectAxioms` parity is
checked on the 8 core-corpus rows and the 10 inline statement-comparison rows.

### Non-equivalence summary

`krino-check` and `con-ron` / `con-ron --compare` are **not** if-and-only-if
equivalent. Five primary documented divergences (plus the both-sides `sorry`
boundary noted below) distinguish them:

1. **Three legacy-native axioms (`Lean.trustCompiler`, `Lean.ofReduceNat`,
   `Lean.ofReduceBool`).** Both `con-ron` and `leanchecker-paranoid` exit `0`
   and accept exports containing these axioms. `krino-check` classifies them as
   `AxiomClass::Other { impersonated_standard: false, legacy_native: true }` so
   downstream acceptance policy must reject them instead of relying on checker
   exit codes alone.
2. **Unused custom axiom in a multi-declaration export (`unused_ax` alongside
   clean `ok_thm`).** `con-ron` scans every declaration in the export file and
   declines with exit `2`. `krino-check` computes per-target dependency
   closures, so `ok_thm` reports `Empty` (axiom-free) while targeting
   `unused_ax` directly reports `Other[unused_ax]`.
3. **Hollowed-out depended-on `def` (`def helper_val := sorry` on statement
   side).** `con-ron --compare` treats a `sorry` definition as a justifiable
   hole and exits `0` (`def helper_val justified by the solution`).
   `krino-check` compares shared statement-closure definitions (`def` value
   before `hints`) and rejects with `DefValueMismatch(helper_val)`.
4. **Mutated `opaque` value (`opaque secret_num := 42` vs `:= 99`).**
   `con-ron --compare` ignores `opaque` values and exits `0`. `krino-check`
   compares `opaque` values structurally and rejects with
   `OpaqueValueMismatch(secret_num)`.
5. **Non-hole statement theorem (`exact_thm` left proved without `sorry` on the
   statement side).** `con-ron --compare` exits `0` with `0 axioms justified by
   the solution`. `krino-check` requires every statement-side target theorem's
   value to directly contain `sorryAx` and rejects with
   `StatementNotAHole(exact_thm)`.

These five items are the primary documented divergences, not an exhaustive
enumeration: on both-sides `sorry` inputs (rows 8 and 28 in the matrix below),
`krino-check` separates concerns so statement comparison returns `Match` (the
two sides agree) while proof-side axiom analysis rejects via
`AxiomClass::SorryAx`, whereas `con-ron --compare` checks the solution first
and exits `2` (`sorryAx`).

In addition, standalone name rendering in `render.rs` matches `con-ron`'s
`display_unsafe_char` set (`253` scalar values) and Lean 4.37.1's finite
`isIdFirst`/`isIdRest` identifier ranges (`935`/`981` scalar values), while
intentionally adding two disambiguation rules for embedded proposition text:
single-segment names equal to the 8 proposition keywords (`Prop`, `Type`,
`Sort`, `fun`, `forall`, `let`, `in`, `proj`) are wrapped in guillemets, and
names whose root component is numeric (`NameComponent::Num`) are prefixed with
`[anonymous].`.

### 29-sample cross-check matrix (Lean 4.37.1)

Timings in the matrix come from a single hosted `ubuntu-24.04-arm` CI run
(`--exact --test-threads=1 --nocapture`), reporting `con-ron`'s self-reported
`t=` duration where emitted (on exit 1/2 decline and reject lines) together
with direct `std::time::Instant` wall-clock `ms` around each `con-ron`
invocation (avoiding coarse polling quantization). A `-` cell means that column
does not apply to that sample (proof-only axiom samples do not have a
statement-side export).

| # | Sample | Target | `krino-check` axioms | `krino-check` compare | `con-ron` (proof) | `con-ron --compare` | Notes |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 1 | `core_induction` | `total_append` | `Standard[Classical.choice,Quot.sound,propext]` | `Match` | `exit 0` (`215 ms`) | `exit 0` (`256 ms`) | Core corpus; 62/62 deps aligned |
| 2 | `core_indexed` | `Vec.length_toList` | `Empty` | `Match` | `exit 0` (`39 ms`) | `exit 0` (`79 ms`) | Core corpus; 66/66 deps aligned |
| 3 | `core_quotient_equiv` | `Same.equivalence` | `Standard[Classical.choice,Quot.sound,propext]` | `Match` | `exit 0` (`232 ms`) | `exit 0` (`272 ms`) | Single- and dual-target axiom + compare |
| 4 | `core_quotient_shift` | `Difference.shift` | `Standard[Classical.choice,Quot.sound,propext]` | `Match` | `exit 0` (`217 ms`) | `exit 0` (`257 ms`) | Single-target timing (`3.56 MiB` single / `3.96 MiB` dual proof) |
| 5 | `core_numbers_mersenne` | `factors_of_mersenne_67` | `Empty` | `Match` | `exit 0` (`39 ms`) | `exit 0` (`78 ms`) | Single- and dual-target axiom + compare |
| 6 | `core_numbers_remainder` | `remainder` | `Empty` | `Match` | `exit 0` (`58 ms`) | `exit 0` (`97 ms`) | Single- and dual-target; 142/142 deps |
| 7 | `core_recursion` | `euclid_zero` | `Standard[Quot.sound,propext]` | `Match` | `exit 0` (`64 ms`) | `exit 0` (`106 ms`) | Core corpus; 147/147 deps aligned |
| 8 | `unfinished_later` | `later` | `SorryAx[direct:later]` | `Match` | `exit 2` (`sorryAx`, `t=0.068s`, `73 ms`) | `exit 2` (`sorryAx`, `t=0.070s`, `75 ms`) | Both-sides `sorry`; analyzer catches |
| 9 | `native_decide` | `uses_native` | `Native[uses_native._native.native_decide.ax_1_1]` | `-` | `exit 2` (`native_decide`, `t=0.033s`, `38 ms`) | `-` | Report-only `_native` |
| 10 | `decide_plus_native` | `uses_decide_native` | `Native[uses_decide_native._native.decide.ax_1_1]` | `-` | `exit 2` (`decide +native`, `t=0.032s`, `37 ms`) | `-` | Report-only `_native` |
| 11 | `fake_native` | `uses_fake` | `Native[fake_decl._native.native_decide.ax_1_1]` | `-` | `exit 2` (`native_decide`, `t=0.030s`, `35 ms`) | `-` | Hand-written `_native`; never allowlisted |
| 12 | `custom_axiom` | `uses_custom` | `Other[my_custom_ax]` | `-` | `exit 2` (`non-standard`, `t=0.030s`, `35 ms`) | `-` | Ordinary custom axiom |
| 13 | `unused_custom_axiom` | `ok_thm` | `Empty` | `-` | `exit 2` (`non-standard`, `t=0.030s`, `35 ms`) | `-` | **Divergence:** whole-file vs per-target |
| 14 | `legacy_trust_compiler` | `uses_trust` | `Other[Lean.trustCompiler,legacy_native]` | `-` | `exit 0` (`35 ms`) | `-` | **Divergence:** legacy-native handoff |
| 15 | `legacy_of_reduce_nat` | `uses_red_nat` | `Other[Lean.ofReduceNat,legacy_native]` | `-` | `exit 0` (`34 ms`) | `-` | **Divergence:** legacy-native handoff |
| 16 | `legacy_of_reduce_bool` | `uses_red_bool` | `Other[Lean.ofReduceBool,legacy_native]` | `-` | `exit 0` (`34 ms`) | `-` | **Divergence:** legacy-native handoff |
| 17 | `spoof_propext_type` | `bad` | `Other[propext,impersonated_standard]` | `-` | `exit 2` (shape mismatch, `t=0.030s`, `34 ms`) | `-` | `leanchecker-paranoid` exits `0` |
| 18 | `spoof_propext_dep` | `uses_bogus_propext` | `Other[propext,impersonated_standard]` | `-` | `exit 2` (shape mismatch, `t=0.030s`, `35 ms`) | `-` | `leanchecker-paranoid` exits `0` |
| 19 | `rec_rule_only_axiom` | `uses_rec_rule` | `Other[hidden_rec_ax]` | `-` | `exit 2` (`non-standard`, `t=0.030s`, `34 ms`) | `-` | Axiom only in `UnitR.rec.rules[0].rhs` (non-kernel-generated rule) |
| 20 | `compare_sig_with_proof` | `sig_with_proof` | `Standard[Classical.choice,Quot.sound,propext]` | `Match` | `exit 0` (`224 ms`) | `exit 0` (`418 ms`) | 3.76 MiB stmt export; Lean 4.37.1 `collectAxioms` parity |
| 21 | `compare_sig_proof_heavy` | `sig_proof_heavy` | `Standard[propext]` | `Match` | `exit 0` (`43 ms`) | `exit 0` (`83 ms`) | Proof terms in signature; `collectAxioms` parity |
| 22 | `compare_multi_dep` | `dep_thm` | `Empty` | `Match` | `exit 0` (`36 ms`) | `exit 0` (`77 ms`) | Dual-target `[base_thm,dep_thm]` |
| 23 | `compare_multi_match` | `bbb` | `Empty` | `Match` | `exit 0` (`36 ms`) | `exit 0` (`76 ms`) | Dual-target `[aaa,bbb]` shared `match` |
| 24 | `compare_swapped_stmt` | `target_thm` | `Empty` | `Reject(TargetTypeMismatch)` | `exit 0` (`34 ms`) | `exit 1` (not justified, `t=0.070s`, `74 ms`) | Swapped theorem statement |
| 25 | `compare_def_sorry` | `uses_helper` | `Empty` | `Reject(DefValueMismatch(helper_val))` | `exit 0` (`37 ms`) | `exit 0` (justified, `76 ms`) | **Divergence:** hollowed `def` hole |
| 26 | `compare_def_val_diff` | `tk` | `Empty` | `Reject(DefValueMismatch(k))` | `exit 0` (`34 ms`) | `exit 1` (not justified, `t=0.070s`, `75 ms`) | Same `regular(2)` hints, differing value |
| 27 | `compare_opaque_diff` | `about_secret` | `Empty` | `Reject(OpaqueValueMismatch(secret_num))` | `exit 0` (`35 ms`) | `exit 0` (justified, `75 ms`) | **Divergence:** `opaque` value ignored |
| 28 | `compare_both_def_sorry` | `uses_broken` | `SorryAx[direct:broken]` | `Match` | `exit 2` (`sorryAx`, `t=0.068s`, `73 ms`) | `exit 2` (`sorryAx`, `t=0.070s`, `74 ms`) | Both-sides `sorry` `def`; analyzer catches |
| 29 | `compare_stmt_not_hole` | `exact_thm` | `Empty` | `Reject(StatementNotAHole(exact_thm))` | `exit 0` (`35 ms`) | `exit 0` (`0 axioms justified`, `36 ms`) | **Divergence:** non-hole statement side |

## Dual-side memory model and CI measurements

Statement-side exports can be as large as proof-side exports: for example,
`sig_with_proof` produces a `3.76 MiB` (`3,942,266 B` in the isolated test,
`3,942,260`--`3,942,266 B` depending on module-name length; `1,462`
declarations) statement export because Lean elaborates `by omega` proof terms
inside the theorem signature, while the largest core corpus proof export
(`quotient` dual-target) is `3.96 MiB` (`4,147,948 B` in the isolated test,
`4,147,928`--`4,147,956 B` depending on module-name length; `1,493`
declarations). Because `compare_handoff` holds both `ParsedExport` tables
simultaneously, sizing must account for **both** sides being large at the same
time.

### Analytical per-table formula (64-bit targets)

The seven `krino_check::export` struct sizes below are pinned by `size_of`
assertions in `crates/krino-check/tests/analysis_compare_fuzz_prop.rs` (which
also checks the power-of-two formula within `5%` against `estimated_heap_bytes()`),
while `HashMap`/`HashSet` bucket sizes and `EpochUnionFind` entry sizes follow
the Rust/hashbrown 64-bit layout. Because `Vec` grows geometrically by powers
of two without `shrink_to_fit`, let `cap(n) = next_pow2(n)` (0 for `n = 0`)
and `buckets(n) = next_pow2(max(4, ceil(8n/7)))` (0 for `n = 0`):

- **Per retained `ParsedExport` (`N` unique names, `L` levels, `E` exprs, `D`
  decls, `C_l` pooled `const` level arguments, `B_ind` inductive blocks,
  average string-segment length `s ~ 12 B`, `s = 0` for numeric names):**
  - `names: Vec<NameNode>`: `32 B * cap(N)` + `s * N` segment heap bytes.
  - `intern: HashMap<(u32, NameSeg), u32>`: `41 B * buckets(N)` + `s * N`
    segment heap bytes.
  - `levels: Vec<LevelNode>`: `12 B * cap(L)`.
  - `exprs: Vec<ExprNode>`: `24 B * cap(E)`.
  - `const_levels: Vec<LevelId>`: `4 B * cap(C_l)`.
  - `decls: Vec<DeclRecord>` (`DeclKind = 88 B`, `DeclRecord = 120 B`) +
    `decl_index: HashMap<NameId, u32>`: `120 B * cap(D) + 9 B * buckets(D)` +
    per-decl `level_params` / `all` / `ctors` (`~4 B/entry`) and `rules`
    (`RecursorRule = 16 B/entry`).
  - `inductive_blocks: Vec<InductiveBlock>`: `72 B * cap(B_ind)` + `4 B` per
    member ID.
  - `nat_vals` / `str_vals`: `24 B/literal` + literal UTF-8 bytes.
- **Parse-time transient `State` (`export.rs`, held while streaming one
  export, dropped before returning `ParsedExport`; `intern` is moved rather
  than duplicated):**
  - `canon: Vec<u32>` (`4 B * cap(N)`), `exprs: Vec<StreamExprNode>`
    (`20 B * cap(E)`), `verified: Vec<bool>` (`1 B * cap(E)`), and
    `declared: HashSet<u32>` (`5 B * buckets(D)`). When `compare_handoff`
    loads proof first and statement second sequentially, parse-time peak is
    `max(retained(P) + parse_transient(P), retained(P) + retained(S) +
    parse_transient(S))`.
- **`AnalysisCtx` working set (proof side only):** `NameRanks` (`4 * N_p` B
  steady state), `LevelParamMask` (`E_p + L_p` B), `validated_decls` (`N_p` B),
  and per-target closure / `sorryAx` topological pass (`~3 * E_p + 2 * N_p` B).
- **`CompareCtx` working set (`N_j <= N_p + N_s`, `E_tot = E_p + E_s`,
  `L_tot = L_p + L_s`):**
  - `JointNames::build()` holds transient tables that are dropped *before* the
    union-find tables are allocated. Under exact power-of-two `Vec`/hashbrown
    capacities and flat root-children layout: `nodes: Vec<Option<(u32,
    JointSeg)>>` (`32 B * cap(N_j)`), `intern: HashMap<(u32, JointSeg), u32>`
    (`41 B * buckets(N_j)`), `children: Vec<Vec<u32>>` headers (`24 B * N_j`)
    plus flat `children[0]` storage (`4 B * cap(N_j)`),
    `proof_to_joint` + `stmt_to_joint` + `ranks` + DFS `stack`
    (`4 B * (N_p + N_s + 2 * N_j)`), and cloned string-segment heap bytes
    (`2 * (s_p * N_p + s_s * N_s)` when `s > 0`; chained hierarchical names
    increase per-node `children` allocations slightly further). Steady-state
    `JointNames` holds `4 * (N_p + N_s + N_j) <= 8 * (N_p + N_s)` B.
  - `LevelParamMask` (both sides) + validation/sorry flags:
    `(E_tot + L_tot) + (N_p + N_s + N_j + E_s)` B.
  - **Four `EpochUnionFind` tables (`parent: Vec<u32>`, `rank: Vec<u8>`,
    `epoch: Vec<u32>` = `9 B` per element per table):** exact upper bound
    `18 * (E_p + E_s) + 18 * (L_p + L_s)` B (`ground_expr_uf`, `param_expr_uf`,
    `ground_level_uf`, `param_level_uf`).
  - Explicit traversal visited bitsets and stacks: `~2 * E_tot + 8 * N_j` B.
- **Overall analytical peak:** `max(parse_peak, retained_both +
  JointNames_build_transient, retained_both + CompareCtx_steady)` (assuming the
  caller drops the standalone proof export from `analyze_handoff_proof` before
  calling `compare_handoff`, as shown in `Interface` above).

### Hosted CI isolated per-case measurements (`ubuntu-24.04-arm`)

Measured with one test case per child process (`--exact --test-threads=1`) on
hosted `ubuntu-24.04-arm` (`rustc 1.99.0`, Lean `4.37.1`) while holding both
`ParsedExport` structures simultaneously in memory across proof-side analysis
and statement-side comparison. Note that these in-memory test harnesses also
retain the raw `p_bytes` and `s_bytes` buffers (`4.52`, `7.54`, and `3.21 MiB`)
inside the test process, so `VmHWM` includes those buffers alongside binary
overhead, whereas `compare_handoff` streams directly from files:

| Case (`--exact` test) | Raw proof + stmt | Table counts (`N / L / E / D`) | Retained `estimated_heap_bytes()` (ratio) | Isolated Linux `VmHWM` |
| --- | --- | --- | --- | --- |
| `quotient` dual-target (`measure_quotient_dual_memory`) | `4,147,948 + 594,591 B` (`4.52 MiB`) | Proof `8,376 / 43 / 71,350 / 1,493`; Stmt `1,808 / 25 / 8,652 / 384` | `4,731,895 + 727,003 B` (`5.21 MiB`, `1.15x` raw) | `13,780 KiB` (`13.5 MiB`) |
| `sig_with_proof` (`measure_sig_with_proof_memory`, dual-large) | `3,963,736 + 3,942,266 B` (`7.54 MiB`) | Proof `8,366 / 43 / 67,614 / 1,468`; Stmt `8,337 / 43 / 67,214 / 1,462` | `4,730,635 + 4,731,120 B` (`9.02 MiB`, `1.20x` raw) | `21,176 KiB` (`20.7 MiB`) |
| Synthetic dual export (`synthetic_large_dual_export_memory_matches_analytical_model`) | `1,681,486 + 1,681,486 B` (`3.21 MiB`) | Both sides `2,003 / 1 / 36,003 / 402` | `1,910,852 + 1,910,852 B` (`3.64 MiB`, `1.14x` raw) | `11,216 KiB` (`11.0 MiB`) |

Against these five measured `ParsedExport` instances (`C_l = 0`, `s = 12 B` for
Lean exports and `s = 8 B` for the synthetic `Sym_XXXX` export), the exact
power-of-two formula above predicts `estimated_heap_bytes()` within `-0.25%` to
`+1.75%`.

### Extrapolations to 80.2 MiB reference scale and 256 MiB stream cap

Using exact power-of-two `Vec` capacities (`cap(n) = next_pow2(n)`), `C_l = 0`
(so every number is directly reproducible from the published `N / L / E / D`
columns), disjoint `JointNames` (`N_j = N_p + N_s`), the `quotient` statement
baseline (`0.57 MiB`: `N = 1,808`, `L = 25`, `E = 8,652`, `D = 384`, `s = 12`),
the one-shot `bv_decide_sat` reference (`84,127,604 B` / `80.2 MiB`:
`N = 64,384`, `L = 145`, `E = 1,506,426`, `D = 9,801`, `s = 12`; excluded from
standing `cargo xtask check` by design), and `MAX_EXPORT_BYTES = 256 MiB`
(`268,435,456 B`):

| Scenario (raw proof + stmt) | Per-side `N / L / E / D` (`C_l = 0`) | Retained both (pow2) | Parse peak | `CompareCtx` total (`UF` / `JointNames` build peak) | Overall analytical peak |
| --- | --- | --- | --- | --- | --- |
| `bv_decide_sat` single-large (`80.2 + 0.57 MiB`) | Proof `64,384 / 145 / 1,506,426 / 9,801` (`s=12`); Stmt `quotient` | `59.4 MiB` | `101.0 MiB` | `90.8 MiB` (`UF 26.0`, `JN 72.8`) | `~101.0 MiB` |
| `bv_decide_sat` dual-large (`80.2 + 80.2 MiB`) | Both `64,384 / 145 / 1,506,426 / 9,801` (`s=12`) | `117.3 MiB` | `159.6 MiB` | `181.3 MiB` (`UF 51.7`, `JN 139.4`) | `~181.3 MiB` |
| `256 MiB` single-large (`bv_decide` density, `256.0 + 0.57 MiB`) | Proof `205,437 / 463 / 4,806,724 / 31,273` (`s=12`); Stmt `quotient` | `220.1 MiB` | `388.7 MiB` | `320.1 MiB` (`UF 82.7`, `JN 251.2`) | `~388.7 MiB` |
| `256 MiB` dual-large (`bv_decide` density, `256.0 + 256.0 MiB`) | Both `205,437 / 463 / 4,806,724 / 31,273` (`s=12`) | `438.8 MiB` | `608.1 MiB` | `643.0 MiB` (`UF 165.0`, `JN 500.8`) | `~643.0 MiB` |
| `256 MiB` dual app-dense (`~38 B/expr`, `256.0 + 256.0 MiB`) | Both `100 / 1 / 7,064,090 / 10` (`s=12`) | `384.0 MiB` | `552.0 MiB` | `673.7 MiB` (`UF 242.5`, `JN 384.1`) | `~673.7 MiB` |
| `256 MiB` dual adversarial expr (`24 B/expr`, `256.0 + 256.0 MiB`) | Both `100 / 1 / 11,184,810 / 10` (`s=12`) | `768.0 MiB` | `1,104.0 MiB` | `1,226.7 MiB` (`UF 384.0`, `JN 768.1`) | `~1,226.7 MiB` (`~1.20 GiB`) |
| `256 MiB` dual adversarial name (`43 B/num name`, `256.0 + 256.0 MiB`) | Both `6,242,685 / 1 / 100 / 10` (`s=0`) | `1,168.0 MiB` | `1,200.0 MiB` | `1,382.3 MiB` (`UF 0.0`, **`JN 2,828.7`**) | **`~2,828.7 MiB` (`~2.76 GiB`)** |

Under this analytical model (not empirically measured above `~4 MiB` per side /
`7.5 MiB` combined and excluding allocator fragmentation overhead):
- Typical `bv_decide` density is estimated to fit within a `512 MiB` worker
  limit at `80.2 MiB` on both sides (`~181 MiB`) and at `256 MiB` single-large
  proof with a small statement (`~389 MiB` parse peak, provided the standalone
  proof export from `analyze_handoff_proof` is dropped before
  `compare_handoff`).
- Typical-density dual `256 MiB` exports (`~643 MiB`) and app-dense dual
  `256 MiB` exports (`~674 MiB`) exceed `512 MiB`.
- Adversarial `256 MiB` inputs are **not** bounded to a small multiple of raw
  file size: the two adversarial rows above are illustrative examples rather
  than strict upper bounds -- shortest `24 B/expr` lines (`{"ie":...,"sort":0}`)
  reach `~1.20 GiB` (while `27 B` empty-string `strVal` lines reach even higher
  because each literal also allocates a `24 B` `str_vals` entry), and distinct
  `43 B/name` numeric names reach `~2.76 GiB` during `JointNames::build()`
  (and slightly higher for chained hierarchical names). Enclosing host and
  device jobs must therefore enforce an external memory limit and report
  resource-budget exhaustion (never a check conclusion) when that limit is
  exceeded.

In standing `cargo xtask check` runs on hosted `ubuntu-24.04-arm` CI,
`leanexport_conron_crosscheck.rs` and `analysis_compare_fuzz_prop.rs` verify
compact `estimated_heap_bytes()` ratios and a wide `< 512 MiB` process-level
Linux `/proc/self/status` `VmHWM` guard on `quotient` dual-target (`3.96 MiB`
proof), `sig_with_proof` (`3.76 MiB` statement), and the synthetic
`~1.6 MiB/side` dual export. Because Linux `VmHWM` tracks the peak RSS of an
entire test process (including sibling tests when run together), the isolated
per-case peak RSS numbers reported in the table above were measured with one
test case per process (`--exact --test-threads=1`) against the dedicated
`measure_quotient_dual_memory`, `measure_sig_with_proof_memory`, and
`synthetic_large_dual_export_memory_matches_analytical_model` tests.

## Reusable negative recipes for end-to-end regression testing

Downstream end-to-end regression suites can reuse the following minimal,
self-contained Lean 4.37.1 source and format 3.1.0 export recipes (each with an
explicit theorem `Target` list whose statement references the tested helper
where applicable; in the inline table cells below, `;` denotes newlines
separating top-level Lean 4 declarations in a `.lean` file, not inline Lean
command separators) to verify that the full export, sealing, dual-checker,
axiom-analysis, statement-comparison, and acceptance policy pipeline rejects
the unsafe proof classes listed below:

| Recipe | Target | Minimal self-contained input | Expected `krino-check` outcome |
| --- | --- | --- | --- |
| Unfinished target (`sorryAx`) | `later` | `theorem later : True := sorry` | Statement comparison returns `Match`; proof-side analysis reports `AxiomClass::SorryAx` with `direct_users = [later]` |
| Both-sides `sorry` helper `def` | `uses_broken` | `def broken : Nat := sorry; theorem uses_broken : broken = broken := rfl` (`broken` placed before theorem) | Statement comparison returns `Match`; proof-side analysis reports `AxiomClass::SorryAx` with `direct_users = [broken]` |
| Line-shifted `sorry` or `panic!` `def` | `multi_line_t`, `uses_shifted` (both targets required) | Multi-line rewritten theorem `theorem multi_line_t : 1 + 1 = 2 := by` (followed by indented lines `have h1 : 1 = 1 := rfl`, `have h2 : 2 = 2 := rfl`, `rfl`), then on later lines `def shifted : Nat := sorry` (or `panic! "boom"`) and `theorem uses_shifted : shifted = shifted := rfl` (exact test pattern in `crates/krino-check/tests/leanexport_compare.rs`; both targets must be requested so statement rewriting collapses `multi_line_t` and shifts `shifted`'s line number) | Statement comparison fails closed with `DefValueMismatch(shifted)` |
| `native_decide` / `decide +native` | `t` | `theorem t : 2 + 2 = 4 := by native_decide` (or `by decide +native`) | Proof-side analysis reports `AxiomClass::Native` (report-only; policy must reject) |
| Custom axiom | `t` | `axiom my_custom_ax : False; theorem t : False := my_custom_ax` | Proof-side analysis reports `AxiomClass::Other` (`my_custom_ax`) |
| Fake `_native` axiom | `uses_fake` | `axiom fake_decl._native.native_decide.ax_1_1 : False; theorem uses_fake : False := fake_decl._native.native_decide.ax_1_1` | Proof-side analysis reports `AxiomClass::Native` (report-only; never allowlisted) |
| Legacy-native axioms (checker-accepted) | `uses_trust` / `uses_red_nat` / `uses_red_bool` | `axiom Lean.trustCompiler : True; theorem uses_trust : True := Lean.trustCompiler`; or `opaque Lean.reduceNat : Nat -> Nat := fun x => x; axiom Lean.ofReduceNat : forall a b : Nat, Lean.reduceNat a = b -> a = b; theorem uses_red_nat (a b : Nat) (h : Lean.reduceNat a = b) : a = b := Lean.ofReduceNat a b h` (and `Bool` analogue `Lean.reduceBool` / `Lean.ofReduceBool`) | Both `con-ron` and `leanchecker-paranoid` exit `0`; `krino-check` flags `AxiomClass::Other { impersonated_standard: false, legacy_native: true }` so policy must reject |
| Impersonated `propext` (wrong type or tampered `Iff`) | `bad` / `uses_bogus_propext` | Generated 3.1.0 `axiom propext : False; theorem bad : False := propext`; or Lean source `inductive BogusIff (a b : Prop) : Prop where \| intro : BogusIff a b; axiom fake_propext {a b : Prop} : BogusIff a b -> a = b; theorem uses_bogus_propext : True = False := fake_propext BogusIff.intro` exported and renamed `"BogusIff"` -> `"Iff"` and `"fake_propext"` -> `"propext"` (full generators in `crates/krino-check/tests/leanexport_conron_crosscheck.rs`, rows 17--18) | `leanchecker-paranoid` exits `0`; `krino-check` flags `AxiomClass::Other { impersonated_standard: true, .. }` |
| Recursor-rule-only axiom | `uses_rec_rule` | Generated 3.1.0 export with `axiom hidden_rec_ax.{u} : forall (A : Sort u), A -> A`, inductive `UnitR` (`UnitR.mk`) whose `UnitR.rec.rules[0].rhs` is `fun motive mk => hidden_rec_ax.{u} (motive UnitR.mk) mk`, and `theorem uses_rec_rule : UnitR := UnitR.mk` (full generator in `crates/krino-check/tests/leanexport_conron_crosscheck.rs`, row 19) | Proof-side analysis reports `AxiomClass::Other` for `hidden_rec_ax` |
| Swapped theorem statement | `target_thm` | Proof `theorem target_thm : True := trivial` vs statement `theorem target_thm : False := sorry` | Statement comparison rejects with `TargetTypeMismatch(target_thm)` |
| Hollowed-out `def := sorry` (`con-ron --compare` accepts) | `uses_helper` | Proof `def helper_val (n : Nat) : Nat := n + 1; theorem uses_helper (n : Nat) : helper_val n = n + 1 := rfl` vs statement `def helper_val (n : Nat) : Nat := sorry; theorem uses_helper (n : Nat) : helper_val n = n + 1 := sorry` | `con-ron --compare` exits `0`; `krino-check` rejects with `DefValueMismatch(helper_val)` |
| Same-hints `def` value change | `tk` | Proof `def k : Nat := 1; theorem tk : k = k := rfl` vs statement `def k : Nat := 2; theorem tk : k = k := sorry` (both `regular(2)`) | Statement comparison rejects with `DefValueMismatch(k)` |
| Mutated `opaque` value (`con-ron --compare` accepts) | `about_secret` | Proof `opaque secret_num : Nat := 42; theorem about_secret : secret_num = secret_num := rfl` vs statement `opaque secret_num : Nat := 99; theorem about_secret : secret_num = secret_num := sorry` | `con-ron --compare` exits `0`; `krino-check` rejects with `OpaqueValueMismatch(secret_num)` |
| Non-hole statement theorem (`con-ron --compare` accepts) | `exact_thm` | Both sides `theorem exact_thm : 1 = 1 := rfl` (no `sorry` on statement side) | `con-ron --compare` exits `0`; `krino-check` rejects with `StatementNotAHole(exact_thm)` |
| Missing or tampered handoff copy | any valid target | Proof-only bundle (`MissingStatementExport`); or single-byte edit to a private handoff copy: a schema-preserving edit (e.g. changing one letter inside a constant name string) yields `ExportLoad(DigestMismatch)`, while edits that break JSON/schema/closure stop earlier with `ExportLoad(ExportValidation(..))` (downstream tests should accept any `ExportLoad(_)`, prefixed with `proof:` / `statement:`) | `compare_handoff` fails closed with `MissingStatementExport` or `ExportLoad(_)` |

## Verification

- `crates/krino-check/src/canon.rs` unit tests: `NameRanks` exact agreement
  with `ParsedExport::cmp_names`, `NameComponent::Str("")` vs `Num(0)` tag
  separation, `krino.canon/0` alpha-equivalence and field-by-field sensitivity
  (including inductive block `types`/`ctors`/`recs` tables), transitive bundle
  digest sorting, duplicate/undeclared `levelParams` detection across all
  expression positions, and defensive error paths.
- `crates/krino-check/src/analyze.rs` unit tests: `ALL_ANALYSIS_ERROR_KINDS`
  catalogue, `StandardAxiomKind` helpers, defensive `CanonError` mapping, and
  bounded/escaped `From<ExportLoadError>` diagnostics.
- `crates/krino-check/src/compare.rs` unit tests: unreachable defensive
  `DepOnlyInProof` / `DepOnlyInStatement` / `UndeclaredConstant` /
  `IndexOverflow` paths, `EpochUnionFind::reset` `u32::MAX` wraparound
  (verifying prior-epoch pairs are invalidated by `epoch.fill(0)`), bounded and
  side-attributed `compare_load_error` / `From<ExportLoadError>` diagnostics
  with `\u{202E}` escaping inside the 512-character window, side-labeled
  `collect_statement_closure` missing-implicit-literal (`Nat`, `Char.ofNat`,
  `String.ofList`) and undeclared-constant errors (`proof:` and `statement:`),
  plus differential parity confirming structural shared-declaration comparison
  agrees with
  `canonical_decl_digest` across all 8 declaration kinds, alpha renamings,
  every single inductive field mutation, and inductive block
  `types`/`ctors`/`recs` table orderings.
- `crates/krino-check/tests/axiom_analysis.rs`: `AnalysisState` separation,
  fail-closed error kinds, closure and bundle-digest sensitivity across all
  declaration kinds and all 11 expression sub-edges, per-target unused-axiom
  isolation, shared-DAG `sorryAx` direct-user attribution across every
  expression position, `_native` / legacy-native / standard-impersonator
  classification, single-pass `CheckedHandoff` proof analysis and tamper
  rejection, and 100,000-deep shared DAG handling without stack overflow.
- `crates/krino-check/tests/statement_compare.rs`: `ALL_COMPARE_ERROR_KINDS`
  catalogue, `ComparisonState` and `ComparisonScope` separation, parametric
  memo isolation across declarations with swapped `levelParams`, strict linear
  `expr_comparison_steps` / `level_comparison_steps` bounds on duplicate-copy
  40-layer ground DAGs, fail-fast state discard and nested height-mismatch
  soundness, structural cross-export name and content-based literal equality,
  table-driven single-field mismatch coverage across every `exprs_equal` and
  `levels_equal` branch, all 20 end-to-end reachable `CompareErrorKind`
  triggers and deterministic check order (value before hints, indirect/`ty`-only
  `sorryAx` rejection, per-target `CompareError::target()` attribution, dotted
  `MissingTarget` rendering, cross-target `verified_shared` skipping with
  swapped `NameId`s), `render.rs` `is_display_unsafe_char` escaping, collision
  resistance, reserved-keyword quoting (`Prop`/`Type`/`Sort`) and root-`Num`
  `[anonymous].` disambiguation, 512/4096 truncation including closing-guillemet
  511/63 boundaries and exponential DAG early-stop, shadowed binder
  disambiguation, `False` binder vs constant vs `\u{00AB}False#0\u{00BB}`,
  Bidi override escaping, binder scoping, `KIND_TARGET_TYPE` domain separation,
  and single-pass `compare_handoff` including both `proof:` and `statement:`
  tamper rejection and missing-statement rejection.
- `crates/krino-check/tests/analysis_compare_fuzz_prop.rs`: deterministic
  fixed-seed fuzzing (`1,024` analysis + `2,048` comparison iterations) over
  randomized multi-depth expression DAGs asserting exact per-mode expected
  rejection kinds, exact 4-axiom closure sets on valid analysis runs, non-zero
  hit counts on every end-to-end reachable `AnalysisErrorKind`,
  `CompareErrorKind`, `RenderErrorKind`, and `ExportLoad` variant, and pinning
  the exact defensive-only remainder set; `256`-trial alpha-invariance
  (including 2-level-parameter `TargetThm.type` with `letE` under
  `target_type_digest`) and 10-category single-point semantic sensitivity
  property suite (covering level-param order, pure constant-name substitution,
  `NatVal` / `StrVal` content, randomized interior DAG step perturbation,
  `def` value/hints, `opaque` value, 4 `inductive` fields, and `quot` kind);
  exhaustive sweep over all `1,112,064` Unicode scalar values asserting exact
  per-scalar set equality against independent Lean 4.37.1 `isIdFirst` (`935`),
  `isIdRest` (`981`), and `con-ron` `display_unsafe_char` (`253`) tables,
  strict disjointness, and 25 adjacent outer-boundary exclusions plus `U+3164`
  and `5,000` randomized adversarial strings; 60-layer 5-copy/layer exponential DAG plus
  all four worst-case complexity boundaries (scaled execution of (1) 128
  distinct `Const` nodes on a 128-component name chain and (2) `propext` over a
  24-member mutual inductive block verifying `O(B^2)` bundle-digest sensitivity
  to the last sorted member `Mut_23.rec`, without dedicated step counters; and
  deterministic step-count bounds on (3) 48 declarations sharing a 24-layer
  parametric DAG and (4) 48 overlapping targets sharing 48 parametric `def`s
  proving `verified_shared` skipping); and deterministic `~1.6 MiB/side`
  synthetic dual-export memory model verification pinning the 7 `export` 64-bit
  struct sizes, checking the power-of-two analytical formula within `5%` of
  `estimated_heap_bytes()`, and enforcing a wide `< 512 MiB` Linux `VmHWM`
  guard.
- `crates/krino-check/tests/leanexport_analyze.rs`,
  `crates/krino-check/tests/leanexport_compare.rs`, and
  `crates/krino-check/tests/leanexport_conron_crosscheck.rs` (pinned Lean
  4.37.1 CI): `Lean.collectAxioms` parity across all 7 core corpus theorems,
  `unfinished/later`, and all 10 inline comparison samples; empirical
  standard-axiom digest invariance; full 29-sample cross-check against pinned
  `con-ron --verified --jobs=1` and `con-ron --verified --jobs=1 --compare`
  including both single-target and dual-target axiom analysis and statement
  comparison on `quotient.lean` and `numbers.lean` (with pinned exact rendered
  proposition text on `Same.equivalence`); high-risk proof-in-signature,
  multi-target cross-target dependency, and shared-`match` positives;
  swapped-statement, `def`-to-`sorry`, same-hints `def`-value, `opaque`-value,
  and non-hole negatives; both-sides-`sorry` and line-shifted `sorry`/`panic!`
  fail-closed boundaries; and dedicated standalone memory tests
  (`measure_quotient_dual_memory`, `measure_sig_with_proof_memory`) verifying
  `estimated_heap_bytes()` ratios and a wide `< 512 MiB` process-level Linux
  `VmHWM` guard.
