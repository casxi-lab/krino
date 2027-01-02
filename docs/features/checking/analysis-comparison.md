# Proof analysis and statement comparison

`krino-check` implements trusted proof-side axiom analysis, statement-side
comparison, and minimal proposition and safe-name rendering over format 3.1.0
exports retained in memory (`crates/krino-check/src/analyze.rs`,
`crates/krino-check/src/canon.rs`, `crates/krino-check/src/compare.rs`, and
`crates/krino-check/src/render.rs`). Its current scope on the host checking
bench is `partial`: proof-side axiom, `sorryAx`, `_native`, legacy-native, and
standard-axiom transitive canonical digest analysis, statement-side comparison
(including depended-on definitions), and bounded safe proposition rendering
are implemented and tested; `con-ron` / `con-ron --compare` cross-check tables,
fuzz and property suites, and dual-side memory profiling remain planned for
follow-on changes.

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
| `AxiomClass::Native` | Any text component equals `"_native"` (e.g. `foo._native.native_decide.ax_1_1`, `foo._native.decide.ax_1_1`, `foo._native.bv_decide.ax_1`) | **Report-only classification, never an allowlist.** Proofs depending on `_native` axioms rest on the Lean compiler / external decision procedures; substring near-misses such as `my_native` or `_native_like` are classified as `Other`, not `Native` |
| `AxiomClass::Other { impersonated_standard, legacy_native }` | All remaining axioms | Sets `impersonated_standard = true` (and records the observed digest) when a standard name's canonical digest disagrees with the pinned constant; sets `legacy_native = true` for `Lean.trustCompiler`, `Lean.ofReduceNat`, and `Lean.ofReduceBool` |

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
  `\u{2026}[N more characters]` suffix counting omitted input characters.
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
    let (_proof_export, analysis) =
        analyze_handoff_proof(handoff, limits).map_err(|e| e.to_string())?;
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
| `DuplicateLevelParam` | Reachable declaration repeats a name in `levelParams` | Reachable on valid format 3.1.0 exports |
| `UndeclaredLevelParam` | Reachable declaration's `ty`, `value`, or `rec.rules[i].rhs` references a `LevelNode::Param` absent from `levelParams` | Reachable on valid format 3.1.0 exports |
| `ExportLoad(ExportLoadErrorKind)` | `analyze_handoff_proof` fails single-pass digest-verified proof loading from `CheckedHandoff`; see [Export and sealing](export-sealing.md#single-pass-handoff-load-rejection-table) | Reachable via `analyze_handoff_proof` |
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
| `DuplicateLevelParam` | Target or any declaration in either statement closure repeats a `levelParams` name | Reachable |
| `UndeclaredLevelParam` | Target or any declaration in either statement closure references an undeclared `LevelNode::Param` | Reachable |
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
| `ExportLoad(ExportLoadErrorKind)` | `compare_handoff` fails single-pass digest-verified loading from `CheckedHandoff` | Reachable |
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
  - **Four adversarial worst-case complexity boundaries** rely on enclosing job
    time and memory budgets rather than strict linear time in export size:
    (1) deeply nested hierarchical names whose full component chains are
    encoded on each constant/projection occurrence; (2) canonical digest
    encoding of an inductive block of `B` members, which hashes the block's
    member lists once per member declaration (`O(B^2)`); (3) many distinct
    declarations sharing one large expression DAG that contains universe level
    parameters, where each declaration hashes or compares the shared parametric
    DAG under its own `levelParams` positional mapping; and (4) many distinct
    targets in one export whose closures overlap heavily, where each target
    performs its own independent closure traversal (while `AnalysisCtx::validated_decls`,
    `CompareCtx`'s ground union-find, and `CompareCtx::verified_shared` still
    reuse already-validated declarations and ground equivalences across
    targets).
  - On a mutable host filesystem, `analyze_handoff_proof` and `compare_handoff`
    inherit the host-side TOCTOU boundary documented in
    [Export and sealing](export-sealing.md).
  - `analyze.rs`, `compare.rs`, and `render.rs` produce structured facts and do
    not evaluate an acceptance policy verdict; policy evaluation belongs
    downstream.

## Verification

- `crates/krino-check/src/canon.rs` unit tests: `NameRanks` exact agreement
  with `ParsedExport::cmp_names`, `NameComponent::Str("")` vs `Num(0)` tag
  separation, `krino.canon/0` alpha-equivalence and field-by-field sensitivity
  (including inductive block `types`/`ctors`/`recs` tables), transitive bundle
  digest sorting, duplicate/undeclared `levelParams` detection across all
  expression positions, and defensive error paths.
- `crates/krino-check/src/analyze.rs` unit tests: `ALL_ANALYSIS_ERROR_KINDS`
  catalogue, `StandardAxiomKind` helpers, and defensive `CanonError` mapping.
- `crates/krino-check/src/compare.rs` unit tests: unreachable defensive
  `DepOnlyInProof` / `DepOnlyInStatement` / `UndeclaredConstant` /
  `IndexOverflow` paths, `EpochUnionFind::reset` `u32::MAX` wraparound, bounded
  `From<ExportLoadError>` truncation, plus differential parity confirming
  structural shared-declaration comparison agrees with `canonical_decl_digest`
  across all 8 declaration kinds, alpha renamings, every single inductive field
  mutation, and inductive block `types`/`ctors`/`recs` table orderings.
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
  all 20 end-to-end reachable `CompareErrorKind` triggers and deterministic
  check order (value before hints, indirect/`ty`-only `sorryAx` rejection,
  per-target `CompareError::target()` attribution, dotted `MissingTarget`
  rendering, cross-target `verified_shared` skipping with swapped `NameId`s),
  `render.rs` `is_display_unsafe_char` escaping, collision resistance,
  reserved-keyword quoting (`Prop`/`Type`/`Sort`) and root-`Num` `[anonymous].`
  disambiguation, 512/4096 truncation and exponential DAG early-stop, shadowed
  binder disambiguation, `False` binder vs constant vs `\u{00AB}False#0\u{00BB}`,
  Bidi override escaping, binder scoping, `KIND_TARGET_TYPE` domain separation,
  and single-pass `compare_handoff` including tamper and missing-statement
  rejection.
- `crates/krino-check/tests/leanexport_analyze.rs` and
  `crates/krino-check/tests/leanexport_compare.rs` (pinned Lean 4.37.1 CI):
  8/8 `Lean.collectAxioms` cross-check and empirical standard-axiom digest
  invariance, real `_native` / legacy-native / impersonated `propext` cases,
  full core-corpus statement comparisons (single-target and dual-target, with
  pinned exact rendered proposition text),
  high-risk proof-in-signature / multi-target cross-target dependency / shared-`match`
  positives, swapped-statement / `def`-to-`sorry` / same-hints `def`-value /
  `opaque`-value / non-hole negatives, both-sides-`sorry` boundaries, and
  line-shifted `sorry` and `panic!` fail-closed boundaries.

## Planned sections

`con-ron` and `con-ron --compare` per-sample cross-check evidence table,
fixed-seed fuzz and property suites, dual-side memory estimation formulas and
CI peak measurements, and reusable downstream negative recipes will be added in
follow-on changes.
