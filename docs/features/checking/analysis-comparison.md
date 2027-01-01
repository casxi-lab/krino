# Proof analysis and statement comparison

`krino-check` implements trusted proof-side axiom analysis over format 3.1.0
exports retained in memory (`crates/krino-check/src/analyze.rs` and
`crates/krino-check/src/canon.rs`). Its current scope on the host checking
bench is `partial`: proof-side axiom, `sorryAx`, `_native`, legacy-native, and
standard-axiom transitive canonical digest analysis are implemented and tested;
statement comparison, minimal proposition and safe-name rendering, `con-ron`
cross-check tables, fuzz/property suites, and dual-side memory profiling remain
planned for follow-on changes.

## Trust boundary and closure separation

All proof-side analysis code lives inside `crates/krino-check` under
`#![forbid(unsafe_code)]`, with zero subprocess spawning, zero dependency on
`krino-job`, and zero added third-party crates. Process-level isolation (running
analysis in an execution-free worker process on the host and on the device)
belongs to downstream host/device orchestration rather than `krino-check`
itself.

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
2. **Statement-comparison closure (planned).** Starting strictly from the
   target's type (never its proof value), downstream statement comparison will
   follow `def`/`opaque` values and complete inductive blocks while treating
   referenced `thm`/`axiom`/`quot` declarations by type only.

## Canonical digest encoding (`krino.canon/0`)

Standard Lean axioms cannot be trusted by constant name alone: an export can
declare `axiom propext : False`, or preserve `propext`'s syntactic type while
replacing `Iff` with a bogus zero-field inductive type. Both pass
`leanchecker-paranoid --from-export` with exit code `0`.

To close both attacks, `crates/krino-check/src/canon.rs` computes a versioned,
domain-tagged (`"krino.canon/0\0"`), injective Merkle SHA-256 digest over each
standard-named axiom together with every declaration transitively read from its
type closure:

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
  under Guarantees and non-guarantees (`validate_decl_level_params` additionally
  caches validated declarations across targets in an `analyze_export` call and
  prunes ground subtrees in `O(1)` via `LevelParamMask`).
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
verdicts with `TargetAxiomAnalysis` and reject (or apply explicit policy to)
any proof whose axiom list contains non-standard axioms -- including
`legacy_native`, `impersonated_standard`, `Native`, `SorryAx`, and ordinary
custom `Other` axioms -- rather than accepting on checker exit code `0` alone.

### Separating "axiom-free" from "uncomputed" and fail-closed errors

`AnalysisState` separates `AnalysisState::Uncomputed` from
`AnalysisState::Computed(ExportAnalysis)` at the type level. An analyzed target
with zero axioms in its closure produces `Ok` with `is_axiom_free() == true`
and empty classification lists; any loading, target-validation, level-parameter,
or structural failure returns `Err(AnalysisError)` and never produces an empty
axiom summary.

## Rejection table (`AnalysisErrorKind`)

| Error kind | Trigger condition | End-to-end reachability |
| --- | --- | --- |
| `EmptyTargets` | Empty target slice passed to `analyze_export_targets` (or empty `export.targets()`) | Reachable via `analyze_export_targets` |
| `InvalidTarget` | Target name fails `is_valid_target_name` | Reachable via `analyze_export_targets` |
| `DuplicateTarget` | Duplicate target name in `analyze_export_targets` | Reachable via `analyze_export_targets` |
| `MissingTarget` | Target absent from name table or present as a non-declared name (e.g. binder/level param) | Reachable via `analyze_export_targets` |
| `DuplicateLevelParam` | Reachable declaration repeats a name in `levelParams` | Reachable on valid format 3.1.0 exports |
| `UndeclaredLevelParam` | Reachable declaration's `ty`, `value`, or `rec.rules[i].rhs` references a `LevelNode::Param` absent from `levelParams` | Reachable on valid format 3.1.0 exports |
| `ExportLoad(ExportLoadErrorKind)` | `analyze_handoff_proof` fails single-pass digest-verified proof loading from `CheckedHandoff`; see [Export and sealing](export-sealing.md#single-pass-handoff-load-rejection-table) | Reachable via `analyze_handoff_proof` |
| `UndeclaredConstant` | Constant or implicit literal dependency missing from `ParsedExport::decl` | Defensive invariant (unreachable on exports constructed by `parse_export_stream`, which validates constant and implicit literal closure; error-kind mapping and root-constant lookup are unit-tested directly, with remaining defensive branches scheduled for follow-on coverage) |

## Guarantees and non-guarantees

- **Guaranteed:**
  - Single-pass `CheckedHandoff` proof loading (`analyze_handoff_proof`) checks
    the manifest digest, byte length, line count, and header over the exact
    stream parsed into `ParsedExport`.
  - Per-target independence: an unused axiom declared in the same export file
    never pollutes another target's `TargetAxiomAnalysis`.
  - Proof-side closure matches Lean 4.37.1's `Lean.collectAxioms` across all
    seven frozen core corpus theorems and `unfinished/later`, and additionally
    covers recursor-rule `rhs`, full inductive blocks (including recursors and
    mutual members reached from a constructor or recursor), `quot` declaration
    types, `proj.typeName`, and implicit `natVal`/`strVal` dependencies.
  - Non-recursive traversal (with per-block deduplication across inductive
    members) and per-declaration memoized hashing handle deeply shared DAGs
    without stack overflow (`validate_decl_level_params` caches validated
    declarations per analysis call while pruning ground subtrees in `O(1)`),
    subject to the worst-case complexity boundaries below.
- **Not guaranteed by `analyze.rs` alone:**
  - `analyze.rs` does not verify that the exported proof's target statement
    matches the source file's statement; statement comparison is a separate
    step (planned).
  - Three adversarial worst-case inputs exceed strict linear work in export
    size and rely on enclosing job time/memory budgets: (1) deeply nested
    hierarchical names whose full component chains are encoded on each
    constant/projection occurrence; (2) canonical digest encoding of an
    inductive block of `B` members, which hashes the block's member lists once
    per member declaration (`O(B^2)`); and (3) many distinct declarations
    sharing one large expression DAG that contains universe level parameters,
    where each declaration hashes the shared parametric DAG under its own
    `levelParams` positional mapping.
  - On a mutable host filesystem, `analyze_handoff_proof` inherits the
    host-side TOCTOU boundary documented in
    [Export and sealing](export-sealing.md).
  - `analyze.rs` reports axiom classes and does not enforce an acceptance
    policy verdict; policy evaluation belongs downstream.

## Verification

- `crates/krino-check/src/canon.rs` unit tests: `NameRanks` exact agreement
  with `ParsedExport::cmp_names`, `NameComponent::Str("")` vs `Num(0)` tag
  separation, `krino.canon/0` alpha-equivalence and field-by-field sensitivity
  (including inductive block `types`/`ctors`/`recs` tables), transitive bundle
  digest sorting, duplicate/undeclared `levelParams` detection across all
  expression positions, and defensive error paths.
- `crates/krino-check/src/analyze.rs` unit tests: `ALL_ANALYSIS_ERROR_KINDS`
  catalogue, `StandardAxiomKind` helpers, and defensive `CanonError` mapping.
- `crates/krino-check/tests/axiom_analysis.rs`: `AnalysisState` separation,
  fail-closed error kinds, recursor-rule / ctor-type / `proj.typeName` /
  `natVal` / `strVal` / `def` / `opaque` / multi-block inductive reachability,
  transitive bundle digest edge-by-edge sensitivity across `def`/`opaque`
  values, `proj.typeName`, `natVal`/`strVal`, `rec.rules[i].rhs`, and
  multi-block inductive closures, per-target unused-axiom isolation, shared-DAG
  `sorryAx` direct-user attribution across all expression positions (including
  `proj.typeName` and `sorryAx` self-target), pure `_native` and mixed
  `_native` vs near-miss names, legacy-native flags, standard-axiom
  impersonators, single-pass `CheckedHandoff` proof analysis and tamper
  rejection, and 100,000-deep shared DAG handling without stack overflow.
- `crates/krino-check/tests/leanexport_analyze.rs` (pinned Lean 4.37.1 CI):
  8/8 `Lean.collectAxioms` cross-check over frozen `corpus/core/` targets plus
  `unfinished/later`, empirical single-digest invariance for all three standard
  axioms across multiple exports, real `native_decide` / `decide +native` /
  fake `_native` / custom / unused / legacy-native cases, `leanchecker-paranoid`-accepted
  impersonated `propext` (wrong type and `BogusIff`), and synthetic
  `_native.bv_decide`.

## Planned sections

Statement comparison, minimal proposition and safe-name rendering, `con-ron`
cross-check evidence table, fuzz and property test coverage, dual-side memory
estimation and CI peak measurements, and reusable downstream negative recipes
will be added in follow-on changes.
