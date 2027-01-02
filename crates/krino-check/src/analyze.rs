//! Trusted proof-side axiom, `sorryAx`, `_native`, and standard-axiom
//! transitive canonical digest analyzer for format 3.1.0 exports.
//!
//! Uses a dedicated proof-side axiom-closure walk (separate from downstream
//! statement comparison), classifies every reached axiom deterministically,
//! and keeps analyzed results (which may carry an empty axiom set) distinct at
//! the type level from uncomputed state ([`AnalysisState`]).

use std::collections::{HashMap, HashSet};
use std::fmt;

use crate::canon::{self, CanonError, LevelParamMask, NameRanks};
use crate::export::{
    DeclKind, ExportLimits, ExportLoadError, ExportLoadErrorKind, ExprId, ExprNode, NameComponent,
    NameId, ParsedExport, is_valid_target_name, load_proof_from_handoff,
};
use crate::seal::CheckedHandoff;
use crate::sha256::Digest;

/// Versioned schema identifier for canonical standard-axiom bundle digests.
pub const CANON_DIGEST_SCHEMA: &str = canon::CANON_SCHEMA;

// Empirically pinned transitive `krino.canon/0` SHA-256 digests for the three
// standard Lean 4.37.1 axioms (covering each axiom's level parameter count,
// canonical type, and every transitively read declaration in its type closure).
pub const STD_PROPEXT_DIGEST: &str =
    "76ba9c6266db41a5322c3b1d06d4a99e4c83125b14262d90492a44677a3be987";
pub const STD_CLASSICAL_CHOICE_DIGEST: &str =
    "1428851423ad42304a5e0a6710662ca718efe7a377312ea5d53340ed2cee5cfd";
pub const STD_QUOT_SOUND_DIGEST: &str =
    "61bb9443c5d90079af7a344540c50dfb36b8243080d43071e89a493409629364";

define_unit_enum! {
    "One of the three standard Lean axioms matched by exact name plus transitive canonical digest.",
    StandardAxiomKind {
        Propext => "propext",
        ClassicalChoice => "Classical.choice",
        QuotSound => "Quot.sound",
    }
}

impl StandardAxiomKind {
    /// Canonical Lean constant name of this standard axiom.
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Propext => "propext",
            Self::ClassicalChoice => "Classical.choice",
            Self::QuotSound => "Quot.sound",
        }
    }

    pub(crate) fn from_str_name(s: &str) -> Option<Self> {
        match s {
            "propext" => Some(Self::Propext),
            "Classical.choice" => Some(Self::ClassicalChoice),
            "Quot.sound" => Some(Self::QuotSound),
            _ => None,
        }
    }
}

/// Returns the compiled expected `krino.canon/0` transitive digest for `kind`.
pub fn expected_standard_axiom_digest(kind: StandardAxiomKind) -> Digest {
    let hex = match kind {
        StandardAxiomKind::Propext => STD_PROPEXT_DIGEST,
        StandardAxiomKind::ClassicalChoice => STD_CLASSICAL_CHOICE_DIGEST,
        StandardAxiomKind::QuotSound => STD_QUOT_SOUND_DIGEST,
    };
    Digest::from_hex(hex).expect("compiled standard axiom digest hex is valid")
}

/// Classification of one axiom reached in a target's proof-side axiom closure.
///
/// Note that [`AxiomClass::Native`] is a **report-only** classification and is
/// never an allowlist or acceptance basis: proofs depending on `_native`
/// axioms rest on the Lean compiler / external decision procedures.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum AxiomClass {
    /// Exact name and transitive `krino.canon/0` digest match one of the three
    /// pinned standard Lean axioms.
    Standard(StandardAxiomKind),
    /// Exact name `sorryAx` (unfinished proof term).
    SorryAx,
    /// Report-only classification for any axiom containing a text segment equal
    /// to `_native` (never an allowlist).
    Native,
    /// Any other axiom, including standard-name impersonators and legacy native
    /// axioms (`Lean.trustCompiler`, `Lean.ofReduceNat`, `Lean.ofReduceBool`).
    Other {
        impersonated_standard: bool,
        legacy_native: bool,
    },
}

/// One classified axiom reached in a target's proof-side axiom closure.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct AxiomRecord {
    name: NameId,
    class: AxiomClass,
    canonical_digest: Option<Digest>,
}

impl AxiomRecord {
    /// Canonical [`NameId`] inside the owning [`ParsedExport`].
    pub fn name(&self) -> NameId {
        self.name
    }
    /// Classification assigned to this axiom.
    pub fn class(&self) -> AxiomClass {
        self.class
    }
    /// Transitive `krino.canon/0` digest computed for every non-`sorryAx` axiom
    /// (`Standard`, `Native`, and `Other`); `None` only for `SorryAx`.
    pub fn canonical_digest(&self) -> Option<Digest> {
        self.canonical_digest
    }
}

/// Detailed record for a report-only `_native` axiom reached in a target's
/// proof-side axiom closure.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct NativeAxiomRecord {
    name: NameId,
    canonical_digest: Digest,
}

impl NativeAxiomRecord {
    /// Canonical [`NameId`] inside the owning [`ParsedExport`].
    pub fn name(&self) -> NameId {
        self.name
    }
    /// Transitive `krino.canon/0` bundle digest of this `_native` axiom.
    pub fn canonical_digest(&self) -> Digest {
        self.canonical_digest
    }
}

/// Report produced when `sorryAx` is reached in a target's axiom closure.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SorryAxReport {
    axiom: NameId,
    direct_users: Vec<NameId>,
}

impl SorryAxReport {
    /// Canonical [`NameId`] of `sorryAx`.
    pub fn axiom(&self) -> NameId {
        self.axiom
    }
    /// Every declaration in the target's axiom closure whose own type, value,
    /// or recursor rule `rhs` directly references `sorryAx`, in deterministic
    /// component-wise name order.
    pub fn direct_users(&self) -> &[NameId] {
        &self.direct_users
    }
}

/// Detailed record for an axiom classified as [`AxiomClass::Other`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct OtherAxiomRecord {
    name: NameId,
    impersonated_standard: bool,
    legacy_native: bool,
    canonical_digest: Option<Digest>,
}

impl OtherAxiomRecord {
    pub fn name(&self) -> NameId {
        self.name
    }
    /// `true` when the axiom's name equals `propext`, `Classical.choice`, or
    /// `Quot.sound` while its transitive `krino.canon/0` digest disagrees with
    /// the pinned standard definition.
    pub fn impersonated_standard(&self) -> bool {
        self.impersonated_standard
    }
    /// `true` when the axiom is one of `Lean.trustCompiler`,
    /// `Lean.ofReduceNat`, or `Lean.ofReduceBool`.
    pub fn legacy_native(&self) -> bool {
        self.legacy_native
    }
    /// Transitive `krino.canon/0` bundle digest of this axiom (present for all
    /// [`AxiomClass::Other`] axioms).
    pub fn canonical_digest(&self) -> Option<Digest> {
        self.canonical_digest
    }
}

/// Completed proof-side axiom analysis for a single requested target.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TargetAxiomAnalysis {
    target: NameId,
    axioms: Vec<AxiomRecord>,
    standard: Vec<StandardAxiomKind>,
    sorry_ax: Option<SorryAxReport>,
    native: Vec<NameId>,
    native_records: Vec<NativeAxiomRecord>,
    other: Vec<OtherAxiomRecord>,
}

impl TargetAxiomAnalysis {
    pub fn target(&self) -> NameId {
        self.target
    }
    /// All axioms reached in this target's axiom closure, sorted by canonical
    /// component-wise name order.
    pub fn axioms(&self) -> &[AxiomRecord] {
        &self.axioms
    }
    /// Standard axioms reached in this target's closure (in canonical order).
    pub fn standard(&self) -> &[StandardAxiomKind] {
        &self.standard
    }
    /// Present iff `sorryAx` is reached in this target's closure, listing all
    /// direct users of `sorryAx`.
    pub fn sorry_ax(&self) -> Option<&SorryAxReport> {
        self.sorry_ax.as_ref()
    }
    /// Report-only list of axioms with a `_native` name segment (never an
    /// allowlist).
    pub fn native(&self) -> &[NameId] {
        &self.native
    }
    /// Report-only records for axioms with a `_native` name segment, including
    /// each axiom's transitive `krino.canon/0` bundle digest.
    pub fn native_records(&self) -> &[NativeAxiomRecord] {
        &self.native_records
    }
    /// All other axioms (custom axioms, standard-axiom impersonators, and
    /// legacy native axioms).
    pub fn other(&self) -> &[OtherAxiomRecord] {
        &self.other
    }
    /// Returns `true` iff this analyzed target depends on zero axioms.
    pub fn is_axiom_free(&self) -> bool {
        self.axioms.is_empty()
    }
    /// Returns `true` iff every axiom used by this target is a digest-matched
    /// standard axiom (i.e. no `sorryAx`, no `_native`, and no `Other`).
    pub fn has_only_standard_axioms(&self) -> bool {
        self.sorry_ax.is_none() && self.native.is_empty() && self.other.is_empty()
    }
}

/// Completed proof-side axiom analysis for all requested targets in an export.
///
/// Can only be constructed on a successful, error-free analysis pass; never
/// represents an uncomputed or failed analysis.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExportAnalysis {
    proof_sha256: Digest,
    targets: Vec<TargetAxiomAnalysis>,
    export_declared_non_standard_axioms: Vec<NameId>,
}

impl ExportAnalysis {
    /// SHA-256 digest of the [`ParsedExport`] from which this analysis was
    /// computed.
    pub const fn proof_sha256(&self) -> Digest {
        self.proof_sha256
    }

    /// Per-target analysis results in the exact order requested.
    pub fn targets(&self) -> &[TargetAxiomAnalysis] {
        &self.targets
    }

    /// Looks up the completed analysis for `target`.
    pub fn target(&self, target: NameId) -> Option<&TargetAxiomAnalysis> {
        self.targets.iter().find(|t| t.target == target)
    }

    /// Every `DeclKind::Axiom` declared anywhere in the export except genuine
    /// digest-matched standard axioms (`propext`, `Classical.choice`,
    /// `Quot.sound`), sorted in canonical component-wise name order.
    ///
    /// Explicitly includes `sorryAx`, `_native` axioms, legacy-native axioms,
    /// impersonated standard axioms, and ordinary custom axioms.
    pub fn export_declared_non_standard_axioms(&self) -> &[NameId] {
        &self.export_declared_non_standard_axioms
    }
}

/// Type-level separation between an uncomputed analysis slot and a completed
/// [`ExportAnalysis`] (which may legitimately contain targets with zero
/// axioms).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum AnalysisState {
    Uncomputed,
    Computed(ExportAnalysis),
}

/// Machine-readable reason proof-side axiom analysis failed (fail closed).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum AnalysisErrorKind {
    EmptyTargets,
    InvalidTarget,
    DuplicateTarget,
    MissingTarget,
    UndeclaredConstant,
    DuplicateLevelParam,
    UndeclaredLevelParam,
    ExportLoad(ExportLoadErrorKind),
}

/// All non-`ExportLoad` analysis error kinds.
pub const ALL_ANALYSIS_ERROR_KINDS: &[AnalysisErrorKind] = &[
    AnalysisErrorKind::EmptyTargets,
    AnalysisErrorKind::InvalidTarget,
    AnalysisErrorKind::DuplicateTarget,
    AnalysisErrorKind::MissingTarget,
    AnalysisErrorKind::UndeclaredConstant,
    AnalysisErrorKind::DuplicateLevelParam,
    AnalysisErrorKind::UndeclaredLevelParam,
];

impl fmt::Display for AnalysisErrorKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::EmptyTargets => f.write_str("empty target list"),
            Self::InvalidTarget => f.write_str("invalid target constant name"),
            Self::DuplicateTarget => f.write_str("duplicate target constant name"),
            Self::MissingTarget => f.write_str("requested target constant is not declared"),
            Self::UndeclaredConstant => f.write_str("closure referenced undeclared constant"),
            Self::DuplicateLevelParam => f.write_str("declaration repeats a universe level param"),
            Self::UndeclaredLevelParam => {
                f.write_str("declaration references an undeclared universe level param")
            }
            Self::ExportLoad(k) => write!(f, "failed loading handoff export ({k})"),
        }
    }
}

define_error!(
    "Error returned when proof-side axiom analysis fails (fail closed).",
    AnalysisError,
    AnalysisErrorKind
);

impl From<ExportLoadError> for AnalysisError {
    fn from(err: ExportLoadError) -> Self {
        let bounded = crate::render::truncate_diagnostic_text(
            err.message(),
            crate::render::MAX_RENDERED_NAME_CHARS,
        );
        Self::new(AnalysisErrorKind::ExportLoad(err.kind()), bounded.as_str())
    }
}

fn from_canon_error(export: &ParsedExport, err: CanonError) -> AnalysisError {
    match err {
        CanonError::DuplicateLevelParam { decl, param } => AnalysisError::new(
            AnalysisErrorKind::DuplicateLevelParam,
            format!(
                "declaration {:?} repeats level param {:?}",
                export.name_components(decl),
                export.name_components(param)
            ),
        ),
        CanonError::UndeclaredLevelParam { decl, param } => AnalysisError::new(
            AnalysisErrorKind::UndeclaredLevelParam,
            format!(
                "declaration {:?} references undeclared level param {:?}",
                export.name_components(decl),
                export.name_components(param)
            ),
        ),
        CanonError::UndeclaredConstant { name } => AnalysisError::new(
            AnalysisErrorKind::UndeclaredConstant,
            format!(
                "constant {:?} is not declared",
                export.name_components(name)
            ),
        ),
        CanonError::MissingImplicitLiteralDep { label } => AnalysisError::new(
            AnalysisErrorKind::UndeclaredConstant,
            format!("missing implicit literal dependency {label}"),
        ),
    }
}

/// Analyzes every target recorded on `export` using the proof-side axiom
/// closure.
pub fn analyze_export(export: &ParsedExport) -> Result<ExportAnalysis, AnalysisError> {
    if export.targets().is_empty() {
        return Err(AnalysisError::new(
            AnalysisErrorKind::EmptyTargets,
            "export contains no targets",
        ));
    }
    analyze_target_ids(export, export.targets())
}

/// Resolves `targets` inside `export` (verifying non-empty, valid, unique, and
/// structurally declared) and analyzes each target independently.
pub fn analyze_export_targets(
    export: &ParsedExport,
    targets: &[&str],
) -> Result<ExportAnalysis, AnalysisError> {
    if targets.is_empty() {
        return Err(AnalysisError::new(
            AnalysisErrorKind::EmptyTargets,
            "target list is empty",
        ));
    }
    let mut seen = HashSet::with_capacity(targets.len());
    let mut ids = Vec::with_capacity(targets.len());
    for &t in targets {
        if !is_valid_target_name(t) {
            return Err(AnalysisError::new(
                AnalysisErrorKind::InvalidTarget,
                format!("invalid target {t:?}"),
            ));
        }
        if !seen.insert(t) {
            return Err(AnalysisError::new(
                AnalysisErrorKind::DuplicateTarget,
                format!("duplicate target {t:?}"),
            ));
        }
        // `resolve_target` only proves the name exists in the name table;
        // verify it is also declared before proceeding.
        let Some(id) = export.resolve_target(t) else {
            return Err(AnalysisError::new(
                AnalysisErrorKind::MissingTarget,
                format!("target {t:?} not found in export"),
            ));
        };
        if export.decl(id).is_none() {
            return Err(AnalysisError::new(
                AnalysisErrorKind::MissingTarget,
                format!("target {t:?} is not declared in export"),
            ));
        }
        ids.push(id);
    }
    analyze_target_ids(export, &ids)
}

/// Loads the proof-side export from `handoff` in a single digest-verified pass
/// and runs proof-side axiom analysis over its manifest targets.
pub fn analyze_handoff_proof(
    handoff: &CheckedHandoff,
    limits: ExportLimits,
) -> Result<(ParsedExport, ExportAnalysis), AnalysisError> {
    let parsed = load_proof_from_handoff(handoff, limits)?;
    let analysis = analyze_export(&parsed)?;
    Ok((parsed, analysis))
}

struct AnalysisCtx<'a> {
    export: &'a ParsedExport,
    ranks: NameRanks,
    lp_mask: LevelParamMask,
    sorry_id: Option<NameId>,
    expr_uses_sorry: Vec<bool>,
    validated_decls: Vec<bool>,
    bundle_cache: HashMap<NameId, Digest>,
}

fn analyze_target_ids(
    export: &ParsedExport,
    target_ids: &[NameId],
) -> Result<ExportAnalysis, AnalysisError> {
    let sorry_id = export.lookup_name(&[NameComponent::Str("sorryAx")]);
    let mut ctx = AnalysisCtx {
        export,
        ranks: NameRanks::build(export),
        lp_mask: LevelParamMask::build(export),
        sorry_id,
        expr_uses_sorry: compute_expr_uses_sorry(export, sorry_id),
        validated_decls: vec![false; export.unique_name_count()],
        bundle_cache: HashMap::new(),
    };

    let mut out = Vec::with_capacity(target_ids.len());
    for &tid in target_ids {
        out.push(ctx.analyze_single_target(tid)?);
    }
    let export_declared_non_standard_axioms = ctx.collect_export_non_standard_axioms()?;
    Ok(ExportAnalysis {
        proof_sha256: export.summary().sha256,
        targets: out,
        export_declared_non_standard_axioms,
    })
}

/// Computes in strict `O(E)` bottom-up topological order whether each `ExprId`
/// contains a `Const("sorryAx", _)` or a `Proj` whose `type_name` is `sorryAx`
/// anywhere in its DAG.
fn compute_expr_uses_sorry(export: &ParsedExport, sorry_id: Option<NameId>) -> Vec<bool> {
    let count = export.expr_count();
    let mut uses = vec![false; count];
    let Some(sid) = sorry_id else {
        return uses;
    };
    for raw in 0..count {
        let eid = ExprId::from_raw(raw as u32);
        uses[raw] = match export.expr(eid) {
            ExprNode::Const { name, .. } => name == sid,
            ExprNode::App { func, arg } => uses[func.raw() as usize] || uses[arg.raw() as usize],
            ExprNode::Lam { ty, body, .. } | ExprNode::ForallE { ty, body, .. } => {
                uses[ty.raw() as usize] || uses[body.raw() as usize]
            }
            ExprNode::LetE {
                ty, value, body, ..
            } => uses[ty.raw() as usize] || uses[value.raw() as usize] || uses[body.raw() as usize],
            ExprNode::Proj {
                type_name,
                struct_expr,
                ..
            } => type_name == sid || uses[struct_expr.raw() as usize],
            ExprNode::BVar(_) | ExprNode::Sort(_) | ExprNode::NatVal(_) | ExprNode::StrVal(_) => {
                false
            }
        };
    }
    uses
}

fn decl_directly_uses_sorry(
    decl: &crate::export::DeclRecord,
    sorry_id: NameId,
    expr_uses_sorry: &[bool],
) -> bool {
    if decl.name() == sorry_id {
        return false;
    }
    if expr_uses_sorry[decl.ty().raw() as usize] {
        return true;
    }
    match decl.kind() {
        DeclKind::Def { value, .. }
        | DeclKind::Opaque { value, .. }
        | DeclKind::Thm { value, .. } => expr_uses_sorry[value.raw() as usize],
        DeclKind::InductiveRec { rules, .. } => rules
            .iter()
            .any(|r| expr_uses_sorry[r.rhs().raw() as usize]),
        DeclKind::Axiom
        | DeclKind::Quot { .. }
        | DeclKind::InductiveType { .. }
        | DeclKind::InductiveCtor { .. } => false,
    }
}

impl AnalysisCtx<'_> {
    fn axiom_bundle_digest(&mut self, ax_id: NameId) -> Result<Digest, AnalysisError> {
        if let Some(&cached) = self.bundle_cache.get(&ax_id) {
            return Ok(cached);
        }
        let computed = canon::canonical_axiom_bundle_digest(self.export, ax_id, &self.ranks)
            .map_err(|e| from_canon_error(self.export, e))?;
        self.bundle_cache.insert(ax_id, computed);
        Ok(computed)
    }

    fn collect_export_non_standard_axioms(&mut self) -> Result<Vec<NameId>, AnalysisError> {
        let export = self.export;
        let mut non_standard = Vec::new();
        for decl in export.decls() {
            if !matches!(decl.kind(), DeclKind::Axiom) {
                continue;
            }
            let ax_id = decl.name();
            let comps = export.name_components(ax_id);
            if let Some(std_kind) = match_standard_axiom_name(&comps) {
                let idx = ax_id.raw() as usize;
                if !self.validated_decls[idx] {
                    canon::validate_decl_level_params(export, decl, &self.lp_mask)
                        .map_err(|e| from_canon_error(export, e))?;
                    self.validated_decls[idx] = true;
                }
                let digest = self.axiom_bundle_digest(ax_id)?;
                if digest == expected_standard_axiom_digest(std_kind) {
                    continue;
                }
            }
            non_standard.push(ax_id);
        }
        non_standard.sort_unstable_by_key(|&id| self.ranks.rank(id));
        Ok(non_standard)
    }

    /// Dedicated proof-side axiom-closure walk (non-recursive explicit stack +
    /// visited bitsets; never shared with statement comparison).
    fn analyze_single_target(
        &mut self,
        target: NameId,
    ) -> Result<TargetAxiomAnalysis, AnalysisError> {
        let export = self.export;
        if export.decl(target).is_none() {
            return Err(AnalysisError::new(
                AnalysisErrorKind::MissingTarget,
                format!(
                    "target {:?} is not declared",
                    export.name_components(target)
                ),
            ));
        }

        let mut walk = canon::DeclWalk::new(export);
        let mut visited_exprs = vec![false; export.expr_count()];
        let mut expr_stack: Vec<ExprId> = Vec::new();
        let mut reached_axioms: Vec<NameId> = Vec::new();
        let mut direct_sorry_users: Vec<NameId> = Vec::new();
        walk.push(target);

        while let Some(cid) = walk.pop() {
            let Some(decl) = export.decl(cid) else {
                return Err(AnalysisError::new(
                    AnalysisErrorKind::UndeclaredConstant,
                    format!("constant {:?} is not declared", export.name_components(cid)),
                ));
            };
            let decl_idx = cid.raw() as usize;
            if !self.validated_decls[decl_idx] {
                canon::validate_decl_level_params(export, decl, &self.lp_mask)
                    .map_err(|e| from_canon_error(export, e))?;
                self.validated_decls[decl_idx] = true;
            }

            if let Some(sid) = self.sorry_id
                && decl_directly_uses_sorry(decl, sid, &self.expr_uses_sorry)
            {
                direct_sorry_users.push(cid);
            }

            expr_stack.push(decl.ty());
            match decl.kind() {
                DeclKind::Axiom => {
                    reached_axioms.push(cid);
                }
                DeclKind::Quot { .. } => {}
                DeclKind::Def { value, .. }
                | DeclKind::Opaque { value, .. }
                | DeclKind::Thm { value, .. } => {
                    expr_stack.push(*value);
                }
                DeclKind::InductiveType {
                    block, all, ctors, ..
                } => {
                    walk.push_block(export, *block);
                    for &m in all.iter().chain(ctors.iter()) {
                        walk.push(m);
                    }
                }
                DeclKind::InductiveCtor { block, induct, .. } => {
                    walk.push_block(export, *block);
                    walk.push(*induct);
                }
                DeclKind::InductiveRec {
                    block, all, rules, ..
                } => {
                    walk.push_block(export, *block);
                    for &m in all {
                        walk.push(m);
                    }
                    for rule in rules {
                        walk.push(rule.ctor());
                        expr_stack.push(rule.rhs());
                    }
                }
            }

            while let Some(eid) = expr_stack.pop() {
                let idx = eid.raw() as usize;
                if visited_exprs[idx] {
                    continue;
                }
                visited_exprs[idx] = true;
                match export.expr(eid) {
                    ExprNode::BVar(_) | ExprNode::Sort(_) => {}
                    ExprNode::Const { name, .. } => walk.push(name),
                    ExprNode::App { func, arg } => {
                        expr_stack.push(arg);
                        expr_stack.push(func);
                    }
                    ExprNode::Lam { ty, body, .. } | ExprNode::ForallE { ty, body, .. } => {
                        expr_stack.push(body);
                        expr_stack.push(ty);
                    }
                    ExprNode::LetE {
                        ty, value, body, ..
                    } => {
                        expr_stack.push(body);
                        expr_stack.push(value);
                        expr_stack.push(ty);
                    }
                    ExprNode::Proj {
                        type_name,
                        struct_expr,
                        ..
                    } => {
                        walk.push(type_name);
                        expr_stack.push(struct_expr);
                    }
                    ExprNode::NatVal(_) => {
                        let Some(nat) = export.implicit_nat() else {
                            return Err(AnalysisError::new(
                                AnalysisErrorKind::UndeclaredConstant,
                                "missing implicit Nat declaration for natVal literal",
                            ));
                        };
                        walk.push(nat);
                    }
                    ExprNode::StrVal(_) => {
                        let Some(char_of_nat) = export.implicit_char_of_nat() else {
                            return Err(AnalysisError::new(
                                AnalysisErrorKind::UndeclaredConstant,
                                "missing implicit Char.ofNat declaration for strVal literal",
                            ));
                        };
                        let Some(str_of_list) = export.implicit_string_of_list() else {
                            return Err(AnalysisError::new(
                                AnalysisErrorKind::UndeclaredConstant,
                                "missing implicit String.ofList declaration for strVal literal",
                            ));
                        };
                        walk.push(char_of_nat);
                        walk.push(str_of_list);
                    }
                }
            }
        }

        reached_axioms.sort_unstable_by_key(|&id| self.ranks.rank(id));
        direct_sorry_users.sort_unstable_by_key(|&id| self.ranks.rank(id));

        let mut axioms = Vec::with_capacity(reached_axioms.len());
        let mut standard = Vec::new();
        let mut sorry_ax: Option<SorryAxReport> = None;
        let mut native = Vec::new();
        let mut native_records = Vec::new();
        let mut other = Vec::new();

        for ax_id in reached_axioms {
            let comps = export.name_components(ax_id);
            if comps.as_slice() == [NameComponent::Str("sorryAx")] {
                axioms.push(AxiomRecord {
                    name: ax_id,
                    class: AxiomClass::SorryAx,
                    canonical_digest: None,
                });
                sorry_ax = Some(SorryAxReport {
                    axiom: ax_id,
                    direct_users: direct_sorry_users.clone(),
                });
                continue;
            }
            let digest = self.axiom_bundle_digest(ax_id)?;
            if let Some(std_kind) = match_standard_axiom_name(&comps) {
                if digest == expected_standard_axiom_digest(std_kind) {
                    axioms.push(AxiomRecord {
                        name: ax_id,
                        class: AxiomClass::Standard(std_kind),
                        canonical_digest: Some(digest),
                    });
                    standard.push(std_kind);
                } else {
                    axioms.push(AxiomRecord {
                        name: ax_id,
                        class: AxiomClass::Other {
                            impersonated_standard: true,
                            legacy_native: false,
                        },
                        canonical_digest: Some(digest),
                    });
                    other.push(OtherAxiomRecord {
                        name: ax_id,
                        impersonated_standard: true,
                        legacy_native: false,
                        canonical_digest: Some(digest),
                    });
                }
            } else if has_native_segment(&comps) {
                axioms.push(AxiomRecord {
                    name: ax_id,
                    class: AxiomClass::Native,
                    canonical_digest: Some(digest),
                });
                native.push(ax_id);
                native_records.push(NativeAxiomRecord {
                    name: ax_id,
                    canonical_digest: digest,
                });
            } else {
                let legacy_native = is_legacy_native_axiom_name(&comps);
                axioms.push(AxiomRecord {
                    name: ax_id,
                    class: AxiomClass::Other {
                        impersonated_standard: false,
                        legacy_native,
                    },
                    canonical_digest: Some(digest),
                });
                other.push(OtherAxiomRecord {
                    name: ax_id,
                    impersonated_standard: false,
                    legacy_native,
                    canonical_digest: Some(digest),
                });
            }
        }

        Ok(TargetAxiomAnalysis {
            target,
            axioms,
            standard,
            sorry_ax,
            native,
            native_records,
            other,
        })
    }
}

pub(crate) fn match_standard_axiom_name(comps: &[NameComponent<'_>]) -> Option<StandardAxiomKind> {
    match comps {
        [NameComponent::Str("propext")] => Some(StandardAxiomKind::Propext),
        [
            NameComponent::Str("Classical"),
            NameComponent::Str("choice"),
        ] => Some(StandardAxiomKind::ClassicalChoice),
        [NameComponent::Str("Quot"), NameComponent::Str("sound")] => {
            Some(StandardAxiomKind::QuotSound)
        }
        _ => None,
    }
}

pub(crate) fn has_native_segment(comps: &[NameComponent<'_>]) -> bool {
    comps
        .iter()
        .any(|c| matches!(c, NameComponent::Str("_native")))
}

pub(crate) fn is_legacy_native_axiom_name(comps: &[NameComponent<'_>]) -> bool {
    matches!(
        comps,
        [
            NameComponent::Str("Lean"),
            NameComponent::Str("trustCompiler")
        ] | [
            NameComponent::Str("Lean"),
            NameComponent::Str("ofReduceNat")
        ] | [
            NameComponent::Str("Lean"),
            NameComponent::Str("ofReduceBool")
        ]
    )
}

#[cfg(test)]
mod tests {
    use std::collections::HashSet;
    use std::io::Cursor;

    use super::*;
    use crate::export::parse_export_stream;

    const META: &str = r#"{"meta":{"exporter":{"name":"lean4export","version":"3.1.0"},"format":{"version":"3.1.0"},"lean":{"version":"4.37.1","githash":"6be762c4573d467cf3159beda61a8e74cc269a36"}}}"#;

    #[test]
    fn error_kind_catalogue_and_defensive_canon_mapping() {
        let set: HashSet<_> = ALL_ANALYSIS_ERROR_KINDS.iter().copied().collect();
        assert_eq!(set.len(), ALL_ANALYSIS_ERROR_KINDS.len());
        assert_eq!(set.len(), 7);
        for &k in ALL_ANALYSIS_ERROR_KINDS {
            assert!(!k.to_string().is_empty());
        }
        assert!(
            AnalysisErrorKind::ExportLoad(ExportLoadErrorKind::DigestMismatch)
                .to_string()
                .contains("manifest")
        );

        assert_eq!(StandardAxiomKind::Propext.as_str(), "propext");
        assert_eq!(
            StandardAxiomKind::ClassicalChoice.as_str(),
            "Classical.choice"
        );
        assert_eq!(StandardAxiomKind::QuotSound.as_str(), "Quot.sound");
        for k in [
            StandardAxiomKind::Propext,
            StandardAxiomKind::ClassicalChoice,
            StandardAxiomKind::QuotSound,
        ] {
            let _ = expected_standard_axiom_digest(k);
        }

        // Directly cover defensive CanonError variants that are unreachable on
        // parse_export_stream-validated ParsedExport inputs.
        let src = format!(
            "{META}\n\
             {{\"in\":1,\"str\":{{\"pre\":0,\"str\":\"A\"}}}}\n\
             {{\"ie\":0,\"sort\":0}}\n\
             {{\"axiom\":{{\"name\":1,\"levelParams\":[],\"type\":0,\"isUnsafe\":false}}}}\n"
        );
        let export = parse_export_stream(
            &mut Cursor::new(src.into_bytes()),
            &["A"],
            ExportLimits::default(),
        )
        .unwrap();
        let a = export.resolve_target("A").unwrap();
        assert_eq!(
            from_canon_error(&export, CanonError::UndeclaredConstant { name: a }).kind(),
            AnalysisErrorKind::UndeclaredConstant
        );
        assert_eq!(
            from_canon_error(
                &export,
                CanonError::MissingImplicitLiteralDep { label: "Nat" }
            )
            .kind(),
            AnalysisErrorKind::UndeclaredConstant
        );
        assert_eq!(
            from_canon_error(
                &export,
                CanonError::DuplicateLevelParam { decl: a, param: a }
            )
            .kind(),
            AnalysisErrorKind::DuplicateLevelParam
        );
        assert_eq!(
            from_canon_error(
                &export,
                CanonError::UndeclaredLevelParam { decl: a, param: a }
            )
            .kind(),
            AnalysisErrorKind::UndeclaredLevelParam
        );

        // Bounded truncation & unsafe-char escaping on `From<ExportLoadError>`.
        let huge = format!("bad\u{202E}key {}", "k".repeat(800));
        let err: AnalysisError =
            ExportLoadError::new(ExportLoadErrorKind::DigestMismatch, huge).into();
        assert_eq!(
            err.kind(),
            AnalysisErrorKind::ExportLoad(ExportLoadErrorKind::DigestMismatch)
        );
        assert!(err.message().starts_with("bad\\u{202E}key "));
        assert!(err.message().ends_with(" more characters]"));
        assert!(
            err.message()
                .chars()
                .all(|c| !crate::render::is_display_unsafe_char(c))
        );
    }
}
