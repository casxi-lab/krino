//! Trusted statement-side comparison between a proof-side export and a
//! statement-side export retained in memory.
//!
//! Uses a dedicated statement-comparison closure walk (separate from
//! [`crate::analyze`]'s proof-side axiom closure), isolates proof-side and
//! statement-side table indices at the type level, separates cross-declaration
//! ground union-find equivalence from per-declaration parametric union-find
//! equivalence, compares shared constants in deterministic canonical order
//! before checking the defensive set-difference invariant, and fails fast on
//! the first mismatch (discarding union-find state so no mismatch can pollute
//! subsequent comparisons).

use std::cmp::Ordering;
use std::collections::{HashMap, HashSet};
use std::error::Error;
use std::fmt;

use crate::canon::{self, CanonError, DeclWalk, LevelParamMask};
use crate::export::{
    BlockId, DeclKind, ExportLimits, ExportLoadError, ExportLoadErrorKind, ExprId, ExprNode,
    LevelId, LevelNode, NameComponent, NameId, NameNode, ParsedExport, is_valid_target_name,
    load_proof_from_handoff, load_statement_from_handoff,
};
use crate::render::{self, BoundedText, RenderedProposition};
use crate::seal::CheckedHandoff;
use crate::sha256::Digest;

macro_rules! id_newtype {
    ($($name:ident($inner:ty)),+ $(,)?) => {
        $(#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)] struct $name($inner);)+
    };
}
id_newtype!(
    ProofNameId(NameId),
    StmtNameId(NameId),
    ProofExprId(ExprId),
    StmtExprId(ExprId),
    ProofLevelId(LevelId),
    StmtLevelId(LevelId),
    JointNameId(u32),
);

/// Scope of targets covered by a completed [`ExportComparison`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ComparisonScope {
    AllManifestTargets,
    AllExportTargets,
    SelectedTargets,
}

/// Outcome for a single compared target (fail-closed: mismatches return `Err`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum CompareOutcome {
    Match,
}

/// Completed statement-comparison result for one target theorem.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TargetComparison {
    target: BoundedText,
    proposition: RenderedProposition,
    compared_dep_count: usize,
    outcome: CompareOutcome,
}

impl TargetComparison {
    pub fn target(&self) -> &BoundedText {
        &self.target
    }
    pub fn proposition(&self) -> &RenderedProposition {
        &self.proposition
    }
    pub fn compared_dep_count(&self) -> usize {
        self.compared_dep_count
    }
    pub fn outcome(&self) -> CompareOutcome {
        self.outcome
    }
}

/// Completed statement comparison across all requested targets.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExportComparison {
    scope: ComparisonScope,
    proof_sha256: Digest,
    statement_sha256: Digest,
    targets: Vec<TargetComparison>,
    expr_comparison_steps: usize,
    level_comparison_steps: usize,
}

impl ExportComparison {
    pub fn scope(&self) -> ComparisonScope {
        self.scope
    }
    /// SHA-256 digest of the proof-side [`ParsedExport`] compared.
    pub const fn proof_sha256(&self) -> Digest {
        self.proof_sha256
    }
    /// SHA-256 digest of the statement-side [`ParsedExport`] compared.
    pub const fn statement_sha256(&self) -> Digest {
        self.statement_sha256
    }
    pub fn targets(&self) -> &[TargetComparison] {
        &self.targets
    }
    pub fn expr_comparison_steps(&self) -> usize {
        self.expr_comparison_steps
    }
    pub fn level_comparison_steps(&self) -> usize {
        self.level_comparison_steps
    }
}

/// Type-level separation between an uncomputed comparison slot and a completed
/// [`ExportComparison`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ComparisonState {
    Uncomputed,
    Computed(ExportComparison),
}

macro_rules! define_compare_error_kind {
    ($($variant:ident => $msg:literal),+ $(,)?) => {
        /// Machine-readable reason statement comparison failed (fail closed).
        #[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
        pub enum CompareErrorKind {
            $($variant,)+
            ExportLoad(ExportLoadErrorKind),
        }
        /// All non-`ExportLoad` statement-comparison error kinds.
        pub const ALL_COMPARE_ERROR_KINDS: &[CompareErrorKind] = &[$(CompareErrorKind::$variant,)+];
        impl fmt::Display for CompareErrorKind {
            fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                match self {
                    $(Self::$variant => f.write_str($msg),)+
                    Self::ExportLoad(k) => write!(f, "single-pass handoff load failed ({k})"),
                }
            }
        }
    };
}

define_compare_error_kind! {
    EmptyTargets => "target list is empty",
    InvalidTarget => "invalid target name",
    DuplicateTarget => "duplicate target name",
    TargetListMismatch => "proof and statement target lists differ",
    MissingStatementExport => "checked handoff has no statement-side export",
    MissingTarget => "target declaration missing from export",
    TargetKindMismatch => "target declaration is not a theorem",
    StatementNotAHole => "statement-side theorem body lacks direct sorryAx",
    DuplicateLevelParam => "duplicate universe level parameter",
    UndeclaredLevelParam => "undeclared universe level parameter",
    TargetLevelParamsMismatch => "target level parameter count differs",
    TargetTypeMismatch => "target theorem type differs",
    DepKindMismatch => "shared dependency declaration kind differs",
    DepLevelParamsMismatch => "shared dependency level parameter count differs",
    DepTypeMismatch => "shared dependency type differs",
    DefValueMismatch => "shared def value differs",
    DefHintsMismatch => "shared def reducibility hints differ",
    OpaqueValueMismatch => "shared opaque value differs",
    InductiveMismatch => "shared inductive declaration differs",
    QuotKindMismatch => "shared quot kind differs",
    DepOnlyInProof => "dependency present only in proof export",
    DepOnlyInStatement => "dependency present only in statement export",
    UndeclaredConstant => "referenced constant or implicit literal undeclared",
    IndexOverflow => "combined export table size exceeds u32 index space",
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct CompareErrorInner {
    kind: CompareErrorKind,
    target_index: Option<usize>,
    target: Option<BoundedText>,
    subject: Option<BoundedText>,
    proof_sha256: Option<Digest>,
    statement_sha256: Option<Digest>,
    message: String,
}

/// Structured fail-closed error returned by statement comparison.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CompareError(Box<CompareErrorInner>);

impl CompareError {
    fn new(kind: CompareErrorKind, subject: Option<BoundedText>, msg: impl Into<String>) -> Self {
        Self(Box::new(CompareErrorInner {
            kind,
            target_index: None,
            target: None,
            subject,
            proof_sha256: None,
            statement_sha256: None,
            message: msg.into(),
        }))
    }
    fn bare(kind: CompareErrorKind, msg: impl Into<String>) -> Self {
        Self::new(kind, None, msg)
    }
    fn named(
        kind: CompareErrorKind,
        exp: &ParsedExport,
        id: NameId,
        msg: impl Into<String>,
    ) -> Self {
        Self::new(kind, Some(render::render_name_bounded(exp, id)), msg)
    }
    fn with_target_at(mut self, index: usize, target: BoundedText) -> Self {
        self.0.target_index = Some(index);
        self.0.target = Some(target);
        self
    }
    fn with_export_digests(mut self, proof: Digest, statement: Digest) -> Self {
        self.0.proof_sha256 = Some(proof);
        self.0.statement_sha256 = Some(statement);
        self
    }
    fn with_optional_digests(mut self, proof: Option<Digest>, statement: Option<Digest>) -> Self {
        self.0.proof_sha256 = proof;
        self.0.statement_sha256 = statement;
        self
    }
    pub fn kind(&self) -> CompareErrorKind {
        self.0.kind
    }
    pub const fn target_index(&self) -> Option<usize> {
        self.0.target_index
    }
    pub fn target(&self) -> Option<&BoundedText> {
        self.0.target.as_ref()
    }
    pub fn subject(&self) -> Option<&BoundedText> {
        self.0.subject.as_ref()
    }
    pub const fn proof_sha256(&self) -> Option<Digest> {
        self.0.proof_sha256
    }
    pub const fn statement_sha256(&self) -> Option<Digest> {
        self.0.statement_sha256
    }
    pub fn message(&self) -> &str {
        &self.0.message
    }
}

impl fmt::Display for CompareError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let inner = &*self.0;
        match (&inner.target, &inner.subject) {
            (Some(t), Some(s)) if t != s => write!(
                f,
                "{} (target {}, subject {}): {}",
                inner.kind,
                t.as_str(),
                s.as_str(),
                inner.message
            ),
            (_, Some(s)) => write!(f, "{} ({}): {}", inner.kind, s.as_str(), inner.message),
            (Some(t), None) => {
                write!(
                    f,
                    "{} (target {}): {}",
                    inner.kind,
                    t.as_str(),
                    inner.message
                )
            }
            (None, None) => write!(f, "{}: {}", inner.kind, inner.message),
        }
    }
}

fn render_dotted_target(label: &str) -> BoundedText {
    let comps: Vec<NameComponent<'_>> = label
        .split('.')
        .map(|seg| {
            if crate::json::is_nat_decimal(seg)
                && let Ok(n) = seg.parse::<u64>()
            {
                NameComponent::Num(n)
            } else {
                NameComponent::Str(seg)
            }
        })
        .collect();
    render::render_name_components_bounded(&comps, render::MAX_RENDERED_NAME_CHARS)
}

impl Error for CompareError {}

fn format_load_error(side: Option<&str>, err: ExportLoadError) -> CompareError {
    let bounded = render::truncate_diagnostic_text(err.message(), render::MAX_RENDERED_NAME_CHARS);
    let msg = match side {
        Some(s) => format!("{s}: {}", bounded.as_str()),
        None => bounded.as_str().to_owned(),
    };
    CompareError::bare(CompareErrorKind::ExportLoad(err.kind()), msg)
}

fn compare_load_error(side: &str, err: ExportLoadError) -> CompareError {
    format_load_error(Some(side), err)
}

impl From<ExportLoadError> for CompareError {
    fn from(err: ExportLoadError) -> Self {
        format_load_error(None, err)
    }
}

fn check_combined_u32_tables(
    p_names: usize,
    s_names: usize,
    p_exprs: usize,
    s_exprs: usize,
    p_levels: usize,
    s_levels: usize,
) -> Result<(usize, usize), CompareError> {
    let check = |a: usize, b: usize, label: &str| -> Result<usize, CompareError> {
        let sum = a.checked_add(b).ok_or_else(|| {
            CompareError::bare(
                CompareErrorKind::IndexOverflow,
                format!("combined {label} count overflows usize"),
            )
        })?;
        if u32::try_from(sum).is_err() {
            return Err(CompareError::bare(
                CompareErrorKind::IndexOverflow,
                format!("combined {label} count exceeds u32::MAX"),
            ));
        }
        Ok(sum)
    };
    let _ = check(p_names, s_names, "name")?;
    let te = check(p_exprs, s_exprs, "expr")?;
    let tl = check(p_levels, s_levels, "level")?;
    Ok((te, tl))
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum JointSeg {
    Str(String),
    Num(u64),
}

/// Unified structural name table across `proof` and `statement` exports for
/// `O(1)` cross-export equality and exact component-wise canonical ordering.
struct JointNames {
    proof_to_joint: Vec<JointNameId>,
    stmt_to_joint: Vec<JointNameId>,
    ranks: Vec<u32>,
}

impl JointNames {
    fn build(proof: &ParsedExport, stmt: &ParsedExport) -> Self {
        let mut nodes: Vec<Option<(u32, JointSeg)>> = vec![None];
        let mut intern: HashMap<(u32, JointSeg), u32> = HashMap::new();
        let mut intern_export = |exp: &ParsedExport| {
            let mut map = vec![JointNameId(0); exp.unique_name_count()];
            for raw in 1..map.len() {
                let (pid, seg) = match exp.name(NameId::from_raw(raw as u32)) {
                    NameNode::Anonymous => continue,
                    NameNode::Str { parent, seg } => (*parent, JointSeg::Str(seg.clone())),
                    NameNode::Num { parent, idx } => (*parent, JointSeg::Num(*idx)),
                };
                let pj = map[pid.raw() as usize].0;
                let jid = *intern.entry((pj, seg.clone())).or_insert_with(|| {
                    let next = nodes.len() as u32;
                    nodes.push(Some((pj, seg)));
                    next
                });
                map[raw] = JointNameId(jid);
            }
            map
        };
        let (proof_to_joint, stmt_to_joint) = (intern_export(proof), intern_export(stmt));

        let mut children: Vec<Vec<u32>> = vec![Vec::new(); nodes.len()];
        for (raw, node) in nodes.iter().enumerate().skip(1) {
            if let Some((parent, _)) = node {
                children[*parent as usize].push(raw as u32);
            }
        }
        for kids in &mut children {
            if kids.len() > 1 {
                kids.sort_unstable_by(|&a, &b| {
                    nodes[a as usize]
                        .as_ref()
                        .map(|n| &n.1)
                        .cmp(&nodes[b as usize].as_ref().map(|n| &n.1))
                });
            }
        }
        let mut ranks = vec![0u32; nodes.len()];
        let (mut stack, mut next_rank) = (vec![0u32], 0u32);
        while let Some(id) = stack.pop() {
            ranks[id as usize] = next_rank;
            next_rank += 1;
            stack.extend(children[id as usize].iter().rev().copied());
        }
        Self {
            proof_to_joint,
            stmt_to_joint,
            ranks,
        }
    }

    fn proof(&self, id: ProofNameId) -> JointNameId {
        self.proof_to_joint[id.0.raw() as usize]
    }
    fn stmt(&self, id: StmtNameId) -> JointNameId {
        self.stmt_to_joint[id.0.raw() as usize]
    }
    fn rank(&self, id: JointNameId) -> u32 {
        self.ranks[id.0 as usize]
    }
    fn count(&self) -> usize {
        self.ranks.len()
    }
}

/// Epoch-stamped union-find over `0..len` (shared across declarations for
/// ground subtrees; reset in `O(1)` per declaration pair for parametric ones).
struct EpochUnionFind {
    parent: Vec<u32>,
    rank: Vec<u8>,
    epoch: Vec<u32>,
    cur_epoch: u32,
}

impl EpochUnionFind {
    fn new(len: usize) -> Self {
        Self {
            parent: vec![0; len],
            rank: vec![0; len],
            epoch: vec![0; len],
            cur_epoch: 1,
        }
    }

    fn reset(&mut self) {
        self.cur_epoch = self.cur_epoch.wrapping_add(1);
        if self.cur_epoch == 0 {
            self.epoch.fill(0);
            self.cur_epoch = 1;
        }
    }

    fn find(&mut self, mut x: u32) -> u32 {
        let mut root = x;
        loop {
            let i = root as usize;
            if self.epoch[i] != self.cur_epoch {
                self.epoch[i] = self.cur_epoch;
                self.parent[i] = root;
                self.rank[i] = 0;
                break;
            }
            if self.parent[i] == root {
                break;
            }
            root = self.parent[i];
        }
        while self.parent[x as usize] != root {
            let next = self.parent[x as usize];
            self.parent[x as usize] = root;
            x = next;
        }
        root
    }

    fn union_if_distinct(&mut self, a: u32, b: u32) -> bool {
        let (ra, rb) = (self.find(a), self.find(b));
        if ra == rb {
            return false;
        }
        match self.rank[ra as usize].cmp(&self.rank[rb as usize]) {
            Ordering::Less => self.parent[ra as usize] = rb,
            Ordering::Greater => self.parent[rb as usize] = ra,
            Ordering::Equal => {
                self.parent[rb as usize] = ra;
                self.rank[ra as usize] = self.rank[ra as usize].saturating_add(1);
            }
        }
        true
    }
}

/// Computes in `O(E)` bottom-up order whether each statement-side expression
/// directly contains `ExprNode::Const { name: sorryAx, .. }`.
fn compute_stmt_has_sorry_const(stmt: &ParsedExport) -> Vec<bool> {
    let mut has = vec![false; stmt.expr_count()];
    let Some(sid) = stmt.lookup_name(&[NameComponent::Str("sorryAx")]) else {
        return has;
    };
    for raw in 0..has.len() {
        has[raw] = match stmt.expr(ExprId::from_raw(raw as u32)) {
            ExprNode::Const { name, .. } => name == sid,
            ExprNode::App { func, arg } => has[func.raw() as usize] || has[arg.raw() as usize],
            ExprNode::Lam { ty, body, .. } | ExprNode::ForallE { ty, body, .. } => {
                has[ty.raw() as usize] || has[body.raw() as usize]
            }
            ExprNode::LetE {
                ty, value, body, ..
            } => has[ty.raw() as usize] || has[value.raw() as usize] || has[body.raw() as usize],
            ExprNode::Proj { struct_expr, .. } => has[struct_expr.raw() as usize],
            ExprNode::BVar(_) | ExprNode::Sort(_) | ExprNode::NatVal(_) | ExprNode::StrVal(_) => {
                false
            }
        };
    }
    has
}

/// Dedicated statement-comparison dependency closure walk (separate from
/// `analyze.rs`'s proof-side axiom closure): starts strictly from `root_ty`,
/// follows `def`/`opaque` values and full `inductive` blocks (including all
/// `rec.rules[i].rhs`), `proj.typeName`, and implicit literals, while treating
/// referenced `thm`/`axiom`/`quot` declarations by type only.
fn collect_statement_closure(
    side: &str,
    export: &ParsedExport,
    root_ty: ExprId,
) -> Result<Vec<NameId>, CompareError> {
    use CompareErrorKind as E;
    let (mut walk, mut visited) = (DeclWalk::new(export), vec![false; export.expr_count()]);
    let (mut stack, mut deps) = (vec![root_ty], Vec::new());
    let miss = |l| {
        CompareError::bare(
            E::UndeclaredConstant,
            format!("{side}: missing implicit {l}"),
        )
    };
    loop {
        while let Some(eid) = stack.pop() {
            if std::mem::replace(&mut visited[eid.raw() as usize], true) {
                continue;
            }
            match export.expr(eid) {
                ExprNode::BVar(_) | ExprNode::Sort(_) => {}
                ExprNode::Const { name, .. } => walk.push(name),
                ExprNode::App { func, arg } => stack.extend([arg, func]),
                ExprNode::Lam { ty, body, .. } | ExprNode::ForallE { ty, body, .. } => {
                    stack.extend([body, ty]);
                }
                ExprNode::LetE {
                    ty, value, body, ..
                } => stack.extend([body, value, ty]),
                ExprNode::Proj {
                    type_name,
                    struct_expr,
                    ..
                } => {
                    walk.push(type_name);
                    stack.push(struct_expr);
                }
                ExprNode::NatVal(_) => walk.push(export.implicit_nat().ok_or_else(|| miss("Nat"))?),
                ExprNode::StrVal(_) => {
                    walk.push(
                        export
                            .implicit_char_of_nat()
                            .ok_or_else(|| miss("Char.ofNat"))?,
                    );
                    walk.push(
                        export
                            .implicit_string_of_list()
                            .ok_or_else(|| miss("String.ofList"))?,
                    );
                }
            }
        }
        let Some(cid) = walk.pop() else {
            break;
        };
        let Some(decl) = export.decl(cid) else {
            return Err(CompareError::named(
                E::UndeclaredConstant,
                export,
                cid,
                format!("{side}: undeclared constant"),
            ));
        };
        deps.push(cid);
        stack.push(decl.ty());
        match decl.kind() {
            DeclKind::Def { value, .. } | DeclKind::Opaque { value, .. } => stack.push(*value),
            DeclKind::InductiveType {
                block, all, ctors, ..
            } => {
                walk.push_block(export, *block);
                all.iter().chain(ctors).for_each(|&m| walk.push(m));
            }
            DeclKind::InductiveCtor { block, induct, .. } => {
                walk.push_block(export, *block);
                walk.push(*induct);
            }
            DeclKind::InductiveRec {
                block, all, rules, ..
            } => {
                walk.push_block(export, *block);
                all.iter().for_each(|&m| walk.push(m));
                for r in rules {
                    walk.push(r.ctor());
                    stack.push(r.rhs());
                }
            }
            DeclKind::Thm { .. } | DeclKind::Axiom | DeclKind::Quot { .. } => {}
        }
    }
    Ok(deps)
}

fn from_canon_error(side: &str, exp: &ParsedExport, err: CanonError) -> CompareError {
    use {CanonError as C, CompareErrorKind as E};
    match err {
        C::DuplicateLevelParam { decl, param } => {
            let p = render::render_name_bounded(exp, param);
            CompareError::named(
                E::DuplicateLevelParam,
                exp,
                decl,
                format!("{side}: duplicate level param {}", p.as_str()),
            )
        }
        C::UndeclaredLevelParam { decl, param } => {
            let p = render::render_name_bounded(exp, param);
            CompareError::named(
                E::UndeclaredLevelParam,
                exp,
                decl,
                format!("{side}: undeclared level param {}", p.as_str()),
            )
        }
        C::UndeclaredConstant { name } => CompareError::named(
            E::UndeclaredConstant,
            exp,
            name,
            format!("{side}: undeclared constant"),
        ),
        C::MissingImplicitLiteralDep { label } => CompareError::bare(
            E::UndeclaredConstant,
            format!("{side}: missing implicit {label}"),
        ),
    }
}

fn validate_decl_once(
    side: &str,
    export: &ParsedExport,
    validated: &mut [bool],
    mask: &LevelParamMask,
    id: NameId,
) -> Result<(), CompareError> {
    let idx = id.raw() as usize;
    if !validated[idx]
        && let Some(decl) = export.decl(id)
    {
        canon::validate_decl_level_params(export, decl, mask)
            .map_err(|e| from_canon_error(side, export, e))?;
        validated[idx] = true;
    }
    Ok(())
}

struct CompareCtx<'a> {
    proof: &'a ParsedExport,
    stmt: &'a ParsedExport,
    joint: JointNames,
    proof_lp_mask: LevelParamMask,
    stmt_lp_mask: LevelParamMask,
    validated_proof: Vec<bool>,
    validated_stmt: Vec<bool>,
    verified_shared: Vec<bool>,
    stmt_has_sorry: Vec<bool>,
    ground_expr_uf: EpochUnionFind,
    param_expr_uf: EpochUnionFind,
    ground_level_uf: EpochUnionFind,
    param_level_uf: EpochUnionFind,
    expr_steps: usize,
    level_steps: usize,
}

impl<'a> CompareCtx<'a> {
    fn new(proof: &'a ParsedExport, stmt: &'a ParsedExport) -> Result<Self, CompareError> {
        let (te, tl) = check_combined_u32_tables(
            proof.unique_name_count(),
            stmt.unique_name_count(),
            proof.expr_count(),
            stmt.expr_count(),
            proof.level_count(),
            stmt.level_count(),
        )?;
        let joint = JointNames::build(proof, stmt);
        let joint_count = joint.count();
        Ok(Self {
            proof,
            stmt,
            joint,
            proof_lp_mask: LevelParamMask::build(proof),
            stmt_lp_mask: LevelParamMask::build(stmt),
            validated_proof: vec![false; proof.unique_name_count()],
            validated_stmt: vec![false; stmt.unique_name_count()],
            verified_shared: vec![false; joint_count],
            stmt_has_sorry: compute_stmt_has_sorry_const(stmt),
            ground_expr_uf: EpochUnionFind::new(te),
            param_expr_uf: EpochUnionFind::new(te),
            ground_level_uf: EpochUnionFind::new(tl),
            param_level_uf: EpochUnionFind::new(tl),
            expr_steps: 0,
            level_steps: 0,
        })
    }

    fn reset_param_memo(&mut self) {
        self.param_expr_uf.reset();
        self.param_level_uf.reset();
    }

    fn levels_equal(
        &mut self,
        p_root: ProofLevelId,
        s_root: StmtLevelId,
        p_lp: &HashMap<NameId, u32>,
        s_lp: &HashMap<NameId, u32>,
    ) -> bool {
        let p_n = self.proof.level_count() as u32;
        let mut stack = vec![(p_root, s_root)];
        while let Some((p_id, s_id)) = stack.pop() {
            let p_has = self.proof_lp_mask.level_has_param[p_id.0.raw() as usize];
            if p_has != self.stmt_lp_mask.level_has_param[s_id.0.raw() as usize] {
                return false;
            }
            let uf = if !p_has {
                &mut self.ground_level_uf
            } else {
                &mut self.param_level_uf
            };
            if !uf.union_if_distinct(p_id.0.raw(), p_n + s_id.0.raw()) {
                continue;
            }
            self.level_steps += 1;
            match (self.proof.level(p_id.0), self.stmt.level(s_id.0)) {
                (LevelNode::Zero, LevelNode::Zero) => {}
                (LevelNode::Succ(a), LevelNode::Succ(b)) => {
                    stack.push((ProofLevelId(a), StmtLevelId(b)))
                }
                (LevelNode::Max(a1, a2), LevelNode::Max(b1, b2))
                | (LevelNode::Imax(a1, a2), LevelNode::Imax(b1, b2)) => {
                    stack.extend([
                        (ProofLevelId(a2), StmtLevelId(b2)),
                        (ProofLevelId(a1), StmtLevelId(b1)),
                    ]);
                }
                (LevelNode::Param(pa), LevelNode::Param(pb)) if matches!((p_lp.get(&pa), s_lp.get(&pb)), (Some(a), Some(b)) if a == b) =>
                    {}
                _ => return false,
            }
        }
        true
    }

    fn exprs_equal(
        &mut self,
        p_root: ProofExprId,
        s_root: StmtExprId,
        p_lp: &HashMap<NameId, u32>,
        s_lp: &HashMap<NameId, u32>,
    ) -> bool {
        let p_n = self.proof.expr_count() as u32;
        let mut stack = vec![(p_root, s_root)];
        while let Some((p_id, s_id)) = stack.pop() {
            let p_has = self.proof_lp_mask.expr_has_param[p_id.0.raw() as usize];
            if p_has != self.stmt_lp_mask.expr_has_param[s_id.0.raw() as usize] {
                return false;
            }
            let uf = if !p_has {
                &mut self.ground_expr_uf
            } else {
                &mut self.param_expr_uf
            };
            if !uf.union_if_distinct(p_id.0.raw(), p_n + s_id.0.raw()) {
                continue;
            }
            self.expr_steps += 1;
            match (self.proof.expr(p_id.0), self.stmt.expr(s_id.0)) {
                (ExprNode::BVar(a), ExprNode::BVar(b)) if a == b => {}
                (ExprNode::Sort(a), ExprNode::Sort(b))
                    if self.levels_equal(ProofLevelId(a), StmtLevelId(b), p_lp, s_lp) => {}
                (
                    ExprNode::Const {
                        name: na,
                        levels: la,
                    },
                    ExprNode::Const {
                        name: nb,
                        levels: lb,
                    },
                ) => {
                    let (lsa, lsb) = (self.proof.const_levels(la), self.stmt.const_levels(lb));
                    if self.joint.proof(ProofNameId(na)) != self.joint.stmt(StmtNameId(nb))
                        || lsa.len() != lsb.len()
                        || lsa.iter().zip(lsb).any(|(&a, &b)| {
                            !self.levels_equal(ProofLevelId(a), StmtLevelId(b), p_lp, s_lp)
                        })
                    {
                        return false;
                    }
                }
                (ExprNode::App { func: fa, arg: aa }, ExprNode::App { func: fb, arg: ab }) => {
                    stack.push((ProofExprId(aa), StmtExprId(ab)));
                    stack.push((ProofExprId(fa), StmtExprId(fb)));
                }
                (
                    ExprNode::Lam {
                        ty: ta, body: ba, ..
                    },
                    ExprNode::Lam {
                        ty: tb, body: bb, ..
                    },
                )
                | (
                    ExprNode::ForallE {
                        ty: ta, body: ba, ..
                    },
                    ExprNode::ForallE {
                        ty: tb, body: bb, ..
                    },
                ) => {
                    stack.push((ProofExprId(ba), StmtExprId(bb)));
                    stack.push((ProofExprId(ta), StmtExprId(tb)));
                }
                (
                    ExprNode::LetE {
                        ty: ta,
                        value: va,
                        body: ba,
                        ..
                    },
                    ExprNode::LetE {
                        ty: tb,
                        value: vb,
                        body: bb,
                        ..
                    },
                ) => {
                    stack.push((ProofExprId(ba), StmtExprId(bb)));
                    stack.push((ProofExprId(va), StmtExprId(vb)));
                    stack.push((ProofExprId(ta), StmtExprId(tb)));
                }
                (
                    ExprNode::Proj {
                        type_name: na,
                        idx: ia,
                        struct_expr: sa,
                    },
                    ExprNode::Proj {
                        type_name: nb,
                        idx: ib,
                        struct_expr: sb,
                    },
                ) if ia == ib
                    && self.joint.proof(ProofNameId(na)) == self.joint.stmt(StmtNameId(nb)) =>
                {
                    stack.push((ProofExprId(sa), StmtExprId(sb)));
                }
                // Literals are compared strictly by content, never by LitId.
                (ExprNode::NatVal(a), ExprNode::NatVal(b))
                    if self.proof.nat_val(a) == self.stmt.nat_val(b) => {}
                (ExprNode::StrVal(a), ExprNode::StrVal(b))
                    if self.proof.str_val(a) == self.stmt.str_val(b) => {}
                _ => return false,
            }
        }
        true
    }

    fn names_eq(&self, a: &[NameId], b: &[NameId]) -> bool {
        a.len() == b.len()
            && a.iter()
                .zip(b)
                .all(|(&p, &s)| self.joint.proof(ProofNameId(p)) == self.joint.stmt(StmtNameId(s)))
    }

    fn blocks_eq(&self, pb: BlockId, sb: BlockId) -> bool {
        let (p, s) = (
            self.proof.inductive_block(pb),
            self.stmt.inductive_block(sb),
        );
        self.names_eq(p.types(), s.types())
            && self.names_eq(p.ctors(), s.ctors())
            && self.names_eq(p.recs(), s.recs())
    }

    fn inductive_equal(
        &mut self,
        pk: &DeclKind,
        sk: &DeclKind,
        p_lp: &HashMap<NameId, u32>,
        s_lp: &HashMap<NameId, u32>,
    ) -> bool {
        use DeclKind::*;
        match (pk, sk) {
            (
                InductiveType {
                    block: pb,
                    num_params: a1,
                    num_indices: a2,
                    all: a3,
                    ctors: a4,
                    num_nested: a5,
                    is_rec: a6,
                    is_reflexive: a7,
                },
                InductiveType {
                    block: sb,
                    num_params: b1,
                    num_indices: b2,
                    all: b3,
                    ctors: b4,
                    num_nested: b5,
                    is_rec: b6,
                    is_reflexive: b7,
                },
            ) => {
                (a1, a2, a5, a6, a7) == (b1, b2, b5, b6, b7)
                    && self.names_eq(a3, b3)
                    && self.names_eq(a4, b4)
                    && self.blocks_eq(*pb, *sb)
            }
            (
                InductiveCtor {
                    block: pb,
                    induct: pi,
                    cidx: a1,
                    num_params: a2,
                    num_fields: a3,
                },
                InductiveCtor {
                    block: sb,
                    induct: si,
                    cidx: b1,
                    num_params: b2,
                    num_fields: b3,
                },
            ) => {
                (a1, a2, a3) == (b1, b2, b3)
                    && self.joint.proof(ProofNameId(*pi)) == self.joint.stmt(StmtNameId(*si))
                    && self.blocks_eq(*pb, *sb)
            }
            (
                InductiveRec {
                    block: pb,
                    all: pa,
                    num_params: a1,
                    num_indices: a2,
                    num_motives: a3,
                    num_minors: a4,
                    rules: pr,
                    k: a5,
                },
                InductiveRec {
                    block: sb,
                    all: sa,
                    num_params: b1,
                    num_indices: b2,
                    num_motives: b3,
                    num_minors: b4,
                    rules: sr,
                    k: b5,
                },
            ) => {
                (a1, a2, a3, a4, a5, pr.len()) == (b1, b2, b3, b4, b5, sr.len())
                    && self.names_eq(pa, sa)
                    && self.blocks_eq(*pb, *sb)
                    && pr.iter().zip(sr).all(|(x, y)| {
                        self.joint.proof(ProofNameId(x.ctor()))
                            == self.joint.stmt(StmtNameId(y.ctor()))
                            && x.nfields() == y.nfields()
                            && self.exprs_equal(
                                ProofExprId(x.rhs()),
                                StmtExprId(y.rhs()),
                                p_lp,
                                s_lp,
                            )
                    })
            }
            _ => false,
        }
    }

    fn val_p(&mut self, pid: ProofNameId) -> Result<(), CompareError> {
        validate_decl_once(
            "proof",
            self.proof,
            &mut self.validated_proof,
            &self.proof_lp_mask,
            pid.0,
        )
    }
    fn val_s(&mut self, sid: StmtNameId) -> Result<(), CompareError> {
        validate_decl_once(
            "statement",
            self.stmt,
            &mut self.validated_stmt,
            &self.stmt_lp_mask,
            sid.0,
        )
    }

    fn compare_shared_decl(
        &mut self,
        pid: ProofNameId,
        sid: StmtNameId,
    ) -> Result<(), CompareError> {
        use CompareErrorKind as E;
        let Some(p_decl) = self.proof.decl(pid.0) else {
            return Err(CompareError::named(
                E::UndeclaredConstant,
                self.proof,
                pid.0,
                "proof constant undeclared",
            ));
        };
        let Some(s_decl) = self.stmt.decl(sid.0) else {
            return Err(CompareError::named(
                E::UndeclaredConstant,
                self.stmt,
                sid.0,
                "statement constant undeclared",
            ));
        };
        self.val_p(pid)?;
        self.val_s(sid)?;
        let err = |k, m| Err(CompareError::named(k, self.stmt, sid.0, m));
        if std::mem::discriminant(p_decl.kind()) != std::mem::discriminant(s_decl.kind()) {
            return err(E::DepKindMismatch, "declaration kind differs");
        }
        if p_decl.level_params().len() != s_decl.level_params().len() {
            return err(E::DepLevelParamsMismatch, "level parameter count differs");
        }
        let p_lp = canon::build_level_param_map(p_decl)
            .map_err(|e| from_canon_error("proof", self.proof, e))?;
        let s_lp = canon::build_level_param_map(s_decl)
            .map_err(|e| from_canon_error("statement", self.stmt, e))?;
        self.reset_param_memo();
        if !self.exprs_equal(
            ProofExprId(p_decl.ty()),
            StmtExprId(s_decl.ty()),
            &p_lp,
            &s_lp,
        ) {
            return err(E::DepTypeMismatch, "shared dependency type differs");
        }
        match (p_decl.kind(), s_decl.kind()) {
            (
                DeclKind::Def {
                    value: pv,
                    hints: ph,
                    ..
                },
                DeclKind::Def {
                    value: sv,
                    hints: sh,
                    ..
                },
            ) => {
                // Compare def value before hints so hollowed defs report value mismatch first.
                if !self.exprs_equal(ProofExprId(*pv), StmtExprId(*sv), &p_lp, &s_lp) {
                    return err(E::DefValueMismatch, "shared def value differs");
                }
                if ph != sh {
                    return err(E::DefHintsMismatch, "shared def hints differ");
                }
            }
            (DeclKind::Opaque { value: pv, .. }, DeclKind::Opaque { value: sv, .. })
                if !self.exprs_equal(ProofExprId(*pv), StmtExprId(*sv), &p_lp, &s_lp) =>
            {
                return err(E::OpaqueValueMismatch, "shared opaque value differs");
            }
            (
                pk @ (DeclKind::InductiveType { .. }
                | DeclKind::InductiveCtor { .. }
                | DeclKind::InductiveRec { .. }),
                sk,
            ) if !self.inductive_equal(pk, sk, &p_lp, &s_lp) => {
                return err(E::InductiveMismatch, "shared inductive declaration differs");
            }
            (DeclKind::Quot { kind: pk }, DeclKind::Quot { kind: sk }) if pk != sk => {
                return err(E::QuotKindMismatch, "shared quot kind differs");
            }
            _ => {}
        }
        Ok(())
    }

    fn compare_target(
        &mut self,
        target_label: &str,
        pid: Option<ProofNameId>,
        sid: Option<StmtNameId>,
    ) -> Result<TargetComparison, CompareError> {
        use CompareErrorKind as E;
        let miss = |exp: Option<(&ParsedExport, NameId)>, msg| {
            let subj = match exp {
                Some((e, id)) => render::render_name_bounded(e, id),
                None => render_dotted_target(target_label),
            };
            CompareError::new(E::MissingTarget, Some(subj), msg)
        };
        let pid = pid.ok_or_else(|| miss(None, "target missing from proof export"))?;
        let sid = sid.ok_or_else(|| {
            miss(
                Some((self.proof, pid.0)),
                "target missing from statement export",
            )
        })?;
        let p_decl = self
            .proof
            .decl(pid.0)
            .ok_or_else(|| miss(Some((self.proof, pid.0)), "target undeclared in proof"))?;
        let s_decl = self
            .stmt
            .decl(sid.0)
            .ok_or_else(|| miss(Some((self.stmt, sid.0)), "target undeclared in statement"))?;

        let err = |k, m| Err(CompareError::named(k, self.stmt, sid.0, m));
        let DeclKind::Thm {
            value: stmt_val, ..
        } = s_decl.kind()
        else {
            return err(E::TargetKindMismatch, "statement target is not a theorem");
        };
        if !matches!(p_decl.kind(), DeclKind::Thm { .. }) {
            return err(E::TargetKindMismatch, "proof target is not a theorem");
        }
        if !self.stmt_has_sorry[stmt_val.raw() as usize] {
            return err(
                E::StatementNotAHole,
                "statement theorem lacks direct Const(sorryAx)",
            );
        }
        self.val_p(pid)?;
        self.val_s(sid)?;
        if p_decl.level_params().len() != s_decl.level_params().len() {
            return err(
                E::TargetLevelParamsMismatch,
                "target level parameter count differs",
            );
        }
        let p_lp = canon::build_level_param_map(p_decl)
            .map_err(|e| from_canon_error("proof", self.proof, e))?;
        let s_lp = canon::build_level_param_map(s_decl)
            .map_err(|e| from_canon_error("statement", self.stmt, e))?;
        self.reset_param_memo();
        if !self.exprs_equal(
            ProofExprId(p_decl.ty()),
            StmtExprId(s_decl.ty()),
            &p_lp,
            &s_lp,
        ) {
            return err(E::TargetTypeMismatch, "target theorem type differs");
        }

        let proof_deps = collect_statement_closure("proof", self.proof, p_decl.ty())?;
        let stmt_deps = collect_statement_closure("statement", self.stmt, s_decl.ty())?;
        let mut proof_by_joint = vec![None; self.joint.count()];
        for &cid in &proof_deps {
            proof_by_joint[self.joint.proof(ProofNameId(cid)).0 as usize] = Some(ProofNameId(cid));
        }
        let (mut shared, mut only_stmt, mut only_proof) = (Vec::new(), Vec::new(), Vec::new());
        let mut seen_stmt = vec![false; self.joint.count()];
        for &cid in &stmt_deps {
            let jid = self.joint.stmt(StmtNameId(cid));
            seen_stmt[jid.0 as usize] = true;
            match proof_by_joint[jid.0 as usize] {
                Some(p) => shared.push((jid, p, StmtNameId(cid))),
                None => only_stmt.push((jid, StmtNameId(cid))),
            }
        }
        for &cid in &proof_deps {
            let jid = self.joint.proof(ProofNameId(cid));
            if !seen_stmt[jid.0 as usize] {
                only_proof.push((jid, ProofNameId(cid)));
            }
        }
        shared.sort_unstable_by_key(|&(j, _, _)| self.joint.rank(j));
        only_proof.sort_unstable_by_key(|&(j, _)| self.joint.rank(j));
        only_stmt.sort_unstable_by_key(|&(j, _)| self.joint.rank(j));

        for &(_, p, s) in &shared {
            self.val_p(p)?;
            self.val_s(s)?;
        }
        for &(_, p) in &only_proof {
            self.val_p(p)?;
        }
        for &(_, s) in &only_stmt {
            self.val_s(s)?;
        }
        // 1. Compare shared constants in canonical name order first, skipping
        //    constants already verified under an earlier target in this call.
        for &(jid, p, s) in &shared {
            if !self.verified_shared[jid.0 as usize] {
                self.compare_shared_decl(p, s)?;
                self.verified_shared[jid.0 as usize] = true;
            }
        }
        // 2. Defensive set-difference invariant check (unreachable end-to-end).
        check_dep_set_diff(self.proof, self.stmt, &only_proof, &only_stmt)?;

        let proposition = render::render_decl_proposition(self.stmt, s_decl)
            .map_err(|e| from_canon_error("statement", self.stmt, e))?;
        Ok(TargetComparison {
            target: render::render_name_bounded(self.stmt, sid.0),
            proposition,
            compared_dep_count: shared.len(),
            outcome: CompareOutcome::Match,
        })
    }
    fn finish(self, scope: ComparisonScope, targets: Vec<TargetComparison>) -> ExportComparison {
        ExportComparison {
            scope,
            proof_sha256: self.proof.summary().sha256,
            statement_sha256: self.stmt.summary().sha256,
            targets,
            expr_comparison_steps: self.expr_steps,
            level_comparison_steps: self.level_steps,
        }
    }
}

fn check_dep_set_diff(
    proof: &ParsedExport,
    stmt: &ParsedExport,
    only_proof: &[(JointNameId, ProofNameId)],
    only_stmt: &[(JointNameId, StmtNameId)],
) -> Result<(), CompareError> {
    use CompareErrorKind as E;
    if let Some(&(_, p)) = only_proof.first() {
        return Err(CompareError::named(
            E::DepOnlyInProof,
            proof,
            p.0,
            "only in proof",
        ));
    }
    if let Some(&(_, s)) = only_stmt.first() {
        return Err(CompareError::named(
            E::DepOnlyInStatement,
            stmt,
            s.0,
            "only in statement",
        ));
    }
    Ok(())
}

/// Compares all targets declared by both `proof` and `statement` exports.
/// Requires non-empty, identical target lists and fails fast on first mismatch.
pub fn compare_exports(
    proof: &ParsedExport,
    statement: &ParsedExport,
) -> Result<ExportComparison, CompareError> {
    use CompareErrorKind as E;
    let (proof_sha, stmt_sha) = (proof.summary().sha256, statement.summary().sha256);
    let stamp = |e: CompareError| e.with_export_digests(proof_sha, stmt_sha);
    if proof.targets().is_empty() || statement.targets().is_empty() {
        return Err(stamp(CompareError::bare(
            E::EmptyTargets,
            "both exports must declare targets",
        )));
    }
    let mut ctx = CompareCtx::new(proof, statement).map_err(stamp)?;
    if proof.targets().len() != statement.targets().len()
        || proof
            .targets()
            .iter()
            .zip(statement.targets())
            .any(|(&p, &s)| ctx.joint.proof(ProofNameId(p)) != ctx.joint.stmt(StmtNameId(s)))
    {
        return Err(stamp(CompareError::bare(
            E::TargetListMismatch,
            "target lists differ",
        )));
    }
    let mut targets = Vec::with_capacity(proof.targets().len());
    for (index, (&p, &s)) in proof.targets().iter().zip(statement.targets()).enumerate() {
        let target_text = render::render_name_bounded(statement, s);
        let res = ctx
            .compare_target(
                target_text.as_str(),
                Some(ProofNameId(p)),
                Some(StmtNameId(s)),
            )
            .map_err(|e| stamp(e.with_target_at(index, target_text)))?;
        targets.push(res);
    }
    Ok(ctx.finish(ComparisonScope::AllExportTargets, targets))
}

/// Compares an explicit, non-empty subset of target names (`ComparisonScope::SelectedTargets`).
pub fn compare_export_targets(
    proof: &ParsedExport,
    statement: &ParsedExport,
    targets: &[&str],
) -> Result<ExportComparison, CompareError> {
    use CompareErrorKind as E;
    let (proof_sha, stmt_sha) = (proof.summary().sha256, statement.summary().sha256);
    let stamp = |e: CompareError| e.with_export_digests(proof_sha, stmt_sha);
    if targets.is_empty() {
        return Err(stamp(CompareError::bare(
            E::EmptyTargets,
            "requires at least one target",
        )));
    }
    let mut seen = HashSet::with_capacity(targets.len());
    for &t in targets {
        if !is_valid_target_name(t) {
            let safe = render::render_name_components_bounded(
                &[NameComponent::Str(t)],
                render::MAX_RENDERED_NAME_CHARS,
            );
            return Err(stamp(CompareError::bare(
                E::InvalidTarget,
                format!("invalid target {}", safe.as_str()),
            )));
        }
        if !seen.insert(t) {
            let safe = render_dotted_target(t);
            return Err(stamp(CompareError::bare(
                E::DuplicateTarget,
                format!("duplicate target {}", safe.as_str()),
            )));
        }
    }
    let mut ctx = CompareCtx::new(proof, statement).map_err(stamp)?;
    let mut results = Vec::with_capacity(targets.len());
    for (index, &t) in targets.iter().enumerate() {
        let (pid, sid) = (
            proof.resolve_target(t).map(ProofNameId),
            statement.resolve_target(t).map(StmtNameId),
        );
        let target_text = sid
            .map(|id| render::render_name_bounded(statement, id.0))
            .or_else(|| pid.map(|id| render::render_name_bounded(proof, id.0)))
            .unwrap_or_else(|| render_dotted_target(t));
        let res = ctx
            .compare_target(t, pid, sid)
            .map_err(|e| stamp(e.with_target_at(index, target_text)))?;
        results.push(res);
    }
    Ok(ctx.finish(ComparisonScope::SelectedTargets, results))
}

/// Loads both proof and statement exports in a single digest-verified pass from
/// a sealed [`CheckedHandoff`] and compares every manifest target.
pub fn compare_handoff(
    handoff: &CheckedHandoff,
    limits: ExportLimits,
) -> Result<ExportComparison, CompareError> {
    use CompareErrorKind as E;
    let manifest = handoff.manifest();
    let proof_sha = Some(manifest.proof.sha256);
    let stmt_sha = manifest.statement.as_ref().map(|s| s.sha256);
    let stamp = |e: CompareError| e.with_optional_digests(proof_sha, stmt_sha);
    if handoff.statement_path().is_none() {
        return Err(stamp(CompareError::bare(
            E::MissingStatementExport,
            "no statement export",
        )));
    }
    let proof = load_proof_from_handoff(handoff, limits)
        .map_err(|e| stamp(compare_load_error("proof", e)))?;
    let Some(statement) = load_statement_from_handoff(handoff, limits)
        .map_err(|e| stamp(compare_load_error("statement", e)))?
    else {
        return Err(stamp(CompareError::bare(
            E::MissingStatementExport,
            "no statement export",
        )));
    };
    let mut cmp = compare_exports(&proof, &statement)?;
    cmp.scope = ComparisonScope::AllManifestTargets;
    Ok(cmp)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::export::parse_export_stream;
    use CompareErrorKind as E;

    const META: &str = r#"{"meta":{"exporter":{"name":"lean4export","version":"3.1.0"},"format":{"version":"3.1.0"},"lean":{"version":"4.37.1","githash":"6be762c4573d467cf3159beda61a8e74cc269a36"}}}"#;

    fn parse_body(body: &str, targets: &[&str]) -> ParsedExport {
        let raw = format!("{META}\n{body}\n");
        parse_export_stream(&mut raw.as_bytes(), targets, ExportLimits::default()).unwrap()
    }

    #[test]
    fn compare_error_kinds_catalogue_and_defensive_set_diff_and_undeclared() {
        let exp = parse_body(
            "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"POnly\"}}\n{\"in\":2,\"str\":{\"pre\":0,\"str\":\"SOnly\"}}\n{\"ie\":0,\"sort\":0}\n{\"axiom\":{\"name\":1,\"levelParams\":[],\"type\":0,\"isUnsafe\":false}}\n{\"axiom\":{\"name\":2,\"levelParams\":[],\"type\":0,\"isUnsafe\":false}}",
            &["POnly"],
        );
        let p1 = ProofNameId(exp.resolve_target("POnly").unwrap());
        let s2 = StmtNameId(exp.resolve_target("SOnly").unwrap());
        let err_k = |r: Result<(), CompareError>| r.unwrap_err().kind();
        assert_eq!(
            err_k(check_dep_set_diff(&exp, &exp, &[(JointNameId(1), p1)], &[])),
            E::DepOnlyInProof
        );
        assert_eq!(
            err_k(check_dep_set_diff(&exp, &exp, &[], &[(JointNameId(2), s2)])),
            E::DepOnlyInStatement
        );
        assert!(check_dep_set_diff(&exp, &exp, &[], &[]).is_ok());
        let mut ctx = CompareCtx::new(&exp, &exp).unwrap();
        assert_eq!(
            err_k(ctx.compare_shared_decl(ProofNameId(NameId::ANONYMOUS), s2)),
            E::UndeclaredConstant
        );
        assert_eq!(
            err_k(ctx.compare_shared_decl(p1, StmtNameId(NameId::ANONYMOUS))),
            E::UndeclaredConstant
        );
        assert_eq!(
            from_canon_error(
                "proof",
                &exp,
                CanonError::MissingImplicitLiteralDep { label: "Nat" }
            )
            .kind(),
            E::UndeclaredConstant
        );
        // Defensive u32 index overflow guard (`IndexOverflow`).
        for args in [
            (usize::MAX, 1, 0, 0, 0, 0),
            (0, 0, u32::MAX as usize, 1, 0, 0),
            (0, 0, 0, 0, u32::MAX as usize, 1),
        ] {
            let r = check_combined_u32_tables(args.0, args.1, args.2, args.3, args.4, args.5);
            assert_eq!(r.unwrap_err().kind(), E::IndexOverflow);
        }
        // `EpochUnionFind::reset` wraparound at `u32::MAX` (pre-existing epoch 1
        // equivalence must also be invalidated via `epoch.fill(0)`).
        let mut uf = EpochUnionFind::new(4);
        assert!(uf.union_if_distinct(2, 3) && uf.find(2) == uf.find(3));
        uf.cur_epoch = u32::MAX;
        assert!(uf.union_if_distinct(0, 1) && uf.find(0) == uf.find(1));
        uf.reset();
        assert!(uf.cur_epoch == 1 && uf.find(0) != uf.find(1) && uf.find(2) != uf.find(3));
        // Bounded truncation & unsafe-char escaping on `compare_load_error`
        // (and `From<ExportLoadError>` sharing `format_load_error`), with
        // U+202E inside the first 512 chars so escaping is exercised directly.
        let huge = format!("bad\u{202E}key {}", "k".repeat(800));
        let load_err = ExportLoadError::new(ExportLoadErrorKind::DigestMismatch, huge.clone());
        let side_err = compare_load_error("proof", load_err);
        assert!(side_err.message().starts_with("proof: bad\\u{202E}key "));
        assert!(side_err.message().ends_with(" more characters]"));
        assert!(
            side_err
                .message()
                .chars()
                .all(|c| !render::is_display_unsafe_char(c))
        );
        let cmp_err: CompareError =
            ExportLoadError::new(ExportLoadErrorKind::DigestMismatch, huge).into();
        assert!(cmp_err.message().starts_with("bad\\u{202E}key "));
        assert!(cmp_err.message().ends_with(" more characters]"));
        // Side-labeled missing-implicit-literal and undeclared-constant errors
        // from `collect_statement_closure` on both proof and statement sides.
        let lit_exp = parse_body(
            concat!(
                "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"T\"}}\n",
                "{\"in\":2,\"str\":{\"pre\":0,\"str\":\"MissingConst\"}}\n",
                "{\"ie\":0,\"sort\":0}\n",
                "{\"ie\":1,\"natVal\":\"7\"}\n",
                "{\"ie\":2,\"strVal\":\"hi\"}\n",
                "{\"ie\":3,\"const\":{\"name\":2,\"us\":[]}}\n",
                "{\"axiom\":{\"name\":1,\"levelParams\":[],\"type\":0,\"isUnsafe\":false}}",
            ),
            &["T"],
        );
        for (side, root, want) in [
            ("proof", ExprId::from_raw(1), "proof: missing implicit Nat"),
            (
                "statement",
                ExprId::from_raw(1),
                "statement: missing implicit Nat",
            ),
            (
                "proof",
                ExprId::from_raw(2),
                "proof: missing implicit Char.ofNat",
            ),
            (
                "statement",
                ExprId::from_raw(2),
                "statement: missing implicit Char.ofNat",
            ),
            ("proof", ExprId::from_raw(3), "proof: undeclared constant"),
            (
                "statement",
                ExprId::from_raw(3),
                "statement: undeclared constant",
            ),
        ] {
            let err = collect_statement_closure(side, &lit_exp, root).unwrap_err();
            assert_eq!(err.kind(), E::UndeclaredConstant);
            assert_eq!(err.message(), want);
        }
        // Also cover missing `String.ofList` when `Char.ofNat` is present.
        let str_list_exp = parse_body(
            concat!(
                "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"T\"}}\n",
                "{\"in\":2,\"str\":{\"pre\":0,\"str\":\"Char\"}}\n",
                "{\"in\":3,\"str\":{\"pre\":2,\"str\":\"ofNat\"}}\n",
                "{\"ie\":0,\"sort\":0}\n",
                "{\"ie\":1,\"strVal\":\"hi\"}\n",
                "{\"axiom\":{\"name\":1,\"levelParams\":[],\"type\":0,\"isUnsafe\":false}}\n",
                "{\"axiom\":{\"name\":3,\"levelParams\":[],\"type\":0,\"isUnsafe\":false}}",
            ),
            &["T"],
        );
        for (side, want) in [
            ("proof", "proof: missing implicit String.ofList"),
            ("statement", "statement: missing implicit String.ofList"),
        ] {
            let err =
                collect_statement_closure(side, &str_list_exp, ExprId::from_raw(1)).unwrap_err();
            assert_eq!(err.kind(), E::UndeclaredConstant);
            assert_eq!(err.message(), want);
        }
    }

    #[test]
    fn structural_shared_decl_comparison_matches_canonical_decl_digest_parity() {
        const BASE: &str = "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"u\"}}\n{\"in\":2,\"str\":{\"pre\":0,\"str\":\"v\"}}\n{\"in\":3,\"str\":{\"pre\":0,\"str\":\"x\"}}\n{\"in\":4,\"str\":{\"pre\":0,\"str\":\"A\"}}\n{\"in\":5,\"str\":{\"pre\":0,\"str\":\"D\"}}\n{\"in\":6,\"str\":{\"pre\":0,\"str\":\"O\"}}\n{\"in\":7,\"str\":{\"pre\":0,\"str\":\"Q\"}}\n{\"in\":8,\"str\":{\"pre\":0,\"str\":\"Th\"}}\n{\"in\":9,\"str\":{\"pre\":0,\"str\":\"I\"}}\n{\"in\":10,\"str\":{\"pre\":9,\"str\":\"c\"}}\n{\"in\":11,\"str\":{\"pre\":9,\"str\":\"rec\"}}\n{\"in\":12,\"str\":{\"pre\":0,\"str\":\"J\"}}\n{\"in\":13,\"str\":{\"pre\":12,\"str\":\"c\"}}\n{\"in\":14,\"str\":{\"pre\":12,\"str\":\"rec\"}}\n{\"il\":1,\"param\":1}\n{\"il\":2,\"param\":2}\n{\"il\":3,\"max\":[1,2]}\n{\"ie\":0,\"sort\":0}\n{\"ie\":1,\"sort\":3}\n{\"ie\":2,\"bvar\":0}\n{\"ie\":3,\"lam\":{\"name\":3,\"type\":1,\"body\":2,\"binderInfo\":\"default\"}}\n{\"ie\":4,\"letE\":{\"name\":3,\"type\":1,\"value\":0,\"body\":2,\"nondep\":false}}\n{\"axiom\":{\"name\":4,\"levelParams\":[1,2],\"type\":1,\"isUnsafe\":false}}\n{\"def\":{\"name\":5,\"levelParams\":[1,2],\"type\":1,\"value\":3,\"hints\":{\"regular\":2},\"safety\":\"safe\",\"all\":[5]}}\n{\"opaque\":{\"name\":6,\"levelParams\":[1,2],\"type\":1,\"value\":4,\"all\":[6],\"isUnsafe\":false}}\n{\"quot\":{\"name\":7,\"levelParams\":[],\"type\":0,\"kind\":\"type\"}}\n{\"thm\":{\"name\":8,\"levelParams\":[1,2],\"type\":1,\"value\":3,\"all\":[8]}}\n{\"inductive\":{\"types\":[{\"name\":9,\"levelParams\":[],\"type\":0,\"numParams\":0,\"numIndices\":0,\"all\":[9,12],\"ctors\":[10],\"numNested\":0,\"isRec\":false,\"isReflexive\":false,\"isUnsafe\":false},{\"name\":12,\"levelParams\":[],\"type\":0,\"numParams\":0,\"numIndices\":0,\"all\":[9,12],\"ctors\":[13],\"numNested\":0,\"isRec\":false,\"isReflexive\":false,\"isUnsafe\":false}],\"ctors\":[{\"name\":10,\"levelParams\":[],\"type\":0,\"induct\":9,\"cidx\":0,\"numParams\":0,\"numFields\":0,\"isUnsafe\":false},{\"name\":13,\"levelParams\":[],\"type\":0,\"induct\":12,\"cidx\":0,\"numParams\":0,\"numFields\":0,\"isUnsafe\":false}],\"recs\":[{\"name\":11,\"levelParams\":[],\"type\":0,\"all\":[9,12],\"numParams\":0,\"numIndices\":0,\"numMotives\":1,\"numMinors\":1,\"rules\":[{\"ctor\":10,\"nfields\":0,\"rhs\":0}],\"k\":false,\"isUnsafe\":false},{\"name\":14,\"levelParams\":[],\"type\":0,\"all\":[9,12],\"numParams\":0,\"numIndices\":0,\"numMotives\":1,\"numMinors\":1,\"rules\":[{\"ctor\":13,\"nfields\":0,\"rhs\":0}],\"k\":false,\"isUnsafe\":false}]}}";
        let mut alpha: Vec<String> = BASE.lines().map(str::to_string).collect();
        for &(i, a, b) in &[
            (0, "\"u\"", "\"u2\""),
            (1, "\"v\"", "\"v2\""),
            (2, "\"x\"", "\"y\""),
            (20, "default", "instImplicit"),
            (21, "false", "true"),
            (23, "[5]", "[5,4]"),
            (24, "[6]", "[6,4]"),
            (26, r#""value":3,"all":[8]"#, r#""value":0,"all":[8,4]"#),
        ] {
            alpha[i] = alpha[i].replacen(a, b, 1);
        }
        let check = |ep: &ParsedExport, es: &ParsedExport, name: &str, eq: bool| {
            let (pid, sid) = (
                ep.resolve_target(name).unwrap(),
                es.resolve_target(name).unwrap(),
            );
            let s_eq = CompareCtx::new(ep, es)
                .unwrap()
                .compare_shared_decl(ProofNameId(pid), StmtNameId(sid))
                .is_ok();
            let dp = canon::canonical_decl_digest(ep, ep.decl(pid).unwrap()).unwrap();
            let ds = canon::canonical_decl_digest(es, es.decl(sid).unwrap()).unwrap();
            assert_eq!((s_eq, dp == ds), (eq, eq), "{name}");
        };
        let (ep, es) = (
            parse_body(BASE, &["Th"]),
            parse_body(&alpha.join("\n"), &["Th"]),
        );
        for name in ["A", "D", "O", "Q", "Th", "I", "I.c", "I.rec"] {
            check(&ep, &es, name, true);
        }
        // Single-field mutations covering all 8 declaration kinds and every inductive field.
        const MUTS: &str = "\
A|22|\"type\":1|\"type\":0
D|23|\"value\":3|\"value\":0
D|23|{\"regular\":2}|{\"regular\":3}
O|24|\"value\":4|\"value\":0
Q|25|\"kind\":\"type\"|\"kind\":\"ctor\"
I|27|\"name\":9,\"levelParams\":[],\"type\":0,\"numParams\":0|\"name\":9,\"levelParams\":[],\"type\":0,\"numParams\":1
I|27|\"numIndices\":0,\"all\":[9,12],\"ctors\":[10]|\"numIndices\":1,\"all\":[9,12],\"ctors\":[10]
I|27|\"all\":[9,12],\"ctors\":[10]|\"all\":[12,9],\"ctors\":[10]
I|27|\"ctors\":[10]|\"ctors\":[10,13]
I|27|\"numNested\":0,\"isRec\":false|\"numNested\":1,\"isRec\":false
I|27|\"isRec\":false,\"isReflexive\":false|\"isRec\":true,\"isReflexive\":false
I|27|\"isReflexive\":false,\"isUnsafe\":false|\"isReflexive\":true,\"isUnsafe\":false
I.c|27|\"induct\":9,\"cidx\":0|\"induct\":12,\"cidx\":0
I.c|27|\"induct\":9,\"cidx\":0|\"induct\":9,\"cidx\":1
I.c|27|\"cidx\":0,\"numParams\":0,\"numFields\":0|\"cidx\":0,\"numParams\":1,\"numFields\":0
I.c|27|\"cidx\":0,\"numParams\":0,\"numFields\":0|\"cidx\":0,\"numParams\":0,\"numFields\":1
I.rec|27|\"name\":11,\"levelParams\":[],\"type\":0,\"all\":[9,12]|\"name\":11,\"levelParams\":[],\"type\":0,\"all\":[12,9]
I.rec|27|\"all\":[9,12],\"numParams\":0,\"numIndices\":0,\"numMotives\":1|\"all\":[9,12],\"numParams\":1,\"numIndices\":0,\"numMotives\":1
I.rec|27|\"all\":[9,12],\"numParams\":0,\"numIndices\":0,\"numMotives\":1|\"all\":[9,12],\"numParams\":0,\"numIndices\":1,\"numMotives\":1
I.rec|27|\"numMotives\":1,\"numMinors\":1|\"numMotives\":2,\"numMinors\":1
I.rec|27|\"numMotives\":1,\"numMinors\":1|\"numMotives\":1,\"numMinors\":2
I.rec|27|{\"ctor\":10,\"nfields\":0,\"rhs\":0}|{\"ctor\":13,\"nfields\":0,\"rhs\":0}
I.rec|27|{\"ctor\":10,\"nfields\":0,\"rhs\":0}|{\"ctor\":10,\"nfields\":1,\"rhs\":0}
I.rec|27|{\"ctor\":10,\"nfields\":0,\"rhs\":0}|{\"ctor\":10,\"nfields\":0,\"rhs\":2}
I.rec|27|[{\"ctor\":10,\"nfields\":0,\"rhs\":0}]|[{\"ctor\":10,\"nfields\":0,\"rhs\":0},{\"ctor\":13,\"nfields\":0,\"rhs\":0}]
I.rec|27|\"k\":false,\"isUnsafe\":false|\"k\":true,\"isUnsafe\":false";
        for row in MUTS.lines() {
            let mut it = row.split('|');
            let (name, idx, old, new) = (
                it.next().unwrap(),
                it.next().unwrap().parse::<usize>().unwrap(),
                it.next().unwrap(),
                it.next().unwrap(),
            );
            let mut ls = alpha.clone();
            assert!(ls[idx].contains(old), "missing {old} for {name}");
            ls[idx] = ls[idx].replacen(old, new, 1);
            check(&ep, &parse_body(&ls.join("\n"), &["Th"]), name, false);
        }
        // Block member table ordering sensitivity across I, I.c, and I.rec.
        let t_i = r#"{"name":9,"levelParams":[],"type":0,"numParams":0,"numIndices":0,"all":[9,12],"ctors":[10],"numNested":0,"isRec":false,"isReflexive":false,"isUnsafe":false}"#;
        let t_j = r#"{"name":12,"levelParams":[],"type":0,"numParams":0,"numIndices":0,"all":[9,12],"ctors":[13],"numNested":0,"isRec":false,"isReflexive":false,"isUnsafe":false}"#;
        let c_i = r#"{"name":10,"levelParams":[],"type":0,"induct":9,"cidx":0,"numParams":0,"numFields":0,"isUnsafe":false}"#;
        let c_j = r#"{"name":13,"levelParams":[],"type":0,"induct":12,"cidx":0,"numParams":0,"numFields":0,"isUnsafe":false}"#;
        let r_i = r#"{"name":11,"levelParams":[],"type":0,"all":[9,12],"numParams":0,"numIndices":0,"numMotives":1,"numMinors":1,"rules":[{"ctor":10,"nfields":0,"rhs":0}],"k":false,"isUnsafe":false}"#;
        let r_j = r#"{"name":14,"levelParams":[],"type":0,"all":[9,12],"numParams":0,"numIndices":0,"numMotives":1,"numMinors":1,"rules":[{"ctor":13,"nfields":0,"rhs":0}],"k":false,"isUnsafe":false}"#;
        for (old_pair, new_pair) in [
            (format!("{t_i},{t_j}"), format!("{t_j},{t_i}")),
            (format!("{c_i},{c_j}"), format!("{c_j},{c_i}")),
            (format!("{r_i},{r_j}"), format!("{r_j},{r_i}")),
        ] {
            let mut ls = alpha.clone();
            ls[27] = ls[27].replacen(&old_pair, &new_pair, 1);
            let e_swapped = parse_body(&ls.join("\n"), &["Th"]);
            for name in ["I", "I.c", "I.rec"] {
                check(&ep, &e_swapped, name, false);
            }
        }
    }
}
