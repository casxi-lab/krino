//! Versioned (`krino.canon/0`) injective Merkle canonical SHA-256 encoding and
//! non-recursive trie-based name ordering for [`ParsedExport`].

use std::cmp::Ordering;
use std::collections::HashMap;

use crate::export::{
    DeclKind, DeclRecord, ExprId, ExprNode, LevelId, LevelNode, NameComponent, NameId, NameNode,
    ParsedExport, QuotKind, ReducibilityHints,
};
use crate::sha256::{Digest, Sha256};

/// Versioned schema identifier for canonical structural hashing.
pub(crate) const CANON_SCHEMA: &str = "krino.canon/0";
const DOMAIN_PREFIX: &[u8] = b"krino.canon/0\0";

const KIND_LEVEL: u8 = 0x02;
const KIND_EXPR: u8 = 0x03;
const KIND_DECL: u8 = 0x04;
const KIND_AXIOM_BUNDLE: u8 = 0x05;
const KIND_TARGET_TYPE: u8 = 0x06;

/// Internal failure produced while validating level parameters or hashing a
/// declaration/bundle canonically.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum CanonError {
    DuplicateLevelParam { decl: NameId, param: NameId },
    UndeclaredLevelParam { decl: NameId, param: NameId },
    UndeclaredConstant { name: NameId },
    MissingImplicitLiteralDep { label: &'static str },
}

/// Precomputed integer rank table matching [`ParsedExport::cmp_names`] in
/// `O(1)` per comparison without allocating per-call component vectors.
pub(crate) struct NameRanks {
    ranks: Vec<u32>,
}

impl NameRanks {
    /// Builds exact component-wise lexicographic ranks for all unique canonical
    /// names in `export` using a single non-recursive pre-order trie traversal.
    pub(crate) fn build(export: &ParsedExport) -> Self {
        let count = export.unique_name_count();
        let mut children: Vec<Vec<NameId>> = vec![Vec::new(); count];
        for raw in 1..count {
            let id = NameId::from_raw(raw as u32);
            let parent = match export.name(id) {
                NameNode::Anonymous => continue,
                NameNode::Str { parent, .. } | NameNode::Num { parent, .. } => *parent,
            };
            children[parent.raw() as usize].push(id);
        }
        for kids in &mut children {
            if kids.len() > 1 {
                kids.sort_unstable_by(|&a, &b| cmp_leaf_component(export, a, b));
            }
        }
        let mut ranks = vec![0u32; count];
        let mut stack = Vec::with_capacity(count.min(1024));
        stack.push(NameId::ANONYMOUS);
        let mut next_rank = 0u32;
        while let Some(id) = stack.pop() {
            let idx = id.raw() as usize;
            ranks[idx] = next_rank;
            next_rank += 1;
            for &child in children[idx].iter().rev() {
                stack.push(child);
            }
        }
        debug_assert_eq!(next_rank as usize, count);
        Self { ranks }
    }

    pub(crate) fn rank(&self, id: NameId) -> u32 {
        self.ranks[id.raw() as usize]
    }

    #[cfg(test)]
    pub(crate) fn cmp(&self, a: NameId, b: NameId) -> Ordering {
        self.rank(a).cmp(&self.rank(b))
    }
}

fn cmp_leaf_component(export: &ParsedExport, a: NameId, b: NameId) -> Ordering {
    match (export.name(a), export.name(b)) {
        (NameNode::Str { seg: sa, .. }, NameNode::Str { seg: sb, .. }) => sa.cmp(sb),
        (NameNode::Str { .. }, NameNode::Num { .. }) => Ordering::Less,
        (NameNode::Num { .. }, NameNode::Str { .. }) => Ordering::Greater,
        (NameNode::Num { idx: ia, .. }, NameNode::Num { idx: ib, .. }) => ia.cmp(ib),
        (NameNode::Anonymous, NameNode::Anonymous) => Ordering::Equal,
        (NameNode::Anonymous, _) => Ordering::Less,
        (_, NameNode::Anonymous) => Ordering::Greater,
    }
}

/// Feeds an injective, length-prefixed canonical encoding of `id` distinguishing
/// `NameComponent::Str` from `NameComponent::Num` and hierarchical boundaries.
pub(crate) fn feed_canonical_name(h: &mut Sha256, export: &ParsedExport, id: NameId) {
    let parts = export.name_components(id);
    h.update(&(parts.len() as u64).to_le_bytes());
    for comp in parts {
        match comp {
            NameComponent::Str(s) => {
                h.update(b"S");
                h.update(&(s.len() as u64).to_le_bytes());
                h.update(s.as_bytes());
            }
            NameComponent::Num(n) => {
                h.update(b"N");
                h.update(&n.to_le_bytes());
            }
        }
    }
}

fn feed_name_list(h: &mut Sha256, export: &ParsedExport, list: &[NameId]) {
    h.update(&(list.len() as u64).to_le_bytes());
    for &id in list {
        feed_canonical_name(h, export, id);
    }
}

/// Builds a positional `levelParams` lookup table, failing closed on duplicates.
pub(crate) fn build_level_param_map(decl: &DeclRecord) -> Result<HashMap<NameId, u32>, CanonError> {
    let mut map = HashMap::with_capacity(decl.level_params().len());
    for (idx, &param) in decl.level_params().iter().enumerate() {
        if map.insert(param, idx as u32).is_some() {
            return Err(CanonError::DuplicateLevelParam {
                decl: decl.name(),
                param,
            });
        }
    }
    Ok(map)
}

/// Precomputed topological bitmasks indicating which universe levels and
/// expressions contain at least one `LevelNode::Param`, allowing
/// [`validate_decl_level_params`] to prune ground subtrees in `O(1)`.
pub(crate) struct LevelParamMask {
    pub(crate) level_has_param: Vec<bool>,
    pub(crate) expr_has_param: Vec<bool>,
}

impl LevelParamMask {
    pub(crate) fn build(export: &ParsedExport) -> Self {
        let lcount = export.level_count();
        let mut level_has_param = vec![false; lcount];
        for raw in 0..lcount {
            let lid = LevelId::from_raw(raw as u32);
            level_has_param[raw] = match export.level(lid) {
                LevelNode::Zero => false,
                LevelNode::Param(_) => true,
                LevelNode::Succ(a) => {
                    debug_assert!(a.raw() < raw as u32);
                    level_has_param[a.raw() as usize]
                }
                LevelNode::Max(a, b) | LevelNode::Imax(a, b) => {
                    debug_assert!(a.raw() < raw as u32 && b.raw() < raw as u32);
                    level_has_param[a.raw() as usize] || level_has_param[b.raw() as usize]
                }
            };
        }

        let ecount = export.expr_count();
        let mut expr_has_param = vec![false; ecount];
        for raw in 0..ecount {
            let eid = ExprId::from_raw(raw as u32);
            expr_has_param[raw] = match export.expr(eid) {
                ExprNode::BVar(_) | ExprNode::NatVal(_) | ExprNode::StrVal(_) => false,
                ExprNode::Sort(lid) => level_has_param[lid.raw() as usize],
                ExprNode::Const { levels, .. } => export
                    .const_levels(levels)
                    .iter()
                    .any(|&lid| level_has_param[lid.raw() as usize]),
                ExprNode::App { func, arg } => {
                    debug_assert!(func.raw() < raw as u32 && arg.raw() < raw as u32);
                    expr_has_param[func.raw() as usize] || expr_has_param[arg.raw() as usize]
                }
                ExprNode::Lam { ty, body, .. } | ExprNode::ForallE { ty, body, .. } => {
                    debug_assert!(ty.raw() < raw as u32 && body.raw() < raw as u32);
                    expr_has_param[ty.raw() as usize] || expr_has_param[body.raw() as usize]
                }
                ExprNode::LetE {
                    ty, value, body, ..
                } => {
                    debug_assert!(
                        ty.raw() < raw as u32
                            && value.raw() < raw as u32
                            && body.raw() < raw as u32
                    );
                    expr_has_param[ty.raw() as usize]
                        || expr_has_param[value.raw() as usize]
                        || expr_has_param[body.raw() as usize]
                }
                ExprNode::Proj { struct_expr, .. } => {
                    debug_assert!(struct_expr.raw() < raw as u32);
                    expr_has_param[struct_expr.raw() as usize]
                }
            };
        }

        Self {
            level_has_param,
            expr_has_param,
        }
    }
}

/// Validates that `decl` has unique `levelParams` and that every universe
/// `LevelNode::Param` referenced anywhere inside `decl`'s own expressions
/// (`ty`, `value`, and `rec.rules[i].rhs`) is declared in `decl.level_params()`.
pub(crate) fn validate_decl_level_params(
    export: &ParsedExport,
    decl: &DeclRecord,
    mask: &LevelParamMask,
) -> Result<(), CanonError> {
    let lp_map = build_level_param_map(decl)?;
    let mut expr_stack = Vec::new();
    let mut seen_exprs = HashMap::new();
    let mut seen_levels = HashMap::new();
    let mut level_stack = Vec::new();

    let push_expr = |eid: ExprId, stack: &mut Vec<ExprId>| {
        if mask.expr_has_param[eid.raw() as usize] {
            stack.push(eid);
        }
    };
    let push_level = |lid: LevelId, stack: &mut Vec<LevelId>| {
        if mask.level_has_param[lid.raw() as usize] {
            stack.push(lid);
        }
    };

    push_expr(decl.ty(), &mut expr_stack);
    match decl.kind() {
        DeclKind::Def { value, .. }
        | DeclKind::Opaque { value, .. }
        | DeclKind::Thm { value, .. } => push_expr(*value, &mut expr_stack),
        DeclKind::InductiveRec { rules, .. } => {
            for r in rules {
                push_expr(r.rhs(), &mut expr_stack);
            }
        }
        DeclKind::Axiom
        | DeclKind::Quot { .. }
        | DeclKind::InductiveType { .. }
        | DeclKind::InductiveCtor { .. } => {}
    }

    while let Some(eid) = expr_stack.pop() {
        if seen_exprs.insert(eid, ()).is_some() {
            continue;
        }
        match export.expr(eid) {
            ExprNode::BVar(_) | ExprNode::NatVal(_) | ExprNode::StrVal(_) => {}
            ExprNode::Sort(lid) => push_level(lid, &mut level_stack),
            ExprNode::Const { levels, .. } => {
                for &lid in export.const_levels(levels) {
                    push_level(lid, &mut level_stack);
                }
            }
            ExprNode::App { func, arg } => {
                push_expr(arg, &mut expr_stack);
                push_expr(func, &mut expr_stack);
            }
            ExprNode::Lam { ty, body, .. } | ExprNode::ForallE { ty, body, .. } => {
                push_expr(body, &mut expr_stack);
                push_expr(ty, &mut expr_stack);
            }
            ExprNode::LetE {
                ty, value, body, ..
            } => {
                push_expr(body, &mut expr_stack);
                push_expr(value, &mut expr_stack);
                push_expr(ty, &mut expr_stack);
            }
            ExprNode::Proj { struct_expr, .. } => push_expr(struct_expr, &mut expr_stack),
        }
        while let Some(lid) = level_stack.pop() {
            if seen_levels.insert(lid, ()).is_some() {
                continue;
            }
            match export.level(lid) {
                LevelNode::Zero => {}
                LevelNode::Succ(a) => push_level(a, &mut level_stack),
                LevelNode::Max(a, b) | LevelNode::Imax(a, b) => {
                    push_level(b, &mut level_stack);
                    push_level(a, &mut level_stack);
                }
                LevelNode::Param(p) => {
                    if !lp_map.contains_key(&p) {
                        return Err(CanonError::UndeclaredLevelParam {
                            decl: decl.name(),
                            param: p,
                        });
                    }
                }
            }
        }
    }
    Ok(())
}

/// Computes the canonical Merkle SHA-256 digest of a universe level node
/// non-recursively with memoization under `lp_map`.
pub(crate) fn canonical_level_digest(
    export: &ParsedExport,
    decl_name: NameId,
    lp_map: &HashMap<NameId, u32>,
    root: LevelId,
    memo: &mut HashMap<LevelId, Digest>,
) -> Result<Digest, CanonError> {
    if let Some(&d) = memo.get(&root) {
        return Ok(d);
    }
    let mut stack = vec![(root, false)];
    while let Some((lid, expanded)) = stack.pop() {
        if memo.contains_key(&lid) {
            continue;
        }
        if !expanded {
            stack.push((lid, true));
            match export.level(lid) {
                LevelNode::Zero | LevelNode::Param(_) => {}
                LevelNode::Succ(a) => {
                    if !memo.contains_key(&a) {
                        stack.push((a, false));
                    }
                }
                LevelNode::Max(a, b) | LevelNode::Imax(a, b) => {
                    if !memo.contains_key(&b) {
                        stack.push((b, false));
                    }
                    if !memo.contains_key(&a) {
                        stack.push((a, false));
                    }
                }
            }
            continue;
        }
        let mut h = Sha256::new();
        h.update(DOMAIN_PREFIX);
        h.update(&[KIND_LEVEL]);
        match export.level(lid) {
            LevelNode::Zero => h.update(&[0x00]),
            LevelNode::Succ(a) => {
                h.update(&[0x01]);
                h.update(memo[&a].as_bytes());
            }
            LevelNode::Max(a, b) => {
                h.update(&[0x02]);
                h.update(memo[&a].as_bytes());
                h.update(memo[&b].as_bytes());
            }
            LevelNode::Imax(a, b) => {
                h.update(&[0x03]);
                h.update(memo[&a].as_bytes());
                h.update(memo[&b].as_bytes());
            }
            LevelNode::Param(p) => {
                let Some(&pos) = lp_map.get(&p) else {
                    return Err(CanonError::UndeclaredLevelParam {
                        decl: decl_name,
                        param: p,
                    });
                };
                h.update(&[0x04]);
                h.update(&pos.to_le_bytes());
            }
        }
        memo.insert(lid, h.finalize());
    }
    Ok(memo[&root])
}

/// Computes the canonical Merkle SHA-256 digest of an expression DAG
/// non-recursively with memoization under `lp_map`.
///
/// Ignores binder names, `binderInfo`, and `letE.nondep`; universe level
/// parameters are encoded by their positional index in `lp_map`.
pub(crate) fn canonical_expr_digest(
    export: &ParsedExport,
    decl_name: NameId,
    lp_map: &HashMap<NameId, u32>,
    root: ExprId,
    expr_memo: &mut HashMap<ExprId, Digest>,
    level_memo: &mut HashMap<LevelId, Digest>,
) -> Result<Digest, CanonError> {
    if let Some(&d) = expr_memo.get(&root) {
        return Ok(d);
    }
    let mut stack = vec![(root, false)];
    while let Some((eid, expanded)) = stack.pop() {
        if expr_memo.contains_key(&eid) {
            continue;
        }
        if !expanded {
            stack.push((eid, true));
            match export.expr(eid) {
                ExprNode::BVar(_)
                | ExprNode::Sort(_)
                | ExprNode::Const { .. }
                | ExprNode::NatVal(_)
                | ExprNode::StrVal(_) => {}
                ExprNode::App { func, arg } => {
                    if !expr_memo.contains_key(&arg) {
                        stack.push((arg, false));
                    }
                    if !expr_memo.contains_key(&func) {
                        stack.push((func, false));
                    }
                }
                ExprNode::Lam { ty, body, .. } | ExprNode::ForallE { ty, body, .. } => {
                    if !expr_memo.contains_key(&body) {
                        stack.push((body, false));
                    }
                    if !expr_memo.contains_key(&ty) {
                        stack.push((ty, false));
                    }
                }
                ExprNode::LetE {
                    ty, value, body, ..
                } => {
                    if !expr_memo.contains_key(&body) {
                        stack.push((body, false));
                    }
                    if !expr_memo.contains_key(&value) {
                        stack.push((value, false));
                    }
                    if !expr_memo.contains_key(&ty) {
                        stack.push((ty, false));
                    }
                }
                ExprNode::Proj { struct_expr, .. } => {
                    if !expr_memo.contains_key(&struct_expr) {
                        stack.push((struct_expr, false));
                    }
                }
            }
            continue;
        }
        let mut h = Sha256::new();
        h.update(DOMAIN_PREFIX);
        h.update(&[KIND_EXPR]);
        match export.expr(eid) {
            ExprNode::BVar(idx) => {
                h.update(&[0x00]);
                h.update(&idx.to_le_bytes());
            }
            ExprNode::Sort(lid) => {
                let ld = canonical_level_digest(export, decl_name, lp_map, lid, level_memo)?;
                h.update(&[0x01]);
                h.update(ld.as_bytes());
            }
            ExprNode::Const { name, levels } => {
                h.update(&[0x02]);
                feed_canonical_name(&mut h, export, name);
                let ls = export.const_levels(levels);
                h.update(&(ls.len() as u64).to_le_bytes());
                for &lid in ls {
                    let ld = canonical_level_digest(export, decl_name, lp_map, lid, level_memo)?;
                    h.update(ld.as_bytes());
                }
            }
            ExprNode::App { func, arg } => {
                h.update(&[0x03]);
                h.update(expr_memo[&func].as_bytes());
                h.update(expr_memo[&arg].as_bytes());
            }
            ExprNode::Lam { ty, body, .. } => {
                h.update(&[0x04]);
                h.update(expr_memo[&ty].as_bytes());
                h.update(expr_memo[&body].as_bytes());
            }
            ExprNode::ForallE { ty, body, .. } => {
                h.update(&[0x05]);
                h.update(expr_memo[&ty].as_bytes());
                h.update(expr_memo[&body].as_bytes());
            }
            ExprNode::LetE {
                ty, value, body, ..
            } => {
                h.update(&[0x06]);
                h.update(expr_memo[&ty].as_bytes());
                h.update(expr_memo[&value].as_bytes());
                h.update(expr_memo[&body].as_bytes());
            }
            ExprNode::Proj {
                type_name,
                idx,
                struct_expr,
            } => {
                h.update(&[0x07]);
                feed_canonical_name(&mut h, export, type_name);
                h.update(&idx.to_le_bytes());
                h.update(expr_memo[&struct_expr].as_bytes());
            }
            ExprNode::NatVal(lit) => {
                let s = export.nat_val(lit);
                h.update(&[0x08]);
                h.update(&(s.len() as u64).to_le_bytes());
                h.update(s.as_bytes());
            }
            ExprNode::StrVal(lit) => {
                let s = export.str_val(lit);
                h.update(&[0x09]);
                h.update(&(s.len() as u64).to_le_bytes());
                h.update(s.as_bytes());
            }
        }
        expr_memo.insert(eid, h.finalize());
    }
    Ok(expr_memo[&root])
}

/// Computes the canonical `krino.canon/0` SHA-256 digest of a single declaration
/// (independent of export table indices and level-parameter names).
pub(crate) fn canonical_decl_digest(
    export: &ParsedExport,
    decl: &DeclRecord,
) -> Result<Digest, CanonError> {
    let lp_map = build_level_param_map(decl)?;
    let mut expr_memo = HashMap::new();
    let mut level_memo = HashMap::new();
    let ty_d = canonical_expr_digest(
        export,
        decl.name(),
        &lp_map,
        decl.ty(),
        &mut expr_memo,
        &mut level_memo,
    )?;

    let mut h = Sha256::new();
    h.update(DOMAIN_PREFIX);
    h.update(&[KIND_DECL]);
    feed_canonical_name(&mut h, export, decl.name());
    h.update(&(decl.level_params().len() as u64).to_le_bytes());
    h.update(ty_d.as_bytes());

    match decl.kind() {
        DeclKind::Axiom => h.update(&[0x01]),
        DeclKind::Quot { kind } => {
            h.update(&[0x02]);
            let tag = match kind {
                QuotKind::Type => 0u8,
                QuotKind::Ctor => 1,
                QuotKind::Lift => 2,
                QuotKind::Ind => 3,
            };
            h.update(&[tag]);
        }
        DeclKind::Def { value, hints, .. } => {
            // Non-semantic mutual-recursion `all` list is intentionally excluded.
            let val_d = canonical_expr_digest(
                export,
                decl.name(),
                &lp_map,
                *value,
                &mut expr_memo,
                &mut level_memo,
            )?;
            h.update(&[0x03]);
            h.update(val_d.as_bytes());
            match hints {
                ReducibilityHints::Opaque => h.update(&[0x00]),
                ReducibilityHints::Abbrev => h.update(&[0x01]),
                ReducibilityHints::Regular(n) => {
                    h.update(&[0x02]);
                    h.update(&n.to_le_bytes());
                }
            }
        }
        DeclKind::Opaque { value, .. } => {
            let val_d = canonical_expr_digest(
                export,
                decl.name(),
                &lp_map,
                *value,
                &mut expr_memo,
                &mut level_memo,
            )?;
            h.update(&[0x04]);
            h.update(val_d.as_bytes());
        }
        DeclKind::Thm { .. } => {
            // Type-only for proof-irrelevant theorems in type-read closures.
            h.update(&[0x05]);
        }
        DeclKind::InductiveType {
            block,
            num_params,
            num_indices,
            all,
            ctors,
            num_nested,
            is_rec,
            is_reflexive,
        } => {
            let blk = export.inductive_block(*block);
            h.update(&[0x06]);
            h.update(&num_params.to_le_bytes());
            h.update(&num_indices.to_le_bytes());
            h.update(&num_nested.to_le_bytes());
            h.update(&[u8::from(*is_rec), u8::from(*is_reflexive)]);
            feed_name_list(&mut h, export, all);
            feed_name_list(&mut h, export, ctors);
            feed_name_list(&mut h, export, blk.types());
            feed_name_list(&mut h, export, blk.ctors());
            feed_name_list(&mut h, export, blk.recs());
        }
        DeclKind::InductiveCtor {
            block,
            induct,
            cidx,
            num_params,
            num_fields,
        } => {
            let blk = export.inductive_block(*block);
            h.update(&[0x07]);
            feed_canonical_name(&mut h, export, *induct);
            h.update(&cidx.to_le_bytes());
            h.update(&num_params.to_le_bytes());
            h.update(&num_fields.to_le_bytes());
            feed_name_list(&mut h, export, blk.types());
            feed_name_list(&mut h, export, blk.ctors());
            feed_name_list(&mut h, export, blk.recs());
        }
        DeclKind::InductiveRec {
            block,
            all,
            num_params,
            num_indices,
            num_motives,
            num_minors,
            rules,
            k,
        } => {
            let blk = export.inductive_block(*block);
            h.update(&[0x08]);
            feed_name_list(&mut h, export, all);
            h.update(&num_params.to_le_bytes());
            h.update(&num_indices.to_le_bytes());
            h.update(&num_motives.to_le_bytes());
            h.update(&num_minors.to_le_bytes());
            h.update(&[u8::from(*k)]);
            h.update(&(rules.len() as u64).to_le_bytes());
            for rule in rules {
                feed_canonical_name(&mut h, export, rule.ctor());
                h.update(&rule.nfields().to_le_bytes());
                let rhs_d = canonical_expr_digest(
                    export,
                    decl.name(),
                    &lp_map,
                    rule.rhs(),
                    &mut expr_memo,
                    &mut level_memo,
                )?;
                h.update(rhs_d.as_bytes());
            }
            feed_name_list(&mut h, export, blk.types());
            feed_name_list(&mut h, export, blk.ctors());
            feed_name_list(&mut h, export, blk.recs());
        }
    }

    Ok(h.finalize())
}

/// Computes the canonical `krino.canon/0` SHA-256 digest of a declaration's
/// `levelParams` arity and type expression alone, under a dedicated domain kind
/// tag (`KIND_TARGET_TYPE`, disjoint from declaration and bundle digests).
///
/// Covers only the type expression itself and does NOT hash depended-on
/// definitions; downstream policy must pair it with statement comparison rather
/// than treating it as a standalone statement identity.
pub(crate) fn canonical_target_type_digest(
    export: &ParsedExport,
    decl: &DeclRecord,
) -> Result<Digest, CanonError> {
    let lp_map = build_level_param_map(decl)?;
    let mut expr_memo = HashMap::new();
    let mut level_memo = HashMap::new();
    let ty_d = canonical_expr_digest(
        export,
        decl.name(),
        &lp_map,
        decl.ty(),
        &mut expr_memo,
        &mut level_memo,
    )?;

    let mut h = Sha256::new();
    h.update(DOMAIN_PREFIX);
    h.update(&[KIND_TARGET_TYPE]);
    h.update(&(decl.level_params().len() as u64).to_le_bytes());
    h.update(ty_d.as_bytes());
    Ok(h.finalize())
}

/// Non-recursive declaration/block worklist with per-block deduplication.
pub(crate) struct DeclWalk {
    visited_decls: Vec<bool>,
    visited_blocks: Vec<bool>,
    stack: Vec<NameId>,
}

impl DeclWalk {
    pub(crate) fn new(export: &ParsedExport) -> Self {
        Self {
            visited_decls: vec![false; export.unique_name_count()],
            visited_blocks: vec![false; export.inductive_block_count()],
            stack: Vec::new(),
        }
    }

    pub(crate) fn mark_visited(&mut self, id: NameId) {
        self.visited_decls[id.raw() as usize] = true;
    }

    pub(crate) fn push(&mut self, id: NameId) {
        let idx = id.raw() as usize;
        if !self.visited_decls[idx] {
            self.visited_decls[idx] = true;
            self.stack.push(id);
        }
    }

    pub(crate) fn pop(&mut self) -> Option<NameId> {
        self.stack.pop()
    }

    /// Enqueues an inductive block's `types`/`ctors`/`recs` slices once per
    /// walk. Safe because every member is enqueued on first sight while each
    /// declaration's `all`/`ctors`/`induct`/`rule.ctor`/`rule.rhs` are still
    /// walked individually when popped.
    pub(crate) fn push_block(&mut self, export: &ParsedExport, block: crate::export::BlockId) {
        let bidx = block.raw() as usize;
        if !self.visited_blocks[bidx] {
            self.visited_blocks[bidx] = true;
            let blk = export.inductive_block(block);
            for &m in blk
                .types()
                .iter()
                .chain(blk.ctors().iter())
                .chain(blk.recs().iter())
            {
                self.push(m);
            }
        }
    }
}

/// Computes the transitive `krino.canon/0` SHA-256 digest of an axiom together
/// with every declaration transitively read from its type (including full
/// inductive blocks, recursor rules, `def`/`opaque` values, `proj.typeName`,
/// and implicit literal dependencies), sorted deterministically by [`NameRanks`].
pub(crate) fn canonical_axiom_bundle_digest(
    export: &ParsedExport,
    axiom: NameId,
    ranks: &NameRanks,
) -> Result<Digest, CanonError> {
    let Some(ax_decl) = export.decl(axiom) else {
        return Err(CanonError::UndeclaredConstant { name: axiom });
    };

    let mut walk = DeclWalk::new(export);
    let mut visited_exprs = vec![false; export.expr_count()];
    let mut expr_stack: Vec<ExprId> = vec![ax_decl.ty()];
    let mut deps: Vec<NameId> = Vec::new();
    walk.mark_visited(axiom);

    loop {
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
                        return Err(CanonError::MissingImplicitLiteralDep { label: "Nat" });
                    };
                    walk.push(nat);
                }
                ExprNode::StrVal(_) => {
                    let Some(char_of_nat) = export.implicit_char_of_nat() else {
                        return Err(CanonError::MissingImplicitLiteralDep {
                            label: "Char.ofNat",
                        });
                    };
                    let Some(str_of_list) = export.implicit_string_of_list() else {
                        return Err(CanonError::MissingImplicitLiteralDep {
                            label: "String.ofList",
                        });
                    };
                    walk.push(char_of_nat);
                    walk.push(str_of_list);
                }
            }
        }

        let Some(dep_id) = walk.pop() else {
            break;
        };
        let Some(dep_decl) = export.decl(dep_id) else {
            return Err(CanonError::UndeclaredConstant { name: dep_id });
        };
        deps.push(dep_id);
        expr_stack.push(dep_decl.ty());
        match dep_decl.kind() {
            DeclKind::Def { value, .. } | DeclKind::Opaque { value, .. } => {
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
            DeclKind::Axiom | DeclKind::Quot { .. } | DeclKind::Thm { .. } => {}
        }
    }

    deps.sort_unstable_by_key(|&id| ranks.rank(id));
    let ax_digest = canonical_decl_digest(export, ax_decl)?;

    let mut h = Sha256::new();
    h.update(DOMAIN_PREFIX);
    h.update(&[KIND_AXIOM_BUNDLE]);
    h.update(ax_digest.as_bytes());
    h.update(&(deps.len() as u64).to_le_bytes());
    for dep_id in deps {
        let dep_decl = export.decl(dep_id).expect("visited dep exists");
        let dd = canonical_decl_digest(export, dep_decl)?;
        h.update(dd.as_bytes());
    }
    Ok(h.finalize())
}

#[cfg(test)]
mod tests {
    use std::io::Cursor;

    use super::*;
    use crate::export::{ExportLimits, parse_export_stream};

    const META: &str = r#"{"meta":{"exporter":{"name":"lean4export","version":"3.1.0"},"format":{"version":"3.1.0"},"lean":{"version":"4.37.1","githash":"6be762c4573d467cf3159beda61a8e74cc269a36"}}}"#;

    fn parse(lines: &[&str], targets: &[&str]) -> ParsedExport {
        let mut buf = String::from(META);
        buf.push('\n');
        for l in lines {
            buf.push_str(l);
            buf.push('\n');
        }
        parse_export_stream(
            &mut Cursor::new(buf.into_bytes()),
            targets,
            ExportLimits::default(),
        )
        .expect("synthetic export should parse")
    }

    #[test]
    fn name_ranks_matches_cmp_names_for_all_pairs() {
        let export = parse(
            &[
                r#"{"in":1,"str":{"pre":0,"str":"b"}}"#,
                r#"{"in":2,"str":{"pre":0,"str":"a"}}"#,
                r#"{"in":3,"str":{"pre":2,"str":"b"}}"#,
                r#"{"in":4,"str":{"pre":0,"str":"a.b"}}"#,
                r#"{"in":5,"str":{"pre":2,"str":"c"}}"#,
                r#"{"in":6,"str":{"pre":3,"str":"c"}}"#,
                r#"{"in":7,"num":{"pre":0,"i":1}}"#,
                r#"{"in":8,"str":{"pre":0,"str":"1"}}"#,
                r#"{"in":9,"num":{"pre":0,"i":0}}"#,
                r#"{"in":10,"num":{"pre":0,"i":10}}"#,
                r#"{"in":11,"num":{"pre":2,"i":2}}"#,
                r#"{"in":12,"str":{"pre":2,"str":"2"}}"#,
                r#"{"in":13,"str":{"pre":7,"str":"tail"}}"#,
                r#"{"ie":0,"sort":0}"#,
                r#"{"axiom":{"name":1,"levelParams":[],"type":0,"isUnsafe":false}}"#,
            ],
            &["b"],
        );
        let ranks = NameRanks::build(&export);
        let n = export.unique_name_count();
        assert_eq!(n, 14);
        let mut seen = vec![false; n];
        for i in 0..n {
            let id_i = NameId::from_raw(i as u32);
            let r = ranks.rank(id_i) as usize;
            assert!(!seen[r], "duplicate rank {r}");
            seen[r] = true;
            for j in 0..n {
                let id_j = NameId::from_raw(j as u32);
                assert_eq!(
                    ranks.cmp(id_i, id_j),
                    export.cmp_names(id_i, id_j),
                    "mismatch for ({i}, {j})"
                );
            }
        }
        assert!(seen.into_iter().all(|v| v));
    }

    #[test]
    fn canonical_decl_digest_alpha_invariance_and_semantic_sensitivity() {
        // Base export with level params [u, v], Lam/ForallE/LetE/Proj/NatVal/StrVal, def, opaque, thm, quot.
        let base = parse(
            &[
                r#"{"in":1,"str":{"pre":0,"str":"u"}}"#,
                r#"{"in":2,"str":{"pre":0,"str":"v"}}"#,
                r#"{"in":3,"str":{"pre":0,"str":"x"}}"#,
                r#"{"in":4,"str":{"pre":0,"str":"Nat"}}"#,
                r#"{"in":5,"str":{"pre":0,"str":"Char"}}"#,
                r#"{"in":6,"str":{"pre":5,"str":"ofNat"}}"#,
                r#"{"in":7,"str":{"pre":0,"str":"String"}}"#,
                r#"{"in":8,"str":{"pre":7,"str":"ofList"}}"#,
                r#"{"in":9,"str":{"pre":0,"str":"D"}}"#,
                r#"{"in":10,"str":{"pre":0,"str":"O"}}"#,
                r#"{"in":11,"str":{"pre":0,"str":"T"}}"#,
                r#"{"in":12,"str":{"pre":0,"str":"Q"}}"#,
                r#"{"il":1,"param":1}"#,
                r#"{"il":2,"param":2}"#,
                r#"{"il":3,"succ":1}"#,
                r#"{"il":4,"max":[3,2]}"#,
                r#"{"il":5,"imax":[1,2]}"#,
                r#"{"ie":0,"sort":0}"#,
                r#"{"ie":1,"sort":4}"#,
                r#"{"ie":2,"sort":5}"#,
                r#"{"ie":3,"bvar":0}"#,
                r#"{"ie":4,"lam":{"name":3,"type":1,"body":3,"binderInfo":"default"}}"#,
                r#"{"ie":5,"forallE":{"name":3,"type":1,"body":2,"binderInfo":"implicit"}}"#,
                r#"{"ie":6,"letE":{"name":3,"type":1,"value":4,"body":3,"nondep":false}}"#,
                r#"{"ie":7,"natVal":"42"}"#,
                r#"{"ie":8,"strVal":"hi"}"#,
                r#"{"ie":9,"app":{"fn":6,"arg":7}}"#,
                r#"{"ie":10,"app":{"fn":9,"arg":8}}"#,
                r#"{"axiom":{"name":4,"levelParams":[],"type":0,"isUnsafe":false}}"#,
                r#"{"axiom":{"name":6,"levelParams":[],"type":0,"isUnsafe":false}}"#,
                r#"{"axiom":{"name":8,"levelParams":[],"type":0,"isUnsafe":false}}"#,
                r#"{"def":{"name":9,"levelParams":[1,2],"type":5,"value":10,"hints":{"regular":2},"safety":"safe","all":[9]}}"#,
                r#"{"opaque":{"name":10,"levelParams":[1,2],"type":5,"value":10,"all":[10],"isUnsafe":false}}"#,
                r#"{"thm":{"name":11,"levelParams":[1,2],"type":5,"value":10,"all":[11]}}"#,
                r#"{"quot":{"name":12,"levelParams":[1,2],"type":1,"kind":"type"}}"#,
            ],
            &["D"],
        );
        // Alpha-equivalent export: renamed level params [p1, p2], renamed binder y,
        // changed binderInfo, flipped letE.nondep, changed non-semantic `all` lists,
        // changed thm value, and reordered name IDs.
        let alpha = parse(
            &[
                r#"{"in":1,"str":{"pre":0,"str":"p2"}}"#,
                r#"{"in":2,"str":{"pre":0,"str":"p1"}}"#,
                r#"{"in":3,"str":{"pre":0,"str":"y"}}"#,
                r#"{"in":4,"str":{"pre":0,"str":"String"}}"#,
                r#"{"in":5,"str":{"pre":4,"str":"ofList"}}"#,
                r#"{"in":6,"str":{"pre":0,"str":"Char"}}"#,
                r#"{"in":7,"str":{"pre":6,"str":"ofNat"}}"#,
                r#"{"in":8,"str":{"pre":0,"str":"Nat"}}"#,
                r#"{"in":9,"str":{"pre":0,"str":"D"}}"#,
                r#"{"in":10,"str":{"pre":0,"str":"O"}}"#,
                r#"{"in":11,"str":{"pre":0,"str":"T"}}"#,
                r#"{"in":12,"str":{"pre":0,"str":"Q"}}"#,
                r#"{"il":1,"param":2}"#,
                r#"{"il":2,"param":1}"#,
                r#"{"il":3,"succ":1}"#,
                r#"{"il":4,"max":[3,2]}"#,
                r#"{"il":5,"imax":[1,2]}"#,
                r#"{"ie":0,"sort":0}"#,
                r#"{"ie":1,"sort":4}"#,
                r#"{"ie":2,"sort":5}"#,
                r#"{"ie":3,"bvar":0}"#,
                r#"{"ie":4,"lam":{"name":3,"type":1,"body":3,"binderInfo":"instImplicit"}}"#,
                r#"{"ie":5,"forallE":{"name":3,"type":1,"body":2,"binderInfo":"strictImplicit"}}"#,
                r#"{"ie":6,"letE":{"name":3,"type":1,"value":4,"body":3,"nondep":true}}"#,
                r#"{"ie":7,"natVal":"42"}"#,
                r#"{"ie":8,"strVal":"hi"}"#,
                r#"{"ie":9,"app":{"fn":6,"arg":7}}"#,
                r#"{"ie":10,"app":{"fn":9,"arg":8}}"#,
                r#"{"axiom":{"name":8,"levelParams":[],"type":0,"isUnsafe":false}}"#,
                r#"{"axiom":{"name":7,"levelParams":[],"type":0,"isUnsafe":false}}"#,
                r#"{"axiom":{"name":5,"levelParams":[],"type":0,"isUnsafe":false}}"#,
                r#"{"def":{"name":9,"levelParams":[2,1],"type":5,"value":10,"hints":{"regular":2},"safety":"safe","all":[9,10]}}"#,
                r#"{"opaque":{"name":10,"levelParams":[2,1],"type":5,"value":10,"all":[10,9],"isUnsafe":false}}"#,
                r#"{"thm":{"name":11,"levelParams":[2,1],"type":5,"value":0,"all":[11,9]}}"#,
                r#"{"quot":{"name":12,"levelParams":[2,1],"type":1,"kind":"type"}}"#,
            ],
            &["D"],
        );

        for name in ["D", "O", "T", "Q"] {
            let d1 = canonical_decl_digest(
                &base,
                base.decl(base.resolve_target(name).unwrap()).unwrap(),
            )
            .unwrap();
            let d2 = canonical_decl_digest(
                &alpha,
                alpha.decl(alpha.resolve_target(name).unwrap()).unwrap(),
            )
            .unwrap();
            assert_eq!(d1, d2, "alpha-equivalent digests should match for {name}");
        }

        // Semantic mutations must all change the digest:
        // 1. Swapping levelParams order [u, v] -> [v, u].
        let swapped_lp = parse(
            &[
                r#"{"in":1,"str":{"pre":0,"str":"u"}}"#,
                r#"{"in":2,"str":{"pre":0,"str":"v"}}"#,
                r#"{"in":3,"str":{"pre":0,"str":"T"}}"#,
                r#"{"il":1,"param":1}"#,
                r#"{"il":2,"param":2}"#,
                r#"{"il":3,"succ":1}"#,
                r#"{"il":4,"max":[3,2]}"#,
                r#"{"il":5,"imax":[1,2]}"#,
                r#"{"ie":0,"sort":4}"#,
                r#"{"ie":1,"sort":5}"#,
                r#"{"ie":2,"forallE":{"name":1,"type":0,"body":1,"binderInfo":"default"}}"#,
                r#"{"thm":{"name":3,"levelParams":[2,1],"type":2,"value":0,"all":[3]}}"#,
            ],
            &["T"],
        );
        let base_t =
            canonical_decl_digest(&base, base.decl(base.resolve_target("T").unwrap()).unwrap())
                .unwrap();
        let swap_t = canonical_decl_digest(
            &swapped_lp,
            swapped_lp
                .decl(swapped_lp.resolve_target("T").unwrap())
                .unwrap(),
        )
        .unwrap();
        assert_ne!(base_t, swap_t);

        // 2. Def hints regular(2) vs regular(3) vs opaque vs abbrev.
        let mut hint_digests = Vec::new();
        for hints in [
            r#""opaque""#,
            r#""abbrev""#,
            r#"{"regular":2}"#,
            r#"{"regular":3}"#,
        ] {
            let line = format!(
                r#"{{"def":{{"name":1,"levelParams":[],"type":0,"value":0,"hints":{hints},"safety":"safe","all":[1]}}}}"#
            );
            let exp = parse(
                &[
                    r#"{"in":1,"str":{"pre":0,"str":"D"}}"#,
                    r#"{"ie":0,"sort":0}"#,
                    &line,
                ],
                &["D"],
            );
            let d =
                canonical_decl_digest(&exp, exp.decl(exp.resolve_target("D").unwrap()).unwrap())
                    .unwrap();
            assert!(
                !hint_digests.contains(&d),
                "duplicate digest for hints={hints}"
            );
            hint_digests.push(d);
        }

        // 3. Quot kinds all distinct.
        let mut quot_digests = Vec::new();
        for qk in ["type", "ctor", "lift", "ind"] {
            let line =
                format!(r#"{{"quot":{{"name":1,"levelParams":[],"type":0,"kind":"{qk}"}}}}"#);
            let exp = parse(
                &[
                    r#"{"in":1,"str":{"pre":0,"str":"Q"}}"#,
                    r#"{"ie":0,"sort":0}"#,
                    &line,
                ],
                &["Q"],
            );
            let d =
                canonical_decl_digest(&exp, exp.decl(exp.resolve_target("Q").unwrap()).unwrap())
                    .unwrap();
            assert!(
                !quot_digests.contains(&d),
                "duplicate digest for quot kind={qk}"
            );
            quot_digests.push(d);
        }

        // 4. Opaque value difference.
        let op1 = parse(
            &[
                r#"{"in":1,"str":{"pre":0,"str":"O"}}"#,
                r#"{"ie":0,"sort":0}"#,
                r#"{"ie":1,"bvar":0}"#,
                r#"{"opaque":{"name":1,"levelParams":[],"type":0,"value":0,"all":[1],"isUnsafe":false}}"#,
            ],
            &["O"],
        );
        let op2 = parse(
            &[
                r#"{"in":1,"str":{"pre":0,"str":"O"}}"#,
                r#"{"ie":0,"sort":0}"#,
                r#"{"ie":1,"bvar":0}"#,
                r#"{"opaque":{"name":1,"levelParams":[],"type":0,"value":1,"all":[1],"isUnsafe":false}}"#,
            ],
            &["O"],
        );
        assert_ne!(
            canonical_decl_digest(&op1, op1.decl(op1.resolve_target("O").unwrap()).unwrap())
                .unwrap(),
            canonical_decl_digest(&op2, op2.decl(op2.resolve_target("O").unwrap()).unwrap())
                .unwrap(),
        );

        // 5. Name Str("1") vs Num(1) and Str("a.b") vs Str("a").Str("b").
        let n_num1 = parse(
            &[
                r#"{"in":1,"num":{"pre":0,"i":1}}"#,
                r#"{"in":2,"str":{"pre":0,"str":"A"}}"#,
                r#"{"ie":0,"sort":0}"#,
                r#"{"ie":1,"const":{"name":1,"us":[]}}"#,
                r#"{"axiom":{"name":1,"levelParams":[],"type":0,"isUnsafe":false}}"#,
                r#"{"axiom":{"name":2,"levelParams":[],"type":1,"isUnsafe":false}}"#,
            ],
            &["A"],
        );
        let n_str1_ref = parse(
            &[
                r#"{"in":1,"str":{"pre":0,"str":"1"}}"#,
                r#"{"in":2,"str":{"pre":0,"str":"A"}}"#,
                r#"{"ie":0,"sort":0}"#,
                r#"{"ie":1,"const":{"name":1,"us":[]}}"#,
                r#"{"axiom":{"name":1,"levelParams":[],"type":0,"isUnsafe":false}}"#,
                r#"{"axiom":{"name":2,"levelParams":[],"type":1,"isUnsafe":false}}"#,
            ],
            &["A"],
        );
        assert_ne!(
            canonical_decl_digest(
                &n_num1,
                n_num1.decl(n_num1.resolve_target("A").unwrap()).unwrap()
            )
            .unwrap(),
            canonical_decl_digest(
                &n_str1_ref,
                n_str1_ref
                    .decl(n_str1_ref.resolve_target("A").unwrap())
                    .unwrap()
            )
            .unwrap(),
        );

        let n_dotted = parse(
            &[
                r#"{"in":1,"str":{"pre":0,"str":"a.b"}}"#,
                r#"{"in":2,"str":{"pre":0,"str":"A"}}"#,
                r#"{"ie":0,"sort":0}"#,
                r#"{"ie":1,"const":{"name":1,"us":[]}}"#,
                r#"{"axiom":{"name":1,"levelParams":[],"type":0,"isUnsafe":false}}"#,
                r#"{"axiom":{"name":2,"levelParams":[],"type":1,"isUnsafe":false}}"#,
            ],
            &["A"],
        );
        let n_nested = parse(
            &[
                r#"{"in":1,"str":{"pre":0,"str":"a"}}"#,
                r#"{"in":2,"str":{"pre":1,"str":"b"}}"#,
                r#"{"in":3,"str":{"pre":0,"str":"A"}}"#,
                r#"{"ie":0,"sort":0}"#,
                r#"{"ie":1,"const":{"name":2,"us":[]}}"#,
                r#"{"axiom":{"name":2,"levelParams":[],"type":0,"isUnsafe":false}}"#,
                r#"{"axiom":{"name":3,"levelParams":[],"type":1,"isUnsafe":false}}"#,
            ],
            &["A"],
        );
        assert_ne!(
            canonical_decl_digest(
                &n_dotted,
                n_dotted
                    .decl(n_dotted.resolve_target("A").unwrap())
                    .unwrap()
            )
            .unwrap(),
            canonical_decl_digest(
                &n_nested,
                n_nested
                    .decl(n_nested.resolve_target("A").unwrap())
                    .unwrap()
            )
            .unwrap(),
        );
    }

    #[test]
    fn canonical_axiom_bundle_digest_sensitive_to_transitive_inductive_and_rec_rules() {
        let mk = |rec_rule_rhs: &str, ctor_fields: u64, k_flag: bool| {
            let ind = format!(
                r#"{{"inductive":{{"types":[{{"name":1,"levelParams":[],"type":0,"numParams":0,"numIndices":0,"all":[1],"ctors":[2],"numNested":0,"isRec":false,"isReflexive":false,"isUnsafe":false}}],"ctors":[{{"name":2,"levelParams":[],"type":1,"induct":1,"cidx":0,"numParams":0,"numFields":{ctor_fields},"isUnsafe":false}}],"recs":[{{"name":3,"levelParams":[],"type":0,"all":[1],"numParams":0,"numIndices":0,"numMotives":1,"numMinors":1,"rules":[{{"ctor":2,"nfields":0,"rhs":{rec_rule_rhs}}}],"k":{k_flag},"isUnsafe":false}}]}}}}"#
            );
            parse(
                &[
                    r#"{"in":1,"str":{"pre":0,"str":"Iff"}}"#,
                    r#"{"in":2,"str":{"pre":1,"str":"intro"}}"#,
                    r#"{"in":3,"str":{"pre":1,"str":"rec"}}"#,
                    r#"{"in":4,"str":{"pre":0,"str":"propext"}}"#,
                    r#"{"ie":0,"sort":0}"#,
                    r#"{"ie":1,"const":{"name":1,"us":[]}}"#,
                    r#"{"ie":2,"bvar":0}"#,
                    &ind,
                    r#"{"axiom":{"name":4,"levelParams":[],"type":1,"isUnsafe":false}}"#,
                ],
                &["propext"],
            )
        };
        let e_base = mk("0", 2, false);
        let e_rhs = mk("2", 2, false);
        let e_fields = mk("0", 0, false);
        let e_k = mk("0", 2, true);

        let digest = |e: &ParsedExport| {
            let ranks = NameRanks::build(e);
            canonical_axiom_bundle_digest(e, e.resolve_target("propext").unwrap(), &ranks).unwrap()
        };
        let d_base = digest(&e_base);
        assert_ne!(
            d_base,
            digest(&e_rhs),
            "rec rule rhs change must alter bundle digest"
        );
        assert_ne!(
            d_base,
            digest(&e_fields),
            "ctor numFields change must alter bundle digest"
        );
        assert_ne!(
            d_base,
            digest(&e_k),
            "rec k flag change must alter bundle digest"
        );

        // Undeclared name id passed directly to canonical_axiom_bundle_digest fails closed.
        let ranks = NameRanks::build(&e_base);
        assert_eq!(
            canonical_axiom_bundle_digest(&e_base, NameId::ANONYMOUS, &ranks),
            Err(CanonError::UndeclaredConstant {
                name: NameId::ANONYMOUS
            })
        );
    }

    #[test]
    fn validate_decl_level_params_catches_duplicates_and_undeclared_in_all_positions() {
        // Duplicate levelParams even with ground type.
        let dup = parse(
            &[
                r#"{"in":1,"str":{"pre":0,"str":"u"}}"#,
                r#"{"in":2,"str":{"pre":0,"str":"A"}}"#,
                r#"{"ie":0,"sort":0}"#,
                r#"{"axiom":{"name":2,"levelParams":[1,1],"type":0,"isUnsafe":false}}"#,
            ],
            &["A"],
        );
        let mask = LevelParamMask::build(&dup);
        assert_eq!(
            validate_decl_level_params(
                &dup,
                dup.decl(dup.resolve_target("A").unwrap()).unwrap(),
                &mask
            ),
            Err(CanonError::DuplicateLevelParam {
                decl: dup.resolve_target("A").unwrap(),
                param: dup.lookup_name(&[NameComponent::Str("u")]).unwrap(),
            })
        );

        // Undeclared param in Sort, Const.us, Def.value, and InductiveRec.rules[0].rhs.
        let bad_rec = parse(
            &[
                r#"{"in":1,"str":{"pre":0,"str":"u"}}"#,
                r#"{"in":2,"str":{"pre":0,"str":"v"}}"#,
                r#"{"in":3,"str":{"pre":0,"str":"I"}}"#,
                r#"{"in":4,"str":{"pre":3,"str":"c"}}"#,
                r#"{"in":5,"str":{"pre":3,"str":"rec"}}"#,
                r#"{"il":1,"param":1}"#,
                r#"{"il":2,"param":2}"#,
                r#"{"il":3,"max":[1,2]}"#,
                r#"{"ie":0,"sort":0}"#,
                r#"{"ie":1,"sort":3}"#,
                r#"{"inductive":{"types":[{"name":3,"levelParams":[1],"type":0,"numParams":0,"numIndices":0,"all":[3],"ctors":[4],"numNested":0,"isRec":false,"isReflexive":false,"isUnsafe":false}],"ctors":[{"name":4,"levelParams":[1],"type":0,"induct":3,"cidx":0,"numParams":0,"numFields":0,"isUnsafe":false}],"recs":[{"name":5,"levelParams":[1],"type":0,"all":[3],"numParams":0,"numIndices":0,"numMotives":1,"numMinors":1,"rules":[{"ctor":4,"nfields":0,"rhs":1}],"k":false,"isUnsafe":false}]}}"#,
            ],
            &["I"],
        );
        let mask = LevelParamMask::build(&bad_rec);
        assert!(!mask.expr_has_param[0]);
        assert!(mask.expr_has_param[1]);
        assert_eq!(
            validate_decl_level_params(
                &bad_rec,
                bad_rec
                    .decl(bad_rec.resolve_target("I.rec").unwrap())
                    .unwrap(),
                &mask
            ),
            Err(CanonError::UndeclaredLevelParam {
                decl: bad_rec.resolve_target("I.rec").unwrap(),
                param: bad_rec.lookup_name(&[NameComponent::Str("v")]).unwrap(),
            })
        );

        // Cover every LevelNode (Succ/Max/Imax) and ExprNode (App/Lam/ForallE/LetE/Proj/Const.us)
        // propagation branch in LevelParamMask and validate_decl_level_params.
        let deep_cases: &[&[&str]] = &[
            &[r#"{"il":1,"param":1}"#],
            &[r#"{"il":1,"param":1}"#, r#"{"il":2,"succ":1}"#],
            &[r#"{"il":1,"param":1}"#, r#"{"il":2,"imax":[0,1]}"#],
        ];
        for (i, lv_lines) in deep_cases.iter().enumerate() {
            let mut lines: Vec<String> = vec![
                r#"{"in":1,"str":{"pre":0,"str":"u"}}"#.to_string(),
                r#"{"in":2,"str":{"pre":0,"str":"P"}}"#.to_string(),
                r#"{"in":3,"str":{"pre":0,"str":"T"}}"#.to_string(),
            ];
            for l in *lv_lines {
                lines.push((*l).to_string());
            }
            let top_lv = lv_lines.len();
            lines.push(r#"{"ie":0,"sort":0}"#.to_string());
            lines.push(format!(r#"{{"ie":1,"sort":{top_lv}}}"#));
            lines.push(r#"{"ie":2,"bvar":0}"#.to_string());
            lines.push(
                r#"{"ie":3,"lam":{"name":1,"type":0,"body":1,"binderInfo":"default"}}"#.to_string(),
            );
            lines.push(
                r#"{"ie":4,"forallE":{"name":1,"type":0,"body":3,"binderInfo":"default"}}"#
                    .to_string(),
            );
            lines.push(
                r#"{"ie":5,"letE":{"name":1,"type":0,"value":0,"body":4,"nondep":false}}"#
                    .to_string(),
            );
            lines.push(r#"{"ie":6,"app":{"fn":0,"arg":5}}"#.to_string());
            lines.push(r#"{"ie":7,"proj":{"typeName":2,"idx":0,"struct":6}}"#.to_string());
            lines.push(
                r#"{"axiom":{"name":2,"levelParams":[],"type":0,"isUnsafe":false}}"#.to_string(),
            );
            lines.push(
                r#"{"thm":{"name":3,"levelParams":[],"type":0,"value":7,"all":[3]}}"#.to_string(),
            );
            let refs: Vec<&str> = lines.iter().map(String::as_str).collect();
            let exp = parse(&refs, &["T"]);
            let m = LevelParamMask::build(&exp);
            assert!(
                m.expr_has_param[7],
                "case {i} must propagate param flag to root"
            );
            assert_eq!(
                validate_decl_level_params(
                    &exp,
                    exp.decl(exp.resolve_target("T").unwrap()).unwrap(),
                    &m
                ),
                Err(CanonError::UndeclaredLevelParam {
                    decl: exp.resolve_target("T").unwrap(),
                    param: exp.lookup_name(&[NameComponent::Str("u")]).unwrap(),
                })
            );
        }

        let const_lv = parse(
            &[
                r#"{"in":1,"str":{"pre":0,"str":"u"}}"#,
                r#"{"in":2,"str":{"pre":0,"str":"C"}}"#,
                r#"{"in":3,"str":{"pre":0,"str":"T"}}"#,
                r#"{"il":1,"param":1}"#,
                r#"{"ie":0,"sort":0}"#,
                r#"{"ie":1,"const":{"name":2,"us":[1]}}"#,
                r#"{"axiom":{"name":2,"levelParams":[1],"type":0,"isUnsafe":false}}"#,
                r#"{"thm":{"name":3,"levelParams":[],"type":0,"value":1,"all":[3]}}"#,
            ],
            &["T"],
        );
        let m = LevelParamMask::build(&const_lv);
        assert!(m.expr_has_param[1]);
        assert_eq!(
            validate_decl_level_params(
                &const_lv,
                const_lv
                    .decl(const_lv.resolve_target("T").unwrap())
                    .unwrap(),
                &m
            ),
            Err(CanonError::UndeclaredLevelParam {
                decl: const_lv.resolve_target("T").unwrap(),
                param: const_lv.lookup_name(&[NameComponent::Str("u")]).unwrap(),
            })
        );
    }

    #[test]
    fn canonical_axiom_bundle_digest_is_order_independent_across_transitive_deps() {
        let e1 = parse(
            &[
                r#"{"in":1,"str":{"pre":0,"str":"Nat"}}"#,
                r#"{"in":2,"str":{"pre":0,"str":"D"}}"#,
                r#"{"in":3,"str":{"pre":0,"str":"Q"}}"#,
                r#"{"in":4,"str":{"pre":0,"str":"Ax"}}"#,
                r#"{"ie":0,"sort":0}"#,
                r#"{"ie":1,"natVal":"5"}"#,
                r#"{"ie":2,"const":{"name":3,"us":[]}}"#,
                r#"{"ie":3,"app":{"fn":2,"arg":1}}"#,
                r#"{"ie":4,"const":{"name":2,"us":[]}}"#,
                r#"{"axiom":{"name":1,"levelParams":[],"type":0,"isUnsafe":false}}"#,
                r#"{"quot":{"name":3,"levelParams":[],"type":0,"kind":"type"}}"#,
                r#"{"def":{"name":2,"levelParams":[],"type":0,"value":3,"hints":{"regular":1},"safety":"safe","all":[2]}}"#,
                r#"{"axiom":{"name":4,"levelParams":[],"type":4,"isUnsafe":false}}"#,
            ],
            &["Ax"],
        );
        let e2 = parse(
            &[
                r#"{"in":1,"str":{"pre":0,"str":"Ax"}}"#,
                r#"{"in":2,"str":{"pre":0,"str":"Q"}}"#,
                r#"{"in":3,"str":{"pre":0,"str":"D"}}"#,
                r#"{"in":4,"str":{"pre":0,"str":"Nat"}}"#,
                r#"{"ie":0,"sort":0}"#,
                r#"{"ie":1,"const":{"name":2,"us":[]}}"#,
                r#"{"ie":2,"natVal":"5"}"#,
                r#"{"ie":3,"app":{"fn":1,"arg":2}}"#,
                r#"{"ie":4,"const":{"name":3,"us":[]}}"#,
                r#"{"quot":{"name":2,"levelParams":[],"type":0,"kind":"type"}}"#,
                r#"{"axiom":{"name":4,"levelParams":[],"type":0,"isUnsafe":false}}"#,
                r#"{"def":{"name":3,"levelParams":[],"type":0,"value":3,"hints":{"regular":1},"safety":"safe","all":[3]}}"#,
                r#"{"axiom":{"name":1,"levelParams":[],"type":4,"isUnsafe":false}}"#,
            ],
            &["Ax"],
        );
        let d1 = canonical_axiom_bundle_digest(
            &e1,
            e1.resolve_target("Ax").unwrap(),
            &NameRanks::build(&e1),
        )
        .unwrap();
        let d2 = canonical_axiom_bundle_digest(
            &e2,
            e2.resolve_target("Ax").unwrap(),
            &NameRanks::build(&e2),
        )
        .unwrap();
        assert_eq!(d1, d2);

        // Bundle digest hashes deps strictly in NameRanks order (DFS pops Z before A).
        let ez = parse(
            &[
                r#"{"in":1,"str":{"pre":0,"str":"A"}}"#,
                r#"{"in":2,"str":{"pre":0,"str":"Z"}}"#,
                r#"{"in":3,"str":{"pre":0,"str":"Ax"}}"#,
                r#"{"in":4,"str":{"pre":0,"str":""}}"#,
                r#"{"in":5,"num":{"pre":0,"i":0}}"#,
                r#"{"ie":0,"sort":0}"#,
                r#"{"ie":1,"const":{"name":1,"us":[]}}"#,
                r#"{"ie":2,"const":{"name":2,"us":[]}}"#,
                r#"{"ie":3,"app":{"fn":1,"arg":2}}"#,
                r#"{"axiom":{"name":1,"levelParams":[],"type":0,"isUnsafe":false}}"#,
                r#"{"axiom":{"name":2,"levelParams":[],"type":0,"isUnsafe":false}}"#,
                r#"{"axiom":{"name":3,"levelParams":[],"type":3,"isUnsafe":false}}"#,
            ],
            &["Ax"],
        );
        let [ax, a, z] = ["Ax", "A", "Z"].map(|n| ez.resolve_target(n).unwrap());
        let mut h = Sha256::new();
        h.update(DOMAIN_PREFIX);
        h.update(&[KIND_AXIOM_BUNDLE]);
        h.update(
            canonical_decl_digest(&ez, ez.decl(ax).unwrap())
                .unwrap()
                .as_bytes(),
        );
        h.update(&2u64.to_le_bytes());
        for dep in [a, z] {
            h.update(
                canonical_decl_digest(&ez, ez.decl(dep).unwrap())
                    .unwrap()
                    .as_bytes(),
            );
        }
        assert_eq!(
            canonical_axiom_bundle_digest(&ez, ax, &NameRanks::build(&ez)).unwrap(),
            h.finalize()
        );
        // Same-length 9-byte Str("") vs Num(0) must differ via tag byte b"S"/b"N".
        let [mut hs, mut hn] = [Sha256::new(), Sha256::new()];
        feed_canonical_name(&mut hs, &ez, NameId::from_raw(4));
        feed_canonical_name(&mut hn, &ez, NameId::from_raw(5));
        assert_ne!(hs.finalize(), hn.finalize());
    }

    #[test]
    fn canonical_decl_digest_field_by_field_sensitivity_and_invariance() {
        // Every row below mutates exactly one field on an otherwise identical valid
        // format 3.1.0 export. Note: combinations rejected by parse_export_stream
        // (such as dangling table indices, empty inductive types, or undeclared
        // constant names in all/ctors/induct/rule.ctor) cannot form a ParsedExport
        // and are therefore excluded here; valid two-type mutual blocks allow
        // toggling all/ctors/induct/rule.ctor independently.
        fn decl_digest(lines: &[&str], target: &str) -> Digest {
            let exp = parse(lines, &[target]);
            let id = exp.resolve_target(target).unwrap();
            canonical_decl_digest(&exp, exp.decl(id).unwrap()).unwrap()
        }

        // 1. Levels & expressions & declaration kinds/arity (base `def D`).
        let base_def = [
            r#"{"in":1,"str":{"pre":0,"str":"u"}}"#,
            r#"{"in":2,"str":{"pre":0,"str":"v"}}"#,
            r#"{"in":3,"str":{"pre":0,"str":"x"}}"#,
            r#"{"in":4,"str":{"pre":0,"str":"y"}}"#,
            r#"{"in":5,"str":{"pre":0,"str":"Nat"}}"#,
            r#"{"in":6,"str":{"pre":0,"str":"Char"}}"#,
            r#"{"in":7,"str":{"pre":6,"str":"ofNat"}}"#,
            r#"{"in":8,"str":{"pre":0,"str":"String"}}"#,
            r#"{"in":9,"str":{"pre":8,"str":"ofList"}}"#,
            r#"{"in":10,"str":{"pre":0,"str":"A"}}"#,
            r#"{"in":11,"str":{"pre":0,"str":"B"}}"#,
            r#"{"in":12,"str":{"pre":0,"str":"D"}}"#,
            r#"{"il":1,"param":1}"#,
            r#"{"il":2,"param":2}"#,
            r#"{"il":3,"succ":1}"#,
            r#"{"il":4,"max":[1,2]}"#,
            r#"{"ie":0,"sort":0}"#,
            r#"{"ie":1,"sort":3}"#,
            r#"{"ie":2,"sort":4}"#,
            r#"{"ie":3,"bvar":0}"#,
            r#"{"ie":4,"const":{"name":10,"us":[1]}}"#,
            r#"{"ie":5,"app":{"fn":1,"arg":2}}"#,
            r#"{"ie":6,"lam":{"name":3,"type":1,"body":3,"binderInfo":"default"}}"#,
            r#"{"ie":7,"letE":{"name":3,"type":1,"value":4,"body":5,"nondep":false}}"#,
            r#"{"ie":8,"proj":{"typeName":10,"idx":0,"struct":6}}"#,
            r#"{"ie":9,"natVal":"1"}"#,
            r#"{"ie":10,"strVal":"a"}"#,
            r#"{"ie":11,"app":{"fn":7,"arg":8}}"#,
            r#"{"ie":12,"app":{"fn":9,"arg":10}}"#,
            r#"{"ie":13,"app":{"fn":11,"arg":12}}"#,
            r#"{"axiom":{"name":5,"levelParams":[],"type":0,"isUnsafe":false}}"#,
            r#"{"axiom":{"name":7,"levelParams":[],"type":0,"isUnsafe":false}}"#,
            r#"{"axiom":{"name":9,"levelParams":[],"type":0,"isUnsafe":false}}"#,
            r#"{"axiom":{"name":10,"levelParams":[1],"type":0,"isUnsafe":false}}"#,
            r#"{"axiom":{"name":11,"levelParams":[1],"type":0,"isUnsafe":false}}"#,
            r#"{"def":{"name":12,"levelParams":[1,2],"type":2,"value":13,"hints":{"regular":1},"safety":"safe","all":[12]}}"#,
        ];
        let d_base = decl_digest(&base_def, "D");

        // Each single-field semantic mutation MUST alter the digest.
        let mut_def = |idx: usize, old: &str, new: &str| {
            let mut lines: Vec<String> = base_def.iter().map(|s| (*s).to_string()).collect();
            assert_eq!(lines[idx].matches(old).count(), 1, "pattern {old} on {idx}");
            lines[idx] = lines[idx].replacen(old, new, 1);
            let refs: Vec<&str> = lines.iter().map(String::as_str).collect();
            decl_digest(&refs, "D")
        };
        for &(label, idx, old, new) in &[
            ("level_max_vs_imax", 15, r#""max""#, r#""imax""#),
            ("level_succ_depth", 14, r#""succ":1"#, r#""succ":0"#),
            ("level_param_pos_swap", 15, "[1,2]", "[2,1]"),
            ("expr_bvar_index", 19, r#""bvar":0"#, r#""bvar":1"#),
            ("expr_lam_type", 22, r#""type":1"#, r#""type":0"#),
            ("expr_lam_vs_forallE", 22, r#""lam""#, r#""forallE""#),
            (
                "expr_app_fn_arg_swap",
                21,
                r#""fn":1,"arg":2"#,
                r#""fn":2,"arg":1"#,
            ),
            ("expr_const_name", 20, r#""name":10"#, r#""name":11"#),
            ("expr_const_level_arg", 20, r#""us":[1]"#, r#""us":[2]"#),
            ("expr_letE_type", 23, r#""type":1"#, r#""type":0"#),
            ("expr_letE_value", 23, r#""value":4"#, r#""value":0"#),
            ("expr_letE_body", 23, r#""body":5"#, r#""body":0"#),
            (
                "expr_proj_typeName",
                24,
                r#""typeName":10"#,
                r#""typeName":11"#,
            ),
            ("expr_proj_idx", 24, r#""idx":0"#, r#""idx":1"#),
            ("expr_natVal_content", 25, r#""1""#, r#""2""#),
            ("expr_strVal_content", 26, r#""a""#, r#""b""#),
            ("decl_def_value", 35, r#""value":13"#, r#""value":0"#),
            ("decl_levelParams_arity", 35, "[1,2]", "[1,2,3]"),
            (
                "decl_def_to_opaque",
                35,
                base_def[35],
                r#"{"opaque":{"name":12,"levelParams":[1,2],"type":2,"value":13,"all":[12],"isUnsafe":false}}"#,
            ),
            (
                "decl_def_to_axiom",
                35,
                base_def[35],
                r#"{"axiom":{"name":12,"levelParams":[1,2],"type":2,"isUnsafe":false}}"#,
            ),
            (
                "decl_def_to_thm",
                35,
                base_def[35],
                r#"{"thm":{"name":12,"levelParams":[1,2],"type":2,"value":13,"all":[12]}}"#,
            ),
        ] {
            assert_ne!(
                mut_def(idx, old, new),
                d_base,
                "mutation {label} must change digest"
            );
        }

        // Ignored non-semantic fields MUST leave the digest invariant.
        for &(label, idx, old, new) in &[
            ("binder_name", 22, r#""name":3"#, r#""name":4"#),
            ("binder_info", 22, r#""default""#, r#""instImplicit""#),
            ("letE_nondep", 23, "false", "true"),
            ("def_all_list", 35, r#""all":[12]"#, r#""all":[12,10]"#),
        ] {
            assert_eq!(
                mut_def(idx, old, new),
                d_base,
                "ignored {label} must not change digest"
            );
        }
        let op_base = r#"{"opaque":{"name":12,"levelParams":[1,2],"type":2,"value":13,"all":[12],"isUnsafe":false}}"#;
        let op_all = r#"{"opaque":{"name":12,"levelParams":[1,2],"type":2,"value":13,"all":[12,10],"isUnsafe":false}}"#;
        assert_eq!(
            mut_def(35, base_def[35], op_base),
            mut_def(35, base_def[35], op_all)
        );
        // Separate checks for ForallE.ty, ForallE.body, and declaration's own name.
        let fe_base = mut_def(22, r#""lam""#, r#""forallE""#);
        assert_ne!(
            mut_def(
                22,
                r#""lam":{"name":3,"type":1"#,
                r#""forallE":{"name":3,"type":0"#
            ),
            fe_base,
            "mutation expr_forallE_type"
        );
        assert_ne!(
            mut_def(
                22,
                r#""lam":{"name":3,"type":1,"body":3"#,
                r#""forallE":{"name":3,"type":1,"body":0"#
            ),
            fe_base,
            "mutation expr_forallE_body"
        );
        let mut renamed = base_def;
        renamed[11] = r#"{"in":12,"str":{"pre":0,"str":"D2"}}"#;
        assert_ne!(
            decl_digest(&renamed, "D2"),
            d_base,
            "mutation decl_own_name"
        );

        // 2. Complete field-by-field sensitivity for InductiveType, InductiveCtor, InductiveRec, and RecursorRule.
        let t1 = r#"{"name":1,"levelParams":[],"type":0,"numParams":0,"numIndices":0,"all":[1,2],"ctors":[3,4],"numNested":0,"isRec":false,"isReflexive":false,"isUnsafe":false}"#;
        let t2 = r#"{"name":2,"levelParams":[],"type":0,"numParams":0,"numIndices":0,"all":[1,2],"ctors":[4],"numNested":0,"isRec":false,"isReflexive":false,"isUnsafe":false}"#;
        let c1 = r#"{"name":3,"levelParams":[],"type":0,"induct":1,"cidx":0,"numParams":0,"numFields":0,"isUnsafe":false}"#;
        let c2 = r#"{"name":4,"levelParams":[],"type":0,"induct":2,"cidx":0,"numParams":0,"numFields":0,"isUnsafe":false}"#;
        let r1 = r#"{"name":5,"levelParams":[],"type":0,"all":[1,2],"numParams":0,"numIndices":0,"numMotives":1,"numMinors":1,"rules":[{"ctor":3,"nfields":0,"rhs":0}],"k":false,"isUnsafe":false}"#;
        let r2 = r#"{"name":6,"levelParams":[],"type":0,"all":[1,2],"numParams":0,"numIndices":0,"numMotives":1,"numMinors":1,"rules":[{"ctor":4,"nfields":0,"rhs":0}],"k":false,"isUnsafe":false}"#;
        let ind_digest_raw = |types: &str, ctors: &str, recs: &str, target: &str| {
            let ind = format!(
                r#"{{"inductive":{{"types":[{types}],"ctors":[{ctors}],"recs":[{recs}]}}}}"#
            );
            decl_digest(
                &[
                    r#"{"in":1,"str":{"pre":0,"str":"I"}}"#,
                    r#"{"in":2,"str":{"pre":0,"str":"J"}}"#,
                    r#"{"in":3,"str":{"pre":1,"str":"c1"}}"#,
                    r#"{"in":4,"str":{"pre":2,"str":"c2"}}"#,
                    r#"{"in":5,"str":{"pre":1,"str":"rec"}}"#,
                    r#"{"in":6,"str":{"pre":2,"str":"rec"}}"#,
                    r#"{"ie":0,"sort":0}"#,
                    r#"{"ie":1,"bvar":0}"#,
                    &ind,
                ],
                target,
            )
        };
        let ind_digest = |parts: [&str; 3], target: &str| {
            ind_digest_raw(
                &format!("{},{}", parts[0], t2),
                &format!("{},{}", parts[1], c2),
                &format!("{},{}", parts[2], r2),
                target,
            )
        };
        let base_parts = [t1, c1, r1];
        let base_digests = [
            ind_digest(base_parts, "I"),
            ind_digest(base_parts, "I.c1"),
            ind_digest(base_parts, "I.rec"),
        ];
        for &(label, slot, target, old, new) in &[
            (
                "type_numParams",
                0,
                "I",
                r#""numParams":0"#,
                r#""numParams":1"#,
            ),
            (
                "type_numIndices",
                0,
                "I",
                r#""numIndices":0"#,
                r#""numIndices":1"#,
            ),
            (
                "type_numNested",
                0,
                "I",
                r#""numNested":0"#,
                r#""numNested":1"#,
            ),
            ("type_isRec", 0, "I", r#""isRec":false"#, r#""isRec":true"#),
            (
                "type_isReflexive",
                0,
                "I",
                r#""isReflexive":false"#,
                r#""isReflexive":true"#,
            ),
            ("type_all", 0, "I", r#""all":[1,2]"#, r#""all":[1]"#),
            ("type_ctors", 0, "I", r#""ctors":[3,4]"#, r#""ctors":[3]"#),
            ("ctor_induct", 1, "I.c1", r#""induct":1"#, r#""induct":2"#),
            ("ctor_cidx", 1, "I.c1", r#""cidx":0"#, r#""cidx":1"#),
            (
                "ctor_numParams",
                1,
                "I.c1",
                r#""numParams":0"#,
                r#""numParams":1"#,
            ),
            (
                "ctor_numFields",
                1,
                "I.c1",
                r#""numFields":0"#,
                r#""numFields":1"#,
            ),
            ("rec_all", 2, "I.rec", r#""all":[1,2]"#, r#""all":[1]"#),
            (
                "rec_numParams",
                2,
                "I.rec",
                r#""numParams":0"#,
                r#""numParams":1"#,
            ),
            (
                "rec_numIndices",
                2,
                "I.rec",
                r#""numIndices":0"#,
                r#""numIndices":1"#,
            ),
            (
                "rec_numMotives",
                2,
                "I.rec",
                r#""numMotives":1"#,
                r#""numMotives":2"#,
            ),
            (
                "rec_numMinors",
                2,
                "I.rec",
                r#""numMinors":1"#,
                r#""numMinors":2"#,
            ),
            ("rec_rule_ctor", 2, "I.rec", r#""ctor":3"#, r#""ctor":4"#),
            (
                "rec_rule_nfields",
                2,
                "I.rec",
                r#""nfields":0"#,
                r#""nfields":1"#,
            ),
            ("rec_rule_rhs", 2, "I.rec", r#""rhs":0"#, r#""rhs":1"#),
            ("rec_k", 2, "I.rec", r#""k":false"#, r#""k":true"#),
        ] {
            assert_eq!(
                base_parts[slot].matches(old).count(),
                1,
                "row {label} match"
            );
            let replaced = base_parts[slot].replacen(old, new, 1);
            let mut parts = base_parts;
            parts[slot] = &replaced;
            assert_ne!(
                ind_digest(parts, target),
                base_digests[slot],
                "inductive mutation {label}"
            );
        }
        // Block-level member list order sensitivity (blk.types, blk.ctors, blk.recs) on all 3 decl kinds.
        let (ts, cs, rs) = (
            format!("{t1},{t2}"),
            format!("{c1},{c2}"),
            format!("{r1},{r2}"),
        );
        let (ts_sw, cs_sw, rs_sw) = (
            format!("{t2},{t1}"),
            format!("{c2},{c1}"),
            format!("{r2},{r1}"),
        );
        for (slot, target) in [(0, "I"), (1, "I.c1"), (2, "I.rec")] {
            assert_ne!(
                ind_digest_raw(&ts_sw, &cs, &rs, target),
                base_digests[slot],
                "blk.types {target}"
            );
            assert_ne!(
                ind_digest_raw(&ts, &cs_sw, &rs, target),
                base_digests[slot],
                "blk.ctors {target}"
            );
            assert_ne!(
                ind_digest_raw(&ts, &cs, &rs_sw, target),
                base_digests[slot],
                "blk.recs {target}"
            );
        }
    }
}
