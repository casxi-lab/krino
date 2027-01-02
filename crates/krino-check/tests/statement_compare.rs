#![forbid(unsafe_code)]

//! Synthetic unit and integration tests for statement-side comparison
//! (`krino_check::compare`) and minimal proposition / safe bounded Lean name
//! rendering (`krino_check::render`).

use std::collections::HashSet;
use std::fs;
use std::io::Cursor;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use krino_check::analyze::{StandardAxiomKind, expected_standard_axiom_digest};
use krino_check::compare::{
    ALL_COMPARE_ERROR_KINDS, CompareErrorKind, CompareOutcome, ComparisonScope, ComparisonState,
    compare_export_targets, compare_exports, compare_handoff,
};
use krino_check::export::{
    ExportErrorKind, ExportLimits, ExportLoadErrorKind, NameComponent, NameId, ParsedExport,
    parse_export_stream,
};
use krino_check::render::{
    MAX_RENDERED_NAME_CHARS, MAX_RENDERED_PROPOSITION_CHARS, RenderErrorKind, is_display_id_shaped,
    is_display_unsafe_char, render_name_bounded, render_name_components_bounded,
    render_target_proposition,
};
use krino_check::seal::{SealBundleRequest, open_for_check, seal_export_bundle};
use krino_check::sha256::{Sha256, sha256};

const META: &str = r#"{"meta":{"exporter":{"name":"lean4export","version":"3.1.0"},"format":{"version":"3.1.0"},"lean":{"version":"4.37.1","githash":"6be762c4573d467cf3159beda61a8e74cc269a36"}}}"#;

fn build_export_bytes(lines: &[&str]) -> Vec<u8> {
    let mut out = String::from(META);
    out.push('\n');
    for line in lines {
        out.push_str(line);
        out.push('\n');
    }
    out.into_bytes()
}

fn parse(lines: &[&str], targets: &[&str]) -> ParsedExport {
    let bytes = build_export_bytes(lines);
    let mut cur = Cursor::new(bytes.as_slice());
    parse_export_stream(&mut cur, targets, ExportLimits::default()).expect("valid export")
}

fn parse_owned(lines: &[String], targets: &[&str]) -> ParsedExport {
    let refs: Vec<&str> = lines.iter().map(String::as_str).collect();
    parse(&refs, targets)
}

fn unique_temp_dir(tag: &str) -> PathBuf {
    static NEXT: AtomicU64 = AtomicU64::new(1);
    let seq = NEXT.fetch_add(1, Ordering::Relaxed);
    let dir =
        std::env::temp_dir().join(format!("krino-stmt-cmp-{tag}-{}-{seq}", std::process::id()));
    fs::create_dir_all(&dir).expect("create temp dir");
    dir
}

struct TempDirGuard(PathBuf);
impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

#[test]
fn catalogue_and_comparison_state_separation() {
    assert_eq!(ALL_COMPARE_ERROR_KINDS.len(), 24);
    let uniq: HashSet<_> = ALL_COMPARE_ERROR_KINDS.iter().copied().collect();
    assert_eq!(uniq.len(), 24);
    for &k in ALL_COMPARE_ERROR_KINDS {
        assert!(!k.to_string().is_empty());
    }
    let proof = parse(
        &[
            r#"{"in":1,"str":{"pre":0,"str":"T"}}"#,
            r#"{"ie":0,"sort":0}"#,
            r#"{"thm":{"name":1,"levelParams":[],"type":0,"value":0,"all":[1]}}"#,
        ],
        &["T"],
    );
    let stmt = parse(
        &[
            r#"{"in":1,"str":{"pre":0,"str":"sorryAx"}}"#,
            r#"{"in":2,"str":{"pre":0,"str":"T"}}"#,
            r#"{"ie":0,"sort":0}"#,
            r#"{"ie":1,"const":{"name":1,"us":[]}}"#,
            r#"{"axiom":{"name":1,"levelParams":[],"type":0,"isUnsafe":false}}"#,
            r#"{"thm":{"name":2,"levelParams":[],"type":0,"value":1,"all":[2]}}"#,
        ],
        &["T"],
    );
    let cmp = compare_exports(&proof, &stmt).expect("match");
    assert_eq!(cmp.scope(), ComparisonScope::AllExportTargets);
    assert_eq!(cmp.targets().len(), 1);
    assert_eq!(cmp.targets()[0].outcome(), CompareOutcome::Match);
    assert_eq!(cmp.targets()[0].target().as_str(), "T");
    assert_eq!(cmp.targets()[0].proposition().text().as_str(), "Prop");
    assert_eq!(cmp.targets()[0].compared_dep_count(), 0);
    assert_ne!(ComparisonState::Uncomputed, ComparisonState::Computed(cmp));
}

#[test]
fn shared_parametric_subexpr_and_level_never_leak_across_declarations() {
    // Both `D1` and `D2` reference the EXACT SAME parametric expr (`ie:5`) and
    // parametric level (`il:3` = `max(succ(u), v)`). On the statement side,
    // `D1` keeps `levelParams = [u, v]` (so `D1` matches!) while `D2` swaps
    // `levelParams = [v, u]` (still referencing the same `ie:5`/`il:3`!).
    // Per-declaration parametric memo reset must reject `D2`.
    let base = [
        r#"{"in":1,"str":{"pre":0,"str":"sorryAx"}}"#,
        r#"{"in":2,"str":{"pre":0,"str":"u"}}"#,
        r#"{"in":3,"str":{"pre":0,"str":"v"}}"#,
        r#"{"in":4,"str":{"pre":0,"str":"D1"}}"#,
        r#"{"in":5,"str":{"pre":0,"str":"D2"}}"#,
        r#"{"in":6,"str":{"pre":0,"str":"T"}}"#,
        r#"{"in":7,"str":{"pre":0,"str":"x"}}"#,
        r#"{"il":1,"param":2}"#,
        r#"{"il":2,"param":3}"#,
        r#"{"il":3,"succ":1}"#,
        r#"{"il":4,"max":[3,2]}"#,
        r#"{"ie":0,"sort":0}"#,
        r#"{"ie":1,"const":{"name":1,"us":[]}}"#,
        r#"{"ie":2,"sort":3}"#,
        r#"{"ie":3,"sort":4}"#,
        r#"{"ie":4,"app":{"fn":2,"arg":3}}"#,
        r#"{"ie":5,"lam":{"name":7,"type":4,"body":0,"binderInfo":"default"}}"#,
        r#"{"ie":6,"const":{"name":4,"us":[0,0]}}"#,
        r#"{"ie":7,"const":{"name":5,"us":[0,0]}}"#,
        r#"{"ie":8,"app":{"fn":6,"arg":7}}"#,
        r#"{"axiom":{"name":1,"levelParams":[],"type":0,"isUnsafe":false}}"#,
        r#"{"def":{"name":4,"levelParams":[2,3],"type":3,"value":5,"hints":"opaque","safety":"safe","all":[4]}}"#,
        r#"{"def":{"name":5,"levelParams":[2,3],"type":3,"value":5,"hints":"opaque","safety":"safe","all":[5]}}"#,
        r#"{"thm":{"name":6,"levelParams":[],"type":8,"value":0,"all":[6]}}"#,
    ];
    let mut stmt_lines: Vec<String> = base.iter().map(|s| (*s).to_string()).collect();
    stmt_lines[23] = r#"{"thm":{"name":6,"levelParams":[],"type":8,"value":1,"all":[6]}}"#.into();

    // Control: identical levelParams on D1 and D2 -> Match.
    let ep = parse(&base, &["T"]);
    let es_ok = parse_owned(&stmt_lines, &["T"]);
    assert!(compare_exports(&ep, &es_ok).is_ok());

    // Swapped `levelParams` on D2 -> MUST reject `DepTypeMismatch(D2)` (level memo).
    let mut stmt_swap_type = stmt_lines.clone();
    stmt_swap_type[22] =
        r#"{"def":{"name":5,"levelParams":[3,2],"type":3,"value":5,"hints":"opaque","safety":"safe","all":[5]}}"#
            .into();
    let err_ty = compare_exports(&ep, &parse_owned(&stmt_swap_type, &["T"])).unwrap_err();
    assert_eq!(err_ty.kind(), CompareErrorKind::DepTypeMismatch);
    assert_eq!(err_ty.subject().unwrap().as_str(), "D2");

    // Same ground type (`ie:0`), shared parametric value (`ie:5`) with swapped
    // `levelParams` on D2 -> MUST reject `DefValueMismatch(D2)` (expr memo).
    let mut proof_val: Vec<String> = base.iter().map(|s| (*s).to_string()).collect();
    proof_val[21] = r#"{"def":{"name":4,"levelParams":[2,3],"type":0,"value":5,"hints":"opaque","safety":"safe","all":[4]}}"#.into();
    proof_val[22] = r#"{"def":{"name":5,"levelParams":[2,3],"type":0,"value":5,"hints":"opaque","safety":"safe","all":[5]}}"#.into();
    let mut stmt_val = proof_val.clone();
    stmt_val[22] = r#"{"def":{"name":5,"levelParams":[3,2],"type":0,"value":5,"hints":"opaque","safety":"safe","all":[5]}}"#.into();
    stmt_val[23] = r#"{"thm":{"name":6,"levelParams":[],"type":8,"value":1,"all":[6]}}"#.into();
    let err_val = compare_exports(
        &parse_owned(&proof_val, &["T"]),
        &parse_owned(&stmt_val, &["T"]),
    )
    .unwrap_err();
    assert_eq!(err_val.kind(), CompareErrorKind::DefValueMismatch);
    assert_eq!(err_val.subject().unwrap().as_str(), "D2");

    // Dual-target parametric memo reset: `T1.{u,v}` and `T2` share the exact
    // same parametric type `Sort (max (u+1) v)` with no constant dependencies;
    // statement side swaps `T2`'s `levelParams` to `[v, u]` -> MUST reject
    // `TargetTypeMismatch` with `target() == "T2"`.
    let dual_p = parse(
        &[
            r#"{"in":1,"str":{"pre":0,"str":"u"}}"#,
            r#"{"in":2,"str":{"pre":0,"str":"v"}}"#,
            r#"{"in":3,"str":{"pre":0,"str":"T1"}}"#,
            r#"{"in":4,"str":{"pre":0,"str":"T2"}}"#,
            r#"{"il":1,"param":1}"#,
            r#"{"il":2,"param":2}"#,
            r#"{"il":3,"succ":1}"#,
            r#"{"il":4,"max":[3,2]}"#,
            r#"{"ie":0,"sort":0}"#,
            r#"{"ie":1,"sort":4}"#,
            r#"{"thm":{"name":3,"levelParams":[1,2],"type":1,"value":0,"all":[3]}}"#,
            r#"{"thm":{"name":4,"levelParams":[1,2],"type":1,"value":0,"all":[4]}}"#,
        ],
        &["T1", "T2"],
    );
    let dual_s = parse(
        &[
            r#"{"in":1,"str":{"pre":0,"str":"sorryAx"}}"#,
            r#"{"in":2,"str":{"pre":0,"str":"u"}}"#,
            r#"{"in":3,"str":{"pre":0,"str":"v"}}"#,
            r#"{"in":4,"str":{"pre":0,"str":"T1"}}"#,
            r#"{"in":5,"str":{"pre":0,"str":"T2"}}"#,
            r#"{"il":1,"param":2}"#,
            r#"{"il":2,"param":3}"#,
            r#"{"il":3,"succ":1}"#,
            r#"{"il":4,"max":[3,2]}"#,
            r#"{"ie":0,"sort":0}"#,
            r#"{"ie":1,"const":{"name":1,"us":[]}}"#,
            r#"{"ie":2,"sort":4}"#,
            r#"{"axiom":{"name":1,"levelParams":[],"type":0,"isUnsafe":false}}"#,
            r#"{"thm":{"name":4,"levelParams":[2,3],"type":2,"value":1,"all":[4]}}"#,
            r#"{"thm":{"name":5,"levelParams":[3,2],"type":2,"value":1,"all":[5]}}"#,
        ],
        &["T1", "T2"],
    );
    let err_t2 = compare_exports(&dual_p, &dual_s).unwrap_err();
    assert_eq!(err_t2.kind(), CompareErrorKind::TargetTypeMismatch);
    assert_eq!(err_t2.target().unwrap().as_str(), "T2");
    assert_eq!(err_t2.subject().unwrap().as_str(), "T2");
}

#[test]
fn union_find_bounds_duplicate_uninterned_ground_dag_strictly_linearly() {
    // 40-layer binary DAG with FIVE distinct un-interned identical copies per
    // layer on both sides, wired with distinct coprime strides (`(i, i+1 mod 5)`
    // on proof vs `(i, 2i+1 mod 5)` on statement) so naive `(p, s)` pair
    // memoization explores ~630 pairs (> `E_p + E_s` ~ 410) whereas union-find
    // stays strictly linear (`<= E_p + E_s`), for both expr and level DAGs.
    const LAYERS: usize = 40;
    const COPIES: usize = 5;
    let build = |is_stmt: bool| {
        let mut lines = vec![
            r#"{"in":1,"str":{"pre":0,"str":"sorryAx"}}"#.to_string(),
            r#"{"in":2,"str":{"pre":0,"str":"T"}}"#.to_string(),
        ];
        let mut prev_l = Vec::with_capacity(COPIES);
        let mut next_l = 1usize;
        for _ in 0..COPIES {
            lines.push(format!(r#"{{"il":{next_l},"succ":0}}"#));
            prev_l.push(next_l);
            next_l += 1;
        }
        for _ in 0..LAYERS {
            let mut cur_l = Vec::with_capacity(COPIES);
            for i in 0..COPIES {
                let id = next_l;
                next_l += 1;
                let rhs = if !is_stmt {
                    (i + 1) % COPIES
                } else {
                    (2 * i + 1) % COPIES
                };
                lines.push(format!(
                    r#"{{"il":{id},"max":[{},{}]}}"#,
                    prev_l[i], prev_l[rhs]
                ));
                cur_l.push(id);
            }
            prev_l = cur_l;
        }
        let mut prev_e = Vec::with_capacity(COPIES);
        let mut next_e = 0usize;
        for &lid in &prev_l {
            lines.push(format!(r#"{{"ie":{next_e},"sort":{lid}}}"#));
            prev_e.push(next_e);
            next_e += 1;
        }
        for _ in 0..LAYERS {
            let mut cur_e = Vec::with_capacity(COPIES);
            for i in 0..COPIES {
                let id = next_e;
                next_e += 1;
                let rhs = if !is_stmt {
                    (i + 1) % COPIES
                } else {
                    (2 * i + 1) % COPIES
                };
                lines.push(format!(
                    r#"{{"ie":{id},"app":{{"fn":{},"arg":{}}}}}"#,
                    prev_e[i], prev_e[rhs]
                ));
                cur_e.push(id);
            }
            prev_e = cur_e;
        }
        let sorry_e = next_e;
        lines.push(format!(
            r#"{{"ie":{sorry_e},"const":{{"name":1,"us":[]}}}}"#
        ));
        lines.push(r#"{"axiom":{"name":1,"levelParams":[],"type":0,"isUnsafe":false}}"#.into());
        let val = if is_stmt { sorry_e } else { 0 };
        lines.push(format!(
            r#"{{"thm":{{"name":2,"levelParams":[],"type":{},"value":{val},"all":[2]}}}}"#,
            prev_e[0]
        ));
        parse_owned(&lines, &["T"])
    };
    let proof = build(false);
    let stmt = build(true);
    let cmp = compare_exports(&proof, &stmt).expect("duplicate-copy DAG must match");
    assert!(
        cmp.expr_comparison_steps() <= proof.expr_count() + stmt.expr_count(),
        "expr steps {} exceeded linear bound {}",
        cmp.expr_comparison_steps(),
        proof.expr_count() + stmt.expr_count()
    );
    assert!(
        cmp.level_comparison_steps() <= proof.level_count() + stmt.level_count(),
        "level steps {} exceeded linear bound {}",
        cmp.level_comparison_steps(),
        proof.level_count() + stmt.level_count()
    );

    // Multi-declaration shared ground DAG: 40 distinct declarations share the
    // exact same 30-layer ground DAG on both sides. Ground union-find MUST be
    // preserved across declarations so total steps stay strictly linear in
    // `proof.expr_count() + stmt.expr_count()` rather than scaling with `40 * 30`.
    let build_multi_decl = |is_stmt: bool| {
        const DECLS: usize = 40;
        const DEPTH: usize = 30;
        let mut ls = vec![
            r#"{"in":1,"str":{"pre":0,"str":"sorryAx"}}"#.to_string(),
            r#"{"in":2,"str":{"pre":0,"str":"T"}}"#.to_string(),
        ];
        for i in 0..DECLS {
            ls.push(format!(
                r#"{{"in":{},"str":{{"pre":0,"str":"D{i:02}"}}}}"#,
                i + 3
            ));
        }
        ls.push(r#"{"ie":0,"sort":0}"#.into());
        ls.push(r#"{"ie":1,"const":{"name":1,"us":[]}}"#.into());
        let mut prev = 0usize;
        let mut next_e = 2usize;
        for _ in 0..DEPTH {
            let cur = next_e;
            next_e += 1;
            ls.push(format!(
                r#"{{"ie":{cur},"app":{{"fn":{prev},"arg":{prev}}}}}"#
            ));
            prev = cur;
        }
        let dag_root = prev;
        let mut acc_ty = 0usize;
        for i in 0..DECLS {
            let c_expr = next_e;
            next_e += 1;
            ls.push(format!(
                r#"{{"ie":{c_expr},"const":{{"name":{},"us":[]}}}}"#,
                i + 3
            ));
            let app_e = next_e;
            next_e += 1;
            ls.push(format!(
                r#"{{"ie":{app_e},"app":{{"fn":{acc_ty},"arg":{c_expr}}}}}"#
            ));
            acc_ty = app_e;
        }
        ls.push(r#"{"axiom":{"name":1,"levelParams":[],"type":0,"isUnsafe":false}}"#.into());
        for i in 0..DECLS {
            ls.push(format!(
                r#"{{"def":{{"name":{},"levelParams":[],"type":{dag_root},"value":{dag_root},"hints":"opaque","safety":"safe","all":[{}]}}}}"#,
                i + 3,
                i + 3
            ));
        }
        let val = if is_stmt { 1 } else { 0 };
        ls.push(format!(
            r#"{{"thm":{{"name":2,"levelParams":[],"type":{acc_ty},"value":{val},"all":[2]}}}}"#
        ));
        parse_owned(&ls, &["T"])
    };
    let mp = build_multi_decl(false);
    let ms = build_multi_decl(true);
    let mcmp = compare_exports(&mp, &ms).expect("multi-decl ground DAG match");
    assert!(
        mcmp.expr_comparison_steps() <= mp.expr_count() + ms.expr_count(),
        "multi-decl expr steps {} exceeded linear bound {}",
        mcmp.expr_comparison_steps(),
        mp.expr_count() + ms.expr_count()
    );
}

#[test]
fn fail_fast_on_mismatch_discards_union_find_and_rejects_nested_height_mismatch() {
    // Target `T1` proves `S(T0) == S(T0)` (putting `p2 = S(T0)` and `s1 = S(T0)`
    // in the same ground UF class); target `T2` then compares `S(S(T0))` vs
    // `S(T0)` -- MUST reject `T2` (soundness of union-find on unequal heights).
    // Target `T3` follows `T2` and is valid, verifying fail-fast stops at `T2`.
    let proof = parse(
        &[
            r#"{"in":1,"str":{"pre":0,"str":"f"}}"#,
            r#"{"in":2,"str":{"pre":0,"str":"T1"}}"#,
            r#"{"in":3,"str":{"pre":0,"str":"T2"}}"#,
            r#"{"in":4,"str":{"pre":0,"str":"T3"}}"#,
            r#"{"ie":0,"sort":0}"#,
            r#"{"ie":1,"const":{"name":1,"us":[]}}"#,
            r#"{"ie":2,"app":{"fn":1,"arg":0}}"#,
            r#"{"ie":3,"app":{"fn":1,"arg":2}}"#,
            r#"{"axiom":{"name":1,"levelParams":[],"type":0,"isUnsafe":false}}"#,
            r#"{"thm":{"name":2,"levelParams":[],"type":2,"value":0,"all":[2]}}"#,
            r#"{"thm":{"name":3,"levelParams":[],"type":3,"value":0,"all":[3]}}"#,
            r#"{"thm":{"name":4,"levelParams":[],"type":0,"value":0,"all":[4]}}"#,
        ],
        &["T1", "T2", "T3"],
    );
    let stmt = parse(
        &[
            r#"{"in":1,"str":{"pre":0,"str":"sorryAx"}}"#,
            r#"{"in":2,"str":{"pre":0,"str":"f"}}"#,
            r#"{"in":3,"str":{"pre":0,"str":"T1"}}"#,
            r#"{"in":4,"str":{"pre":0,"str":"T2"}}"#,
            r#"{"in":5,"str":{"pre":0,"str":"T3"}}"#,
            r#"{"ie":0,"sort":0}"#,
            r#"{"ie":1,"const":{"name":1,"us":[]}}"#,
            r#"{"ie":2,"const":{"name":2,"us":[]}}"#,
            r#"{"ie":3,"app":{"fn":2,"arg":0}}"#,
            r#"{"axiom":{"name":1,"levelParams":[],"type":0,"isUnsafe":false}}"#,
            r#"{"axiom":{"name":2,"levelParams":[],"type":0,"isUnsafe":false}}"#,
            r#"{"thm":{"name":3,"levelParams":[],"type":3,"value":1,"all":[3]}}"#,
            r#"{"thm":{"name":4,"levelParams":[],"type":3,"value":1,"all":[4]}}"#,
            r#"{"thm":{"name":5,"levelParams":[],"type":0,"value":1,"all":[5]}}"#,
        ],
        &["T1", "T2", "T3"],
    );
    let err = compare_exports(&proof, &stmt).unwrap_err();
    assert_eq!(err.kind(), CompareErrorKind::TargetTypeMismatch);
    assert_eq!(err.subject().unwrap().as_str(), "T2");
    // Reversed order `[T2, T3]` still fails fast at `T2`; `[T1, T3]` matches cleanly.
    assert_eq!(
        compare_export_targets(&proof, &stmt, &["T2", "T3"])
            .unwrap_err()
            .subject()
            .unwrap()
            .as_str(),
        "T2"
    );
    let ok = compare_export_targets(&proof, &stmt, &["T1", "T3"]).expect("selected match");
    assert_eq!(ok.scope(), ComparisonScope::SelectedTargets);
    assert_eq!(ok.targets().len(), 2);
}

#[test]
fn cross_export_names_and_literals_compared_structurally() {
    // 1. `Name.str("1")` vs `Name.num(1)` MUST reject (`TargetTypeMismatch`).
    let p_str1 = parse(
        &[
            r#"{"in":1,"str":{"pre":0,"str":"1"}}"#,
            r#"{"in":2,"str":{"pre":0,"str":"T"}}"#,
            r#"{"ie":0,"sort":0}"#,
            r#"{"ie":1,"const":{"name":1,"us":[]}}"#,
            r#"{"axiom":{"name":1,"levelParams":[],"type":0,"isUnsafe":false}}"#,
            r#"{"thm":{"name":2,"levelParams":[],"type":1,"value":0,"all":[2]}}"#,
        ],
        &["T"],
    );
    let s_num1 = parse(
        &[
            r#"{"in":1,"str":{"pre":0,"str":"sorryAx"}}"#,
            r#"{"in":2,"num":{"pre":0,"i":1}}"#,
            r#"{"in":3,"str":{"pre":0,"str":"T"}}"#,
            r#"{"ie":0,"sort":0}"#,
            r#"{"ie":1,"const":{"name":1,"us":[]}}"#,
            r#"{"ie":2,"const":{"name":2,"us":[]}}"#,
            r#"{"axiom":{"name":1,"levelParams":[],"type":0,"isUnsafe":false}}"#,
            r#"{"axiom":{"name":2,"levelParams":[],"type":0,"isUnsafe":false}}"#,
            r#"{"thm":{"name":3,"levelParams":[],"type":2,"value":1,"all":[3]}}"#,
        ],
        &["T"],
    );
    assert_eq!(
        compare_exports(&p_str1, &s_num1).unwrap_err().kind(),
        CompareErrorKind::TargetTypeMismatch
    );

    // 2. `Name.str("a.b")` vs `Name.str("a").str("b")` MUST reject.
    let p_dot = parse(
        &[
            r#"{"in":1,"str":{"pre":0,"str":"a.b"}}"#,
            r#"{"in":2,"str":{"pre":0,"str":"T"}}"#,
            r#"{"ie":0,"sort":0}"#,
            r#"{"ie":1,"const":{"name":1,"us":[]}}"#,
            r#"{"axiom":{"name":1,"levelParams":[],"type":0,"isUnsafe":false}}"#,
            r#"{"thm":{"name":2,"levelParams":[],"type":1,"value":0,"all":[2]}}"#,
        ],
        &["T"],
    );
    let s_hier = parse(
        &[
            r#"{"in":1,"str":{"pre":0,"str":"sorryAx"}}"#,
            r#"{"in":2,"str":{"pre":0,"str":"a"}}"#,
            r#"{"in":3,"str":{"pre":2,"str":"b"}}"#,
            r#"{"in":4,"str":{"pre":0,"str":"T"}}"#,
            r#"{"ie":0,"sort":0}"#,
            r#"{"ie":1,"const":{"name":1,"us":[]}}"#,
            r#"{"ie":2,"const":{"name":3,"us":[]}}"#,
            r#"{"axiom":{"name":1,"levelParams":[],"type":0,"isUnsafe":false}}"#,
            r#"{"axiom":{"name":3,"levelParams":[],"type":0,"isUnsafe":false}}"#,
            r#"{"thm":{"name":4,"levelParams":[],"type":2,"value":1,"all":[4]}}"#,
        ],
        &["T"],
    );
    assert_eq!(
        compare_exports(&p_dot, &s_hier).unwrap_err().kind(),
        CompareErrorKind::TargetTypeMismatch
    );

    // 3. Literals compared by content, NOT LitId (swapped literal allocation
    // order matches; same LitId index with different value rejects).
    let make_lit = |is_stmt: bool, swap_alloc: bool, diff_val: bool| {
        let mut ls = vec![
            r#"{"in":1,"str":{"pre":0,"str":"sorryAx"}}"#.into(),
            r#"{"in":2,"str":{"pre":0,"str":"Nat"}}"#.into(),
            r#"{"in":3,"str":{"pre":0,"str":"Char"}}"#.into(),
            r#"{"in":4,"str":{"pre":3,"str":"ofNat"}}"#.into(),
            r#"{"in":5,"str":{"pre":0,"str":"String"}}"#.into(),
            r#"{"in":6,"str":{"pre":5,"str":"ofList"}}"#.into(),
            r#"{"in":7,"str":{"pre":0,"str":"T"}}"#.into(),
            r#"{"ie":0,"sort":0}"#.into(),
            r#"{"ie":1,"const":{"name":1,"us":[]}}"#.into(),
        ];
        if swap_alloc {
            ls.push(r#"{"ie":2,"natVal":"999"}"#.into());
            ls.push(r#"{"ie":3,"strVal":"dummy"}"#.into());
            ls.push(format!(
                r#"{{"ie":4,"natVal":"{}"}}"#,
                if diff_val { "43" } else { "42" }
            ));
            ls.push(r#"{"ie":5,"strVal":"hi"}"#.into());
            ls.push(r#"{"ie":6,"app":{"fn":4,"arg":5}}"#.into());
        } else {
            ls.push(format!(
                r#"{{"ie":2,"natVal":"{}"}}"#,
                if diff_val { "43" } else { "42" }
            ));
            ls.push(r#"{"ie":3,"strVal":"hi"}"#.into());
            ls.push(r#"{"ie":6,"app":{"fn":2,"arg":3}}"#.into());
            // Keep sequential expr ids 0..=4 by using ie:4 instead of 6:
            ls.pop();
            ls.push(r#"{"ie":4,"app":{"fn":2,"arg":3}}"#.into());
        }
        let ty = if swap_alloc { 6 } else { 4 };
        let val = if is_stmt { 1 } else { 0 };
        ls.extend([
            r#"{"axiom":{"name":1,"levelParams":[],"type":0,"isUnsafe":false}}"#.into(),
            r#"{"axiom":{"name":2,"levelParams":[],"type":0,"isUnsafe":false}}"#.into(),
            r#"{"axiom":{"name":4,"levelParams":[],"type":0,"isUnsafe":false}}"#.into(),
            r#"{"axiom":{"name":6,"levelParams":[],"type":0,"isUnsafe":false}}"#.into(),
            format!(
                r#"{{"thm":{{"name":7,"levelParams":[],"type":{ty},"value":{val},"all":[7]}}}}"#
            ),
        ]);
        parse_owned(&ls, &["T"])
    };
    let p_lit = make_lit(false, false, false);
    let s_lit_reordered = make_lit(true, true, false);
    assert!(compare_exports(&p_lit, &s_lit_reordered).is_ok());
    let s_lit_diff = make_lit(true, false, true);
    assert_eq!(
        compare_exports(&p_lit, &s_lit_diff).unwrap_err().kind(),
        CompareErrorKind::TargetTypeMismatch
    );
}

#[test]
fn target_list_and_hole_validation_and_level_param_checks() {
    let valid_p = parse(
        &[
            r#"{"in":1,"str":{"pre":0,"str":"A"}}"#,
            r#"{"in":2,"str":{"pre":0,"str":"B"}}"#,
            r#"{"ie":0,"sort":0}"#,
            r#"{"thm":{"name":1,"levelParams":[],"type":0,"value":0,"all":[1]}}"#,
            r#"{"thm":{"name":2,"levelParams":[],"type":0,"value":0,"all":[2]}}"#,
        ],
        &["A", "B"],
    );
    let valid_s = parse(
        &[
            r#"{"in":1,"str":{"pre":0,"str":"sorryAx"}}"#,
            r#"{"in":2,"str":{"pre":0,"str":"A"}}"#,
            r#"{"in":3,"str":{"pre":0,"str":"B"}}"#,
            r#"{"ie":0,"sort":0}"#,
            r#"{"ie":1,"const":{"name":1,"us":[]}}"#,
            r#"{"axiom":{"name":1,"levelParams":[],"type":0,"isUnsafe":false}}"#,
            r#"{"thm":{"name":2,"levelParams":[],"type":0,"value":1,"all":[2]}}"#,
            r#"{"thm":{"name":3,"levelParams":[],"type":0,"value":1,"all":[3]}}"#,
        ],
        &["A", "B"],
    );

    // EmptyTargets: `parse_export_stream` rejects empty target lists up front,
    // and `compare_export_targets` fails closed on `&[]`.
    let empty_bytes = build_export_bytes(&[r#"{"ie":0,"sort":0}"#]);
    assert_eq!(
        parse_export_stream(&mut Cursor::new(&empty_bytes), &[], ExportLimits::default())
            .unwrap_err()
            .kind(),
        ExportErrorKind::EmptyTargets
    );
    assert_eq!(
        compare_export_targets(&valid_p, &valid_s, &[])
            .unwrap_err()
            .kind(),
        CompareErrorKind::EmptyTargets
    );
    let err_empty = compare_export_targets(&valid_p, &valid_s, &[]).unwrap_err();
    assert_eq!(err_empty.kind(), CompareErrorKind::EmptyTargets);
    assert!(err_empty.target().is_none());

    let err_inv = compare_export_targets(&valid_p, &valid_s, &["a\u{0007}b"]).unwrap_err();
    assert_eq!(err_inv.kind(), CompareErrorKind::InvalidTarget);
    assert!(err_inv.target().is_none());
    assert!(
        err_inv
            .message()
            .chars()
            .all(|c| !is_display_unsafe_char(c))
    );

    let err_dup = compare_export_targets(&valid_p, &valid_s, &["A", "A"]).unwrap_err();
    assert_eq!(err_dup.kind(), CompareErrorKind::DuplicateTarget);
    assert!(err_dup.target().is_none());

    let err_miss_single = compare_export_targets(&valid_p, &valid_s, &["Missing"]).unwrap_err();
    assert_eq!(err_miss_single.kind(), CompareErrorKind::MissingTarget);
    assert_eq!(err_miss_single.subject().unwrap().as_str(), "Missing");
    assert_eq!(err_miss_single.target().unwrap().as_str(), "Missing");

    // Dotted missing target must split components (`Foo.bar`, NOT `\u{00AB}Foo.bar\u{00BB}`),
    // and decimal segments matching `u64` must render as `NameComponent::Num`
    // identically whether missing on both sides, missing only on statement side,
    // or duplicated.
    let err_miss_dotted = compare_export_targets(&valid_p, &valid_s, &["Foo.bar"]).unwrap_err();
    assert_eq!(err_miss_dotted.kind(), CompareErrorKind::MissingTarget);
    assert_eq!(err_miss_dotted.subject().unwrap().as_str(), "Foo.bar");
    assert_eq!(err_miss_dotted.target().unwrap().as_str(), "Foo.bar");

    let err_miss_num_both = compare_export_targets(&valid_p, &valid_s, &["Foo.1"]).unwrap_err();
    assert_eq!(err_miss_num_both.kind(), CompareErrorKind::MissingTarget);
    assert_eq!(err_miss_num_both.subject().unwrap().as_str(), "Foo.1");
    assert_eq!(err_miss_num_both.target().unwrap().as_str(), "Foo.1");

    let proof_with_foo1 = parse(
        &[
            r#"{"in":1,"str":{"pre":0,"str":"Foo"}}"#,
            r#"{"in":2,"num":{"pre":1,"i":1}}"#,
            r#"{"in":3,"str":{"pre":0,"str":"x"}}"#,
            r#"{"ie":0,"sort":0}"#,
            r#"{"thm":{"name":2,"levelParams":[],"type":0,"value":0,"all":[2]}}"#,
        ],
        &["Foo.1"],
    );
    let err_miss_num_stmt =
        compare_export_targets(&proof_with_foo1, &valid_s, &["Foo.1"]).unwrap_err();
    assert_eq!(err_miss_num_stmt.kind(), CompareErrorKind::MissingTarget);
    assert_eq!(err_miss_num_stmt.target(), err_miss_num_both.target());
    assert_eq!(err_miss_num_stmt.subject(), err_miss_num_both.subject());

    let err_dup_num = compare_export_targets(&valid_p, &valid_s, &["Foo.1", "Foo.1"]).unwrap_err();
    assert_eq!(err_dup_num.kind(), CompareErrorKind::DuplicateTarget);
    assert!(err_dup_num.message().contains("Foo.1"));
    assert!(!err_dup_num.message().contains('\u{00AB}'));

    let err_big_num =
        compare_export_targets(&valid_p, &valid_s, &["Foo.999999999999999999999999"]).unwrap_err();
    assert_eq!(err_big_num.kind(), CompareErrorKind::MissingTarget);
    assert_eq!(
        err_big_num.subject().unwrap().as_str(),
        "Foo.\u{00AB}999999999999999999999999\u{00BB}"
    );

    let stmt_only_a = parse(
        &[
            r#"{"in":1,"str":{"pre":0,"str":"sorryAx"}}"#,
            r#"{"in":2,"str":{"pre":0,"str":"A"}}"#,
            r#"{"in":3,"str":{"pre":0,"str":"x"}}"#,
            r#"{"ie":0,"sort":0}"#,
            r#"{"ie":1,"const":{"name":1,"us":[]}}"#,
            r#"{"axiom":{"name":1,"levelParams":[],"type":0,"isUnsafe":false}}"#,
            r#"{"thm":{"name":2,"levelParams":[],"type":0,"value":1,"all":[2]}}"#,
        ],
        &["A"],
    );
    // Name present in name table (`x`) but undeclared on proof side and on statement side.
    let err_undecl_p = compare_export_targets(&proof_with_foo1, &stmt_only_a, &["x"]).unwrap_err();
    assert_eq!(err_undecl_p.kind(), CompareErrorKind::MissingTarget);
    assert_eq!(err_undecl_p.target().unwrap().as_str(), "x");
    assert_eq!(err_undecl_p.subject().unwrap().as_str(), "x");
    let proof_decl_x = parse(
        &[
            r#"{"in":1,"str":{"pre":0,"str":"x"}}"#,
            r#"{"ie":0,"sort":0}"#,
            r#"{"thm":{"name":1,"levelParams":[],"type":0,"value":0,"all":[1]}}"#,
        ],
        &["x"],
    );
    let err_undecl_s = compare_export_targets(&proof_decl_x, &stmt_only_a, &["x"]).unwrap_err();
    assert_eq!(err_undecl_s.kind(), CompareErrorKind::MissingTarget);
    assert_eq!(err_undecl_s.target().unwrap().as_str(), "x");
    assert_eq!(err_undecl_s.subject().unwrap().as_str(), "x");
    let err_miss_stmt = compare_export_targets(&valid_p, &stmt_only_a, &["B"]).unwrap_err();
    assert_eq!(err_miss_stmt.kind(), CompareErrorKind::MissingTarget);
    assert_eq!(err_miss_stmt.target().unwrap().as_str(), "B");
    let err_list = compare_exports(&valid_p, &stmt_only_a).unwrap_err();
    assert_eq!(err_list.kind(), CompareErrorKind::TargetListMismatch);
    assert!(err_list.target().is_none());

    // TargetListMismatch: swapped order `[B, A]` vs `[A, B]` and length mismatch.
    let swapped_s = parse(
        &[
            r#"{"in":1,"str":{"pre":0,"str":"sorryAx"}}"#,
            r#"{"in":2,"str":{"pre":0,"str":"A"}}"#,
            r#"{"in":3,"str":{"pre":0,"str":"B"}}"#,
            r#"{"ie":0,"sort":0}"#,
            r#"{"ie":1,"const":{"name":1,"us":[]}}"#,
            r#"{"axiom":{"name":1,"levelParams":[],"type":0,"isUnsafe":false}}"#,
            r#"{"thm":{"name":2,"levelParams":[],"type":0,"value":1,"all":[2]}}"#,
            r#"{"thm":{"name":3,"levelParams":[],"type":0,"value":1,"all":[3]}}"#,
        ],
        &["B", "A"],
    );
    assert_eq!(
        compare_exports(&valid_p, &swapped_s).unwrap_err().kind(),
        CompareErrorKind::TargetListMismatch
    );

    // TargetKindMismatch (proof is axiom; stmt is def).
    let ax_p = parse(
        &[
            r#"{"in":1,"str":{"pre":0,"str":"A"}}"#,
            r#"{"ie":0,"sort":0}"#,
            r#"{"axiom":{"name":1,"levelParams":[],"type":0,"isUnsafe":false}}"#,
        ],
        &["A"],
    );
    let one_s = parse(
        &[
            r#"{"in":1,"str":{"pre":0,"str":"sorryAx"}}"#,
            r#"{"in":2,"str":{"pre":0,"str":"A"}}"#,
            r#"{"ie":0,"sort":0}"#,
            r#"{"ie":1,"const":{"name":1,"us":[]}}"#,
            r#"{"axiom":{"name":1,"levelParams":[],"type":0,"isUnsafe":false}}"#,
            r#"{"thm":{"name":2,"levelParams":[],"type":0,"value":1,"all":[2]}}"#,
        ],
        &["A"],
    );
    assert_eq!(
        compare_exports(&ax_p, &one_s).unwrap_err().kind(),
        CompareErrorKind::TargetKindMismatch
    );
    let def_s = parse(
        &[
            r#"{"in":1,"str":{"pre":0,"str":"sorryAx"}}"#,
            r#"{"in":2,"str":{"pre":0,"str":"A"}}"#,
            r#"{"ie":0,"sort":0}"#,
            r#"{"ie":1,"const":{"name":1,"us":[]}}"#,
            r#"{"axiom":{"name":1,"levelParams":[],"type":0,"isUnsafe":false}}"#,
            r#"{"def":{"name":2,"levelParams":[],"type":0,"value":1,"hints":"opaque","safety":"safe","all":[2]}}"#,
        ],
        &["A"],
    );
    assert_eq!(
        compare_exports(&one_p_base(), &def_s).unwrap_err().kind(),
        CompareErrorKind::TargetKindMismatch
    );

    // StatementNotAHole: (a) no sorryAx, (b) indirect sorryAx via helper def,
    // (c) sorryAx only in `ty` and NOT in `value`.
    let one_p = parse(
        &[
            r#"{"in":1,"str":{"pre":0,"str":"sorryAx"}}"#,
            r#"{"in":2,"str":{"pre":0,"str":"A"}}"#,
            r#"{"ie":0,"sort":0}"#,
            r#"{"ie":1,"const":{"name":1,"us":[]}}"#,
            r#"{"axiom":{"name":1,"levelParams":[],"type":0,"isUnsafe":false}}"#,
            r#"{"thm":{"name":2,"levelParams":[],"type":0,"value":0,"all":[2]}}"#,
        ],
        &["A"],
    );
    let stmt_indirect = parse(
        &[
            r#"{"in":1,"str":{"pre":0,"str":"sorryAx"}}"#,
            r#"{"in":2,"str":{"pre":0,"str":"h"}}"#,
            r#"{"in":3,"str":{"pre":0,"str":"A"}}"#,
            r#"{"ie":0,"sort":0}"#,
            r#"{"ie":1,"const":{"name":1,"us":[]}}"#,
            r#"{"ie":2,"const":{"name":2,"us":[]}}"#,
            r#"{"axiom":{"name":1,"levelParams":[],"type":0,"isUnsafe":false}}"#,
            r#"{"def":{"name":2,"levelParams":[],"type":0,"value":1,"hints":"opaque","safety":"safe","all":[2]}}"#,
            r#"{"thm":{"name":3,"levelParams":[],"type":0,"value":2,"all":[3]}}"#,
        ],
        &["A"],
    );
    assert_eq!(
        compare_exports(&one_p, &stmt_indirect).unwrap_err().kind(),
        CompareErrorKind::StatementNotAHole
    );
    let stmt_only_in_ty = parse(
        &[
            r#"{"in":1,"str":{"pre":0,"str":"sorryAx"}}"#,
            r#"{"in":2,"str":{"pre":0,"str":"A"}}"#,
            r#"{"ie":0,"sort":0}"#,
            r#"{"ie":1,"const":{"name":1,"us":[]}}"#,
            r#"{"axiom":{"name":1,"levelParams":[],"type":0,"isUnsafe":false}}"#,
            r#"{"thm":{"name":2,"levelParams":[],"type":1,"value":0,"all":[2]}}"#,
        ],
        &["A"],
    );
    assert_eq!(
        compare_exports(&one_p, &stmt_only_in_ty)
            .unwrap_err()
            .kind(),
        CompareErrorKind::StatementNotAHole
    );

    // DuplicateLevelParam & UndeclaredLevelParam on targets and on closure deps.
    let dup_lp = parse(
        &[
            r#"{"in":1,"str":{"pre":0,"str":"u"}}"#,
            r#"{"in":2,"str":{"pre":0,"str":"A"}}"#,
            r#"{"ie":0,"sort":0}"#,
            r#"{"thm":{"name":2,"levelParams":[1,1],"type":0,"value":0,"all":[2]}}"#,
        ],
        &["A"],
    );
    assert_eq!(
        compare_exports(&dup_lp, &one_s).unwrap_err().kind(),
        CompareErrorKind::DuplicateLevelParam
    );
    let und_lp = parse(
        &[
            r#"{"in":1,"str":{"pre":0,"str":"u"}}"#,
            r#"{"in":2,"str":{"pre":0,"str":"A"}}"#,
            r#"{"il":1,"param":1}"#,
            r#"{"ie":0,"sort":1}"#,
            r#"{"thm":{"name":2,"levelParams":[],"type":0,"value":0,"all":[2]}}"#,
        ],
        &["A"],
    );
    assert_eq!(
        compare_exports(&und_lp, &one_s).unwrap_err().kind(),
        CompareErrorKind::UndeclaredLevelParam
    );
    // Undeclared level param inside a closure dependency `D`:
    let dep_und_p = parse(
        &[
            r#"{"in":1,"str":{"pre":0,"str":"u"}}"#,
            r#"{"in":2,"str":{"pre":0,"str":"D"}}"#,
            r#"{"in":3,"str":{"pre":0,"str":"A"}}"#,
            r#"{"il":1,"param":1}"#,
            r#"{"ie":0,"sort":0}"#,
            r#"{"ie":1,"sort":1}"#,
            r#"{"ie":2,"const":{"name":2,"us":[]}}"#,
            r#"{"def":{"name":2,"levelParams":[],"type":0,"value":1,"hints":"opaque","safety":"safe","all":[2]}}"#,
            r#"{"thm":{"name":3,"levelParams":[],"type":2,"value":0,"all":[3]}}"#,
        ],
        &["A"],
    );
    let dep_und_s = parse(
        &[
            r#"{"in":1,"str":{"pre":0,"str":"sorryAx"}}"#,
            r#"{"in":2,"str":{"pre":0,"str":"D"}}"#,
            r#"{"in":3,"str":{"pre":0,"str":"A"}}"#,
            r#"{"ie":0,"sort":0}"#,
            r#"{"ie":1,"const":{"name":1,"us":[]}}"#,
            r#"{"ie":2,"const":{"name":2,"us":[]}}"#,
            r#"{"axiom":{"name":1,"levelParams":[],"type":0,"isUnsafe":false}}"#,
            r#"{"def":{"name":2,"levelParams":[],"type":0,"value":0,"hints":"opaque","safety":"safe","all":[2]}}"#,
            r#"{"thm":{"name":3,"levelParams":[],"type":2,"value":1,"all":[3]}}"#,
        ],
        &["A"],
    );
    let err_dep_und = compare_exports(&dep_und_p, &dep_und_s).unwrap_err();
    assert_eq!(err_dep_und.kind(), CompareErrorKind::UndeclaredLevelParam);
    assert!(err_dep_und.message().starts_with("proof: "));

    // Closure-only declarations (`only_proof` and `only_stmt`) reached via
    // differing `def` values MUST still validate their `levelParams` before
    // `DefValueMismatch`.
    let only_p_bad = parse(
        &[
            r#"{"in":1,"str":{"pre":0,"str":"u"}}"#,
            r#"{"in":2,"str":{"pre":0,"str":"D"}}"#,
            r#"{"in":3,"str":{"pre":0,"str":"OnlyP"}}"#,
            r#"{"in":4,"str":{"pre":0,"str":"A"}}"#,
            r#"{"il":1,"param":1}"#,
            r#"{"ie":0,"sort":0}"#,
            r#"{"ie":1,"sort":1}"#,
            r#"{"ie":2,"const":{"name":2,"us":[]}}"#,
            r#"{"ie":3,"const":{"name":3,"us":[]}}"#,
            r#"{"axiom":{"name":3,"levelParams":[],"type":1,"isUnsafe":false}}"#,
            r#"{"def":{"name":2,"levelParams":[],"type":0,"value":3,"hints":"opaque","safety":"safe","all":[2]}}"#,
            r#"{"thm":{"name":4,"levelParams":[],"type":2,"value":0,"all":[4]}}"#,
        ],
        &["A"],
    );
    let err_only_p = compare_exports(&only_p_bad, &dep_und_s).unwrap_err();
    assert_eq!(err_only_p.kind(), CompareErrorKind::UndeclaredLevelParam);
    assert_eq!(err_only_p.subject().unwrap().as_str(), "OnlyP");
    assert!(err_only_p.message().starts_with("proof: "));

    let clean_p_for_only_s = parse(
        &[
            r#"{"in":1,"str":{"pre":0,"str":"D"}}"#,
            r#"{"in":2,"str":{"pre":0,"str":"A"}}"#,
            r#"{"ie":0,"sort":0}"#,
            r#"{"ie":1,"const":{"name":1,"us":[]}}"#,
            r#"{"def":{"name":1,"levelParams":[],"type":0,"value":0,"hints":"opaque","safety":"safe","all":[1]}}"#,
            r#"{"thm":{"name":2,"levelParams":[],"type":1,"value":0,"all":[2]}}"#,
        ],
        &["A"],
    );
    let only_s_bad = parse(
        &[
            r#"{"in":1,"str":{"pre":0,"str":"sorryAx"}}"#,
            r#"{"in":2,"str":{"pre":0,"str":"u"}}"#,
            r#"{"in":3,"str":{"pre":0,"str":"D"}}"#,
            r#"{"in":4,"str":{"pre":0,"str":"OnlyS"}}"#,
            r#"{"in":5,"str":{"pre":0,"str":"A"}}"#,
            r#"{"il":1,"param":2}"#,
            r#"{"ie":0,"sort":0}"#,
            r#"{"ie":1,"const":{"name":1,"us":[]}}"#,
            r#"{"ie":2,"sort":1}"#,
            r#"{"ie":3,"const":{"name":3,"us":[]}}"#,
            r#"{"ie":4,"const":{"name":4,"us":[]}}"#,
            r#"{"axiom":{"name":1,"levelParams":[],"type":0,"isUnsafe":false}}"#,
            r#"{"axiom":{"name":4,"levelParams":[],"type":2,"isUnsafe":false}}"#,
            r#"{"def":{"name":3,"levelParams":[],"type":0,"value":4,"hints":"opaque","safety":"safe","all":[3]}}"#,
            r#"{"thm":{"name":5,"levelParams":[],"type":3,"value":1,"all":[5]}}"#,
        ],
        &["A"],
    );
    let err_only_s = compare_exports(&clean_p_for_only_s, &only_s_bad).unwrap_err();
    assert_eq!(err_only_s.kind(), CompareErrorKind::UndeclaredLevelParam);
    assert_eq!(err_only_s.subject().unwrap().as_str(), "OnlyS");
    assert!(err_only_s.message().starts_with("statement: "));

    // TargetLevelParamsMismatch:
    let lp1_p = parse(
        &[
            r#"{"in":1,"str":{"pre":0,"str":"u"}}"#,
            r#"{"in":2,"str":{"pre":0,"str":"A"}}"#,
            r#"{"ie":0,"sort":0}"#,
            r#"{"thm":{"name":2,"levelParams":[1],"type":0,"value":0,"all":[2]}}"#,
        ],
        &["A"],
    );
    assert_eq!(
        compare_exports(&lp1_p, &one_s).unwrap_err().kind(),
        CompareErrorKind::TargetLevelParamsMismatch
    );
}

#[test]
fn shared_dependency_comparison_rules_and_ordering() {
    // Target `T` references `D` (def), `O` (opaque), `Q` (quot), `I` (inductive),
    // and `AuxThm` (thm, type-only so differing proof values still match).
    let base = [
        r#"{"in":1,"str":{"pre":0,"str":"sorryAx"}}"#,
        r#"{"in":2,"str":{"pre":0,"str":"u"}}"#,
        r#"{"in":3,"str":{"pre":0,"str":"D"}}"#,
        r#"{"in":4,"str":{"pre":0,"str":"O"}}"#,
        r#"{"in":5,"str":{"pre":0,"str":"Q"}}"#,
        r#"{"in":6,"str":{"pre":0,"str":"AuxThm"}}"#,
        r#"{"in":7,"str":{"pre":0,"str":"I"}}"#,
        r#"{"in":8,"str":{"pre":7,"str":"c"}}"#,
        r#"{"in":9,"str":{"pre":7,"str":"rec"}}"#,
        r#"{"in":10,"str":{"pre":0,"str":"T"}}"#,
        r#"{"in":11,"str":{"pre":0,"str":"Extra"}}"#,
        r#"{"il":1,"param":2}"#,
        r#"{"ie":0,"sort":0}"#,
        r#"{"ie":1,"sort":1}"#,
        r#"{"ie":2,"const":{"name":1,"us":[]}}"#,
        r#"{"ie":3,"const":{"name":3,"us":[0]}}"#,
        r#"{"ie":4,"const":{"name":4,"us":[]}}"#,
        r#"{"ie":5,"const":{"name":5,"us":[]}}"#,
        r#"{"ie":6,"const":{"name":6,"us":[]}}"#,
        r#"{"ie":7,"const":{"name":7,"us":[]}}"#,
        r#"{"ie":8,"app":{"fn":3,"arg":4}}"#,
        r#"{"ie":9,"app":{"fn":5,"arg":6}}"#,
        r#"{"ie":10,"app":{"fn":8,"arg":9}}"#,
        r#"{"ie":11,"app":{"fn":10,"arg":7}}"#,
        r#"{"ie":12,"const":{"name":11,"us":[]}}"#,
        r#"{"axiom":{"name":1,"levelParams":[],"type":0,"isUnsafe":false}}"#,
        r#"{"axiom":{"name":11,"levelParams":[],"type":0,"isUnsafe":false}}"#,
        r#"{"def":{"name":3,"levelParams":[2],"type":1,"value":0,"hints":{"regular":2},"safety":"safe","all":[3]}}"#,
        r#"{"opaque":{"name":4,"levelParams":[],"type":0,"value":0,"all":[4],"isUnsafe":false}}"#,
        r#"{"quot":{"name":5,"levelParams":[],"type":0,"kind":"type"}}"#,
        r#"{"thm":{"name":6,"levelParams":[],"type":0,"value":0,"all":[6]}}"#,
        r#"{"inductive":{"types":[{"name":7,"levelParams":[],"type":0,"numParams":0,"numIndices":0,"all":[7],"ctors":[8],"numNested":0,"isRec":false,"isReflexive":false,"isUnsafe":false}],"ctors":[{"name":8,"levelParams":[],"type":0,"induct":7,"cidx":0,"numParams":0,"numFields":0,"isUnsafe":false}],"recs":[{"name":9,"levelParams":[],"type":0,"all":[7],"numParams":0,"numIndices":0,"numMotives":1,"numMinors":1,"rules":[{"ctor":8,"nfields":0,"rhs":0}],"k":false,"isUnsafe":false}]}}"#,
        r#"{"thm":{"name":10,"levelParams":[],"type":11,"value":0,"all":[10]}}"#,
    ];
    let mut stmt_ok: Vec<String> = base.iter().map(|s| (*s).to_string()).collect();
    // Rename `u` -> `w`, change AuxThm value to `sorryAx`, and make `T` a hole.
    stmt_ok[1] = r#"{"in":2,"str":{"pre":0,"str":"w"}}"#.into();
    stmt_ok[30] = r#"{"thm":{"name":6,"levelParams":[],"type":0,"value":2,"all":[6]}}"#.into();
    stmt_ok[32] = r#"{"thm":{"name":10,"levelParams":[],"type":11,"value":2,"all":[10]}}"#.into();

    let ep = parse(&base, &["T"]);
    let es = parse_owned(&stmt_ok, &["T"]);
    let cmp = compare_exports(&ep, &es).expect("full dependency graph match");
    // Shared deps: AuxThm, D, I, I.c, I.rec, O, Q (7 decls; sorryAx & Extra excluded!).
    assert_eq!(cmp.targets()[0].compared_dep_count(), 7);

    let cases: &[(&str, usize, &str, &str, CompareErrorKind)] = &[
        // Def rewritten to `sorryAx` (even with `hints` also changed AND extra
        // dep `sorryAx` introduced): MUST report `DefValueMismatch(D)` first!
        (
            "D",
            27,
            r#""value":0,"hints":{"regular":2}"#,
            r#""value":2,"hints":{"regular":5}"#,
            CompareErrorKind::DefValueMismatch,
        ),
        // Same-hints `regular(2)` value change -> `DefValueMismatch(D)`.
        (
            "D",
            27,
            r#""value":0"#,
            r#""value":12"#,
            CompareErrorKind::DefValueMismatch,
        ),
        // Same value, hints change -> `DefHintsMismatch(D)`.
        (
            "D",
            27,
            r#"{"regular":2}"#,
            r#"{"regular":3}"#,
            CompareErrorKind::DefHintsMismatch,
        ),
        // DepLevelParamsMismatch on `O` (adding levelParam `u`).
        (
            "O",
            28,
            r#""levelParams":[]"#,
            r#""levelParams":[2]"#,
            CompareErrorKind::DepLevelParamsMismatch,
        ),
        // DepKindMismatch (`O` turned into `axiom`).
        (
            "O",
            28,
            r#"{"opaque":{"name":4,"levelParams":[],"type":0,"value":0,"all":[4],"isUnsafe":false}}"#,
            r#"{"axiom":{"name":4,"levelParams":[],"type":0,"isUnsafe":false}}"#,
            CompareErrorKind::DepKindMismatch,
        ),
        // DepTypeMismatch on `O`.
        (
            "O",
            28,
            r#""type":0"#,
            r#""type":12"#,
            CompareErrorKind::DepTypeMismatch,
        ),
        // OpaqueValueMismatch on `O`.
        (
            "O",
            28,
            r#""value":0"#,
            r#""value":12"#,
            CompareErrorKind::OpaqueValueMismatch,
        ),
        // QuotKindMismatch on `Q`.
        (
            "Q",
            29,
            r#""kind":"type""#,
            r#""kind":"lift""#,
            CompareErrorKind::QuotKindMismatch,
        ),
        // InductiveMismatch (`isRec`, ctor `numFields`, rec `rhs`).
        (
            "I",
            31,
            r#""isRec":false"#,
            r#""isRec":true"#,
            CompareErrorKind::InductiveMismatch,
        ),
        (
            "I.c",
            31,
            r#""numFields":0"#,
            r#""numFields":1"#,
            CompareErrorKind::InductiveMismatch,
        ),
        (
            "I.rec",
            31,
            r#""rhs":0"#,
            r#""rhs":12"#,
            CompareErrorKind::InductiveMismatch,
        ),
    ];
    for &(subj, idx, old, new, want) in cases {
        let mut ls = stmt_ok.clone();
        assert_eq!(ls[idx].matches(old).count(), 1, "case {subj} {old}");
        ls[idx] = ls[idx].replacen(old, new, 1);
        let err = compare_exports(&ep, &parse_owned(&ls, &["T"])).unwrap_err();
        assert_eq!(err.kind(), want, "case {subj} {old}");
        assert_eq!(err.subject().unwrap().as_str(), subj, "subject {subj}");
    }

    // Inductive with an extra constructor `I.c2` on statement side (and symmetric
    // proof-side extra constructor) MUST report `InductiveMismatch(I)` rather
    // than falling through to `DepOnlyInStatement`/`DepOnlyInProof`.
    let make_extra_ctor = |is_stmt: bool| {
        let mut ls = if is_stmt {
            stmt_ok.clone()
        } else {
            base.iter().map(|s| (*s).to_string()).collect()
        };
        ls.insert(11, r#"{"in":12,"str":{"pre":7,"str":"c2"}}"#.into());
        let ind_idx = ls
            .iter()
            .position(|l| l.starts_with(r#"{"inductive":"#))
            .unwrap();
        ls[ind_idx] = r#"{"inductive":{"types":[{"name":7,"levelParams":[],"type":0,"numParams":0,"numIndices":0,"all":[7],"ctors":[8,12],"numNested":0,"isRec":false,"isReflexive":false,"isUnsafe":false}],"ctors":[{"name":8,"levelParams":[],"type":0,"induct":7,"cidx":0,"numParams":0,"numFields":0,"isUnsafe":false},{"name":12,"levelParams":[],"type":0,"induct":7,"cidx":1,"numParams":0,"numFields":0,"isUnsafe":false}],"recs":[{"name":9,"levelParams":[],"type":0,"all":[7],"numParams":0,"numIndices":0,"numMotives":1,"numMinors":2,"rules":[{"ctor":8,"nfields":0,"rhs":0},{"ctor":12,"nfields":0,"rhs":0}],"k":false,"isUnsafe":false}]}}"#.into();
        parse_owned(&ls, &["T"])
    };
    let es_extra_ctor = make_extra_ctor(true);
    let err_s_ctor = compare_exports(&ep, &es_extra_ctor).unwrap_err();
    assert_eq!(err_s_ctor.kind(), CompareErrorKind::InductiveMismatch);
    assert_eq!(err_s_ctor.subject().unwrap().as_str(), "I");
    let ep_extra_ctor = make_extra_ctor(false);
    let err_p_ctor = compare_exports(&ep_extra_ctor, &es).unwrap_err();
    assert_eq!(err_p_ctor.kind(), CompareErrorKind::InductiveMismatch);
    assert_eq!(err_p_ctor.subject().unwrap().as_str(), "I");

    // Mutating only `all` on `I` (same ctor count, different name list).
    let mut ls_all = stmt_ok.clone();
    ls_all[31] = ls_all[31].replacen(r#""all":[7],"ctors":[8]"#, r#""all":[7,11],"ctors":[8]"#, 1);
    let err_all = compare_exports(&ep, &parse_owned(&ls_all, &["T"])).unwrap_err();
    assert_eq!(err_all.kind(), CompareErrorKind::InductiveMismatch);
    assert_eq!(err_all.subject().unwrap().as_str(), "I");
}

#[test]
fn expr_and_level_comparison_rejects_every_single_field_difference() {
    // Table-driven single-field mismatch matrix guarding every branch of
    // `exprs_equal` and `levels_equal` (`BVar`, `StrVal`, `Proj.idx`/`typeName`/
    // `struct`, `Const` level arity/elements, `LetE` ty/val/body, `Succ`,
    // `Max`/`Imax` both operands).
    let make = |is_stmt: bool, ty_expr: usize| {
        let val = if is_stmt { 1 } else { 0 };
        parse(
            &[
                r#"{"in":1,"str":{"pre":0,"str":"sorryAx"}}"#,
                r#"{"in":2,"str":{"pre":0,"str":"x"}}"#,
                r#"{"in":3,"str":{"pre":0,"str":"P"}}"#,
                r#"{"in":4,"str":{"pre":0,"str":"Q"}}"#,
                r#"{"in":5,"str":{"pre":0,"str":"S"}}"#,
                r#"{"in":6,"str":{"pre":0,"str":"S2"}}"#,
                r#"{"in":7,"str":{"pre":0,"str":"Char"}}"#,
                r#"{"in":8,"str":{"pre":7,"str":"ofNat"}}"#,
                r#"{"in":9,"str":{"pre":0,"str":"String"}}"#,
                r#"{"in":10,"str":{"pre":9,"str":"ofList"}}"#,
                r#"{"in":11,"str":{"pre":0,"str":"u"}}"#,
                r#"{"in":12,"str":{"pre":0,"str":"v"}}"#,
                r#"{"in":13,"str":{"pre":0,"str":"T"}}"#,
                r#"{"il":1,"succ":0}"#,
                r#"{"il":2,"succ":1}"#,
                r#"{"il":3,"max":[0,1]}"#,
                r#"{"il":4,"max":[0,0]}"#,
                r#"{"il":5,"max":[1,0]}"#,
                r#"{"il":6,"imax":[0,1]}"#,
                r#"{"il":7,"imax":[0,0]}"#,
                r#"{"il":8,"imax":[1,0]}"#,
                r#"{"ie":0,"sort":0}"#,
                r#"{"ie":1,"const":{"name":1,"us":[]}}"#,
                r#"{"ie":2,"const":{"name":3,"us":[0]}}"#,
                r#"{"ie":3,"const":{"name":4,"us":[]}}"#,
                r#"{"ie":4,"bvar":0}"#,
                r#"{"ie":5,"bvar":1}"#,
                r#"{"ie":6,"forallE":{"name":2,"type":0,"body":4,"binderInfo":"default"}}"#,
                r#"{"ie":7,"forallE":{"name":2,"type":0,"body":6,"binderInfo":"default"}}"#,
                r#"{"ie":8,"forallE":{"name":2,"type":0,"body":5,"binderInfo":"default"}}"#,
                r#"{"ie":9,"forallE":{"name":2,"type":0,"body":8,"binderInfo":"default"}}"#,
                r#"{"ie":10,"strVal":"hi"}"#,
                r#"{"ie":11,"strVal":"bye"}"#,
                r#"{"ie":12,"proj":{"typeName":5,"idx":0,"struct":2}}"#,
                r#"{"ie":13,"proj":{"typeName":5,"idx":1,"struct":2}}"#,
                r#"{"ie":14,"proj":{"typeName":6,"idx":0,"struct":2}}"#,
                r#"{"ie":15,"proj":{"typeName":5,"idx":0,"struct":3}}"#,
                r#"{"ie":16,"const":{"name":3,"us":[0,0]}}"#,
                r#"{"ie":17,"const":{"name":3,"us":[1]}}"#,
                r#"{"ie":18,"letE":{"name":2,"type":0,"value":2,"body":2,"nondep":false}}"#,
                r#"{"ie":19,"letE":{"name":2,"type":3,"value":2,"body":2,"nondep":false}}"#,
                r#"{"ie":20,"letE":{"name":2,"type":0,"value":3,"body":2,"nondep":false}}"#,
                r#"{"ie":21,"letE":{"name":2,"type":0,"value":2,"body":3,"nondep":false}}"#,
                r#"{"ie":22,"sort":1}"#,
                r#"{"ie":23,"sort":2}"#,
                r#"{"ie":24,"sort":3}"#,
                r#"{"ie":25,"sort":4}"#,
                r#"{"ie":26,"sort":5}"#,
                r#"{"ie":27,"sort":6}"#,
                r#"{"ie":28,"sort":7}"#,
                r#"{"ie":29,"sort":8}"#,
                r#"{"axiom":{"name":1,"levelParams":[],"type":0,"isUnsafe":false}}"#,
                r#"{"axiom":{"name":3,"levelParams":[11,12],"type":0,"isUnsafe":false}}"#,
                r#"{"axiom":{"name":4,"levelParams":[],"type":0,"isUnsafe":false}}"#,
                r#"{"axiom":{"name":5,"levelParams":[],"type":0,"isUnsafe":false}}"#,
                r#"{"axiom":{"name":6,"levelParams":[],"type":0,"isUnsafe":false}}"#,
                r#"{"axiom":{"name":8,"levelParams":[],"type":0,"isUnsafe":false}}"#,
                r#"{"axiom":{"name":10,"levelParams":[],"type":0,"isUnsafe":false}}"#,
                &format!(
                    r#"{{"thm":{{"name":13,"levelParams":[],"type":{ty_expr},"value":{val},"all":[13]}}}}"#
                ),
            ],
            &["T"],
        )
    };
    let pairs: &[(&str, usize, usize)] = &[
        ("bvar_idx", 7, 9),
        ("strval_content", 10, 11),
        ("proj_idx", 12, 13),
        ("proj_type_name", 12, 14),
        ("proj_struct_expr", 12, 15),
        ("const_level_arity", 2, 16),
        ("const_level_elem", 2, 17),
        ("lete_ty", 18, 19),
        ("lete_val", 18, 20),
        ("lete_body", 18, 21),
        ("level_succ", 22, 23),
        ("level_max_rhs", 24, 25),
        ("level_max_lhs", 26, 25),
        ("level_imax_rhs", 27, 28),
        ("level_imax_lhs", 29, 28),
    ];
    for &(label, p_ty, s_ty) in pairs {
        let ep = make(false, p_ty);
        assert!(
            compare_exports(&ep, &make(true, p_ty)).is_ok(),
            "ctrl {label}"
        );
        let err = compare_exports(&ep, &make(true, s_ty)).unwrap_err();
        assert_eq!(err.kind(), CompareErrorKind::TargetTypeMismatch, "{label}");
        assert_eq!(err.target().unwrap().as_str(), "T", "{label}");
    }
}

#[test]
fn render_safety_escaping_disambiguation_and_truncation() {
    // 1. Check representative boundaries of every `is_display_unsafe_char` range
    // and ensure zero raw unsafe chars leak through rendering.
    let unsafe_samples = [
        '\u{0000}',
        '\u{001F}',
        '\u{007F}',
        '\u{00A0}',
        '\u{00AD}',
        '\u{0600}',
        '\u{0605}',
        '\u{061C}',
        '\u{06DD}',
        '\u{070F}',
        '\u{0890}',
        '\u{0891}',
        '\u{08E2}',
        '\u{1680}',
        '\u{180E}',
        '\u{2000}',
        '\u{200F}',
        '\u{2028}',
        '\u{202E}',
        '\u{202F}',
        '\u{205F}',
        '\u{2064}',
        '\u{2066}',
        '\u{206F}',
        '\u{3000}',
        '\u{FEFF}',
        '\u{FFF9}',
        '\u{FFFB}',
        '\u{110BD}',
        '\u{110CD}',
        '\u{13430}',
        '\u{1343F}',
        '\u{1BCA0}',
        '\u{1BCA3}',
        '\u{1D173}',
        '\u{1D17A}',
        '\u{E0001}',
        '\u{E0020}',
        '\u{E007F}',
    ];
    for ch in unsafe_samples {
        assert!(
            is_display_unsafe_char(ch),
            "expected unsafe U+{:04X}",
            ch as u32
        );
        let s = format!("a{ch}b");
        let rendered = render_name_components_bounded(&[NameComponent::Str(&s)], 512);
        assert!(
            rendered
                .as_str()
                .chars()
                .all(|c| !is_display_unsafe_char(c)),
            "raw unsafe char leaked for U+{:04X}: {:?}",
            ch as u32,
            rendered.as_str()
        );
    }
    assert!(!is_display_unsafe_char('a'));
    assert!(!is_display_unsafe_char(' '));
    assert!(!is_display_unsafe_char('\u{00A1}'));
    // Lean 4.37.1 finite `isIdFirst`/`isIdRest` boundary checks:
    for bare in [
        "Nat",
        "add_comm",
        "_private",
        "get?",
        "get!",
        "getElem?",
        "x'",
        "\u{03B1}\u{2081}",
        "\u{2115}",
        "\u{00C0}",
        "\u{00FF}",
        "\u{0100}",
        "\u{017F}",
        "\u{0391}",
        "\u{03A9}",
        "\u{03B1}",
        "\u{03C9}",
        "\u{03CA}",
        "\u{03FB}",
        "\u{1F00}",
        "\u{1FFE}",
        "\u{2100}",
        "\u{214F}",
        "\u{1D49C}",
        "\u{1D59F}",
        "a\u{2080}\u{2089}\u{2090}\u{209C}\u{1D62}\u{1D6A}\u{2C7C}",
    ] {
        assert!(is_display_id_shaped(bare), "expected bare id: {bare:?}");
    }
    for quoted in [
        "",
        "1",
        "a.b",
        "False#0",
        "Nat\u{3164}",
        "False\u{115F}",
        "False\u{1160}",
        "False\u{FFA0}",
        "N\u{0430}t",
        "\u{05D0}",
        "\u{0627}",
        "\u{03BB}",
        "\u{03A0}",
        "\u{03A3}",
        "\u{00D7}",
        "\u{00F7}",
        "x\u{00B2}",
        "\u{4E2D}",
        "!a",
        "?a",
        "\u{2081}a",
    ] {
        assert!(
            !is_display_id_shaped(quoted),
            "expected quoted segment: {quoted:?}"
        );
    }

    // 2. Collision resistance: `Name.num(1)` vs `Name.str("1")`,
    // `Name.str("a.b")` vs `Name.str("a").str("b")`, backslash & uppercase
    // `\u{00BB}` escapes, single-segment reserved keywords, and root-`Num`
    // `[anonymous].` prefixing.
    let n_num = render_name_components_bounded(&[NameComponent::Num(1)], 512);
    let n_str = render_name_components_bounded(&[NameComponent::Str("1")], 512);
    let n_anon_str_num = render_name_components_bounded(
        &[NameComponent::Str("[anonymous]"), NameComponent::Num(1)],
        512,
    );
    assert_eq!(n_num.as_str(), "[anonymous].1");
    assert_eq!(n_str.as_str(), "\u{00AB}1\u{00BB}");
    assert_eq!(n_anon_str_num.as_str(), "\u{00AB}[anonymous]\u{00BB}.1");
    assert_ne!(n_num, n_str);
    assert_ne!(n_num, n_anon_str_num);
    for kw in ["Prop", "Type", "Sort", "fun", "forall", "let", "in", "proj"] {
        let single = render_name_components_bounded(&[NameComponent::Str(kw)], 512);
        assert_eq!(single.as_str(), format!("\u{00AB}{kw}\u{00BB}"));
        let qualified = render_name_components_bounded(
            &[NameComponent::Str("Foo"), NameComponent::Str(kw)],
            512,
        );
        assert_eq!(qualified.as_str(), format!("Foo.{kw}"));
    }
    let n_dot = render_name_components_bounded(&[NameComponent::Str("a.b")], 512);
    let n_hier =
        render_name_components_bounded(&[NameComponent::Str("a"), NameComponent::Str("b")], 512);
    assert_eq!(n_dot.as_str(), "\u{00AB}a.b\u{00BB}");
    assert_eq!(n_hier.as_str(), "a.b");
    assert_ne!(n_dot, n_hier);
    let esc = render_name_components_bounded(&[NameComponent::Str("a\\b\u{00BB}c")], 512);
    assert_eq!(esc.as_str(), "\u{00AB}a\\\\b\\u{00BB}c\u{00BB}");

    // 3. Exact 512-char name truncation boundary & atomic escape truncation
    // (never cuts `\u{202E}` mid-sequence and drops all subsequent chars).
    let exact = "a".repeat(MAX_RENDERED_NAME_CHARS);
    let r_exact =
        render_name_components_bounded(&[NameComponent::Str(&exact)], MAX_RENDERED_NAME_CHARS);
    assert!(!r_exact.is_truncated());
    assert_eq!(r_exact.omitted_chars(), 0);
    let over = "a".repeat(MAX_RENDERED_NAME_CHARS + 7);
    let r_over =
        render_name_components_bounded(&[NameComponent::Str(&over)], MAX_RENDERED_NAME_CHARS);
    assert!(r_over.is_truncated());
    assert_eq!(r_over.omitted_chars(), 7);
    assert!(r_over.as_str().ends_with("\u{2026}[7 more characters]"));
    let atomic_trunc = render_name_components_bounded(&[NameComponent::Str("a\u{202E}bc")], 5);
    assert!(atomic_trunc.is_truncated());
    assert_eq!(atomic_trunc.omitted_chars(), 3);
    assert_eq!(
        atomic_trunc.as_str(),
        "\u{00AB}a\u{2026}[3 more characters]"
    );
    // Closing-guillemet-only truncation boundary (`cap - 1` body chars inside
    // guillemets): matches `con-ron`'s `display_acc_component` accounting
    // where the closing guillemet carries 0 raw input characters.
    let quoted_511 = format!("1{}", "a".repeat(MAX_RENDERED_NAME_CHARS - 2));
    let r_q511 =
        render_name_components_bounded(&[NameComponent::Str(&quoted_511)], MAX_RENDERED_NAME_CHARS);
    assert!(r_q511.is_truncated());
    assert_eq!(r_q511.omitted_chars(), 0);
    assert_eq!(
        r_q511.as_str(),
        format!("\u{00AB}{quoted_511}\u{2026}[0 more characters]")
    );
    let quoted_63 = format!("1{}", "b".repeat(62));
    let r_q63 = render_name_components_bounded(&[NameComponent::Str(&quoted_63)], 64);
    assert!(r_q63.is_truncated());
    assert_eq!(r_q63.omitted_chars(), 0);
    assert_eq!(
        r_q63.as_str(),
        format!("\u{00AB}{quoted_63}\u{2026}[0 more characters]")
    );

    // 4. Binder & built-in disambiguation in rendered propositions:
    // (a) swapped inner/outer `forall x, forall x, P x`;
    // (b) binder named `False` vs constant `False` vs constant `False#0`;
    // (c) Bidi control char in binder name and `StrVal`;
    // (d) binder scope (`ty` & `value` outside binder, `body` inside);
    // (e) constant `Prop`/`Type` vs `Sort 0`/`Sort 1`, root `Num 5` constant vs
    //     `natVal` `5`, and level param `Num 1` vs numeric level `1`.
    let exp = parse(
        &[
            r#"{"in":1,"str":{"pre":0,"str":"x"}}"#,
            r#"{"in":2,"str":{"pre":0,"str":"P"}}"#,
            r#"{"in":3,"str":{"pre":0,"str":"False"}}"#,
            r#"{"in":4,"str":{"pre":0,"str":"False#0"}}"#,
            "{\"in\":5,\"str\":{\"pre\":0,\"str\":\"b\u{202E}x\"}}",
            r#"{"in":6,"str":{"pre":0,"str":"Outer"}}"#,
            r#"{"in":7,"str":{"pre":0,"str":"Inner"}}"#,
            r#"{"in":8,"str":{"pre":0,"str":"FalseBinder"}}"#,
            r#"{"in":9,"str":{"pre":0,"str":"BidiBinder"}}"#,
            r#"{"in":10,"str":{"pre":0,"str":"ScopeCheck"}}"#,
            r#"{"in":11,"str":{"pre":0,"str":"Char"}}"#,
            r#"{"in":12,"str":{"pre":11,"str":"ofNat"}}"#,
            r#"{"in":13,"str":{"pre":0,"str":"String"}}"#,
            r#"{"in":14,"str":{"pre":13,"str":"ofList"}}"#,
            r#"{"in":15,"str":{"pre":0,"str":"Nat"}}"#,
            r#"{"in":16,"str":{"pre":0,"str":"Prop"}}"#,
            r#"{"in":17,"str":{"pre":0,"str":"Type"}}"#,
            r#"{"in":18,"num":{"pre":0,"i":5}}"#,
            r#"{"in":19,"num":{"pre":0,"i":1}}"#,
            r#"{"in":20,"str":{"pre":0,"str":"ConstProp"}}"#,
            r#"{"in":21,"str":{"pre":0,"str":"SortZero"}}"#,
            r#"{"in":22,"str":{"pre":0,"str":"ConstType"}}"#,
            r#"{"in":23,"str":{"pre":0,"str":"SortOne"}}"#,
            r#"{"in":24,"str":{"pre":0,"str":"ConstNum5"}}"#,
            r#"{"in":25,"str":{"pre":0,"str":"NatLit5"}}"#,
            r#"{"in":26,"str":{"pre":0,"str":"ParamNum1"}}"#,
            r#"{"in":27,"str":{"pre":0,"str":"LevelNum1"}}"#,
            r#"{"il":1,"succ":0}"#,
            r#"{"il":2,"param":19}"#,
            r#"{"ie":0,"sort":0}"#,
            r#"{"ie":1,"const":{"name":2,"us":[]}}"#,
            r#"{"ie":2,"bvar":0}"#,
            r#"{"ie":3,"bvar":1}"#,
            r#"{"ie":4,"app":{"fn":1,"arg":3}}"#,
            r#"{"ie":5,"app":{"fn":1,"arg":2}}"#,
            r#"{"ie":6,"forallE":{"name":1,"type":0,"body":4,"binderInfo":"default"}}"#,
            r#"{"ie":7,"forallE":{"name":1,"type":0,"body":6,"binderInfo":"default"}}"#,
            r#"{"ie":8,"forallE":{"name":1,"type":0,"body":5,"binderInfo":"default"}}"#,
            r#"{"ie":9,"forallE":{"name":1,"type":0,"body":8,"binderInfo":"default"}}"#,
            r#"{"ie":10,"const":{"name":3,"us":[]}}"#,
            r#"{"ie":11,"const":{"name":4,"us":[]}}"#,
            r#"{"ie":12,"app":{"fn":2,"arg":10}}"#,
            r#"{"ie":13,"app":{"fn":12,"arg":11}}"#,
            r#"{"ie":14,"forallE":{"name":3,"type":0,"body":13,"binderInfo":"default"}}"#,
            "{\"ie\":15,\"strVal\":\"s\u{2066}t\"}",
            r#"{"ie":16,"app":{"fn":2,"arg":15}}"#,
            r#"{"ie":17,"forallE":{"name":5,"type":0,"body":16,"binderInfo":"default"}}"#,
            r#"{"ie":18,"letE":{"name":1,"type":2,"value":2,"body":2,"nondep":false}}"#,
            r#"{"ie":19,"forallE":{"name":1,"type":0,"body":18,"binderInfo":"default"}}"#,
            r#"{"ie":20,"const":{"name":16,"us":[]}}"#,
            r#"{"ie":21,"const":{"name":17,"us":[]}}"#,
            r#"{"ie":22,"sort":1}"#,
            r#"{"ie":23,"const":{"name":18,"us":[]}}"#,
            r#"{"ie":24,"natVal":"5"}"#,
            r#"{"ie":25,"const":{"name":2,"us":[2]}}"#,
            r#"{"ie":26,"const":{"name":2,"us":[1]}}"#,
            r#"{"axiom":{"name":2,"levelParams":[19],"type":0,"isUnsafe":false}}"#,
            r#"{"axiom":{"name":3,"levelParams":[],"type":0,"isUnsafe":false}}"#,
            r#"{"axiom":{"name":4,"levelParams":[],"type":0,"isUnsafe":false}}"#,
            r#"{"axiom":{"name":12,"levelParams":[],"type":0,"isUnsafe":false}}"#,
            r#"{"axiom":{"name":14,"levelParams":[],"type":0,"isUnsafe":false}}"#,
            r#"{"axiom":{"name":15,"levelParams":[],"type":0,"isUnsafe":false}}"#,
            r#"{"axiom":{"name":16,"levelParams":[],"type":0,"isUnsafe":false}}"#,
            r#"{"axiom":{"name":17,"levelParams":[],"type":0,"isUnsafe":false}}"#,
            r#"{"axiom":{"name":18,"levelParams":[],"type":0,"isUnsafe":false}}"#,
            r#"{"axiom":{"name":6,"levelParams":[],"type":7,"isUnsafe":false}}"#,
            r#"{"axiom":{"name":7,"levelParams":[],"type":9,"isUnsafe":false}}"#,
            r#"{"axiom":{"name":8,"levelParams":[],"type":14,"isUnsafe":false}}"#,
            r#"{"axiom":{"name":9,"levelParams":[],"type":17,"isUnsafe":false}}"#,
            r#"{"axiom":{"name":10,"levelParams":[],"type":19,"isUnsafe":false}}"#,
            r#"{"axiom":{"name":20,"levelParams":[],"type":20,"isUnsafe":false}}"#,
            r#"{"axiom":{"name":21,"levelParams":[],"type":0,"isUnsafe":false}}"#,
            r#"{"axiom":{"name":22,"levelParams":[],"type":21,"isUnsafe":false}}"#,
            r#"{"axiom":{"name":23,"levelParams":[],"type":22,"isUnsafe":false}}"#,
            r#"{"axiom":{"name":24,"levelParams":[],"type":23,"isUnsafe":false}}"#,
            r#"{"axiom":{"name":25,"levelParams":[],"type":24,"isUnsafe":false}}"#,
            r#"{"axiom":{"name":26,"levelParams":[19],"type":25,"isUnsafe":false}}"#,
            r#"{"axiom":{"name":27,"levelParams":[],"type":26,"isUnsafe":false}}"#,
        ],
        &["Outer"],
    );
    let r_const_prop =
        render_target_proposition(&exp, exp.resolve_target("ConstProp").unwrap()).unwrap();
    let r_sort_zero =
        render_target_proposition(&exp, exp.resolve_target("SortZero").unwrap()).unwrap();
    assert_eq!(r_const_prop.text().as_str(), "\u{00AB}Prop\u{00BB}");
    assert_eq!(r_sort_zero.text().as_str(), "Prop");
    assert_ne!(r_const_prop.text(), r_sort_zero.text());

    let r_const_type =
        render_target_proposition(&exp, exp.resolve_target("ConstType").unwrap()).unwrap();
    let r_sort_one =
        render_target_proposition(&exp, exp.resolve_target("SortOne").unwrap()).unwrap();
    assert_eq!(r_const_type.text().as_str(), "\u{00AB}Type\u{00BB}");
    assert_eq!(r_sort_one.text().as_str(), "Type");
    assert_ne!(r_const_type.text(), r_sort_one.text());

    let r_const_num5 =
        render_target_proposition(&exp, exp.resolve_target("ConstNum5").unwrap()).unwrap();
    let r_nat_lit5 =
        render_target_proposition(&exp, exp.resolve_target("NatLit5").unwrap()).unwrap();
    assert_eq!(r_const_num5.text().as_str(), "[anonymous].5");
    assert_eq!(r_nat_lit5.text().as_str(), "5");
    assert_ne!(r_const_num5.text(), r_nat_lit5.text());

    let r_param_num1 =
        render_target_proposition(&exp, exp.resolve_target("ParamNum1").unwrap()).unwrap();
    let r_level_num1 =
        render_target_proposition(&exp, exp.resolve_target("LevelNum1").unwrap()).unwrap();
    assert_eq!(r_param_num1.text().as_str(), "P.{[anonymous].1}");
    assert_eq!(r_level_num1.text().as_str(), "P.{1}");
    assert_ne!(r_param_num1.text(), r_level_num1.text());
    let r_outer = render_target_proposition(&exp, exp.resolve_target("Outer").unwrap()).unwrap();
    let r_inner = render_target_proposition(&exp, exp.resolve_target("Inner").unwrap()).unwrap();
    assert_eq!(
        r_outer.text().as_str(),
        "(forall (x#0 : Prop), (forall (x#1 : Prop), (P x#0)))"
    );
    assert_eq!(
        r_inner.text().as_str(),
        "(forall (x#0 : Prop), (forall (x#1 : Prop), (P x#1)))"
    );
    assert_ne!(r_outer.text(), r_inner.text());

    let r_false =
        render_target_proposition(&exp, exp.resolve_target("FalseBinder").unwrap()).unwrap();
    assert_eq!(
        r_false.text().as_str(),
        "(forall (False#0 : Prop), ((False#0 False) \u{00AB}False#0\u{00BB}))"
    );

    let r_bidi =
        render_target_proposition(&exp, exp.resolve_target("BidiBinder").unwrap()).unwrap();
    assert!(
        r_bidi
            .text()
            .as_str()
            .chars()
            .all(|c| !is_display_unsafe_char(c))
    );
    assert!(r_bidi.text().as_str().contains("\\u{202E}"));
    assert!(r_bidi.text().as_str().contains("\\u{2066}"));
    assert_eq!(
        render_name_bounded(&exp, exp.resolve_target("Outer").unwrap()).as_str(),
        "Outer"
    );

    let r_scope =
        render_target_proposition(&exp, exp.resolve_target("ScopeCheck").unwrap()).unwrap();
    assert_eq!(
        r_scope.text().as_str(),
        "(forall (x#0 : Prop), (let x#1 : x#0 := x#0 in x#1))"
    );

    // Additional syntax coverage: nested `forall`/`fun` binder-type scope,
    // `proj`, `max`/`imax`/`(u + 2)`, free `bvar#free`, >64-char binder cap,
    // and `StrVal` containing `"` and `\`.
    let long_binder = "b".repeat(80);
    let quoted_63_binder = format!("1{}", "b".repeat(62));
    let syn_exp = parse(
        &[
            r#"{"in":1,"str":{"pre":0,"str":"x"}}"#,
            r#"{"in":2,"str":{"pre":0,"str":"u"}}"#,
            r#"{"in":3,"str":{"pre":0,"str":"v"}}"#,
            r#"{"in":4,"str":{"pre":0,"str":"S"}}"#,
            r#"{"in":5,"str":{"pre":0,"str":"Char"}}"#,
            r#"{"in":6,"str":{"pre":5,"str":"ofNat"}}"#,
            r#"{"in":7,"str":{"pre":0,"str":"String"}}"#,
            r#"{"in":8,"str":{"pre":7,"str":"ofList"}}"#,
            &format!(r#"{{"in":9,"str":{{"pre":0,"str":"{long_binder}"}}}}"#),
            r#"{"in":10,"str":{"pre":0,"str":"ForallScope"}}"#,
            r#"{"in":11,"str":{"pre":0,"str":"FunScope"}}"#,
            r#"{"in":12,"str":{"pre":0,"str":"ProjExpr"}}"#,
            r#"{"in":13,"str":{"pre":0,"str":"LevelsExpr"}}"#,
            r#"{"in":14,"str":{"pre":0,"str":"FreeBVar"}}"#,
            r#"{"in":15,"str":{"pre":0,"str":"LongBinder"}}"#,
            r#"{"in":16,"str":{"pre":0,"str":"StrQuotes"}}"#,
            &format!(r#"{{"in":17,"str":{{"pre":0,"str":"{quoted_63_binder}"}}}}"#),
            r#"{"in":18,"str":{"pre":0,"str":"Quoted63Binder"}}"#,
            r#"{"il":1,"param":2}"#,
            r#"{"il":2,"param":3}"#,
            r#"{"il":3,"succ":1}"#,
            r#"{"il":4,"succ":3}"#,
            r#"{"il":5,"max":[4,2]}"#,
            r#"{"il":6,"imax":[1,5]}"#,
            r#"{"ie":0,"sort":0}"#,
            r#"{"ie":1,"bvar":0}"#,
            r#"{"ie":2,"forallE":{"name":1,"type":1,"body":1,"binderInfo":"default"}}"#,
            r#"{"ie":3,"forallE":{"name":1,"type":0,"body":2,"binderInfo":"default"}}"#,
            r#"{"ie":4,"lam":{"name":1,"type":1,"body":1,"binderInfo":"default"}}"#,
            r#"{"ie":5,"lam":{"name":1,"type":0,"body":4,"binderInfo":"default"}}"#,
            r#"{"ie":6,"proj":{"typeName":4,"idx":2,"struct":0}}"#,
            r#"{"ie":7,"sort":6}"#,
            r#"{"ie":8,"forallE":{"name":9,"type":0,"body":1,"binderInfo":"default"}}"#,
            r#"{"ie":9,"strVal":"a\"b\\c"}"#,
            r#"{"ie":10,"forallE":{"name":17,"type":0,"body":1,"binderInfo":"default"}}"#,
            r#"{"axiom":{"name":4,"levelParams":[],"type":0,"isUnsafe":false}}"#,
            r#"{"axiom":{"name":6,"levelParams":[],"type":0,"isUnsafe":false}}"#,
            r#"{"axiom":{"name":8,"levelParams":[],"type":0,"isUnsafe":false}}"#,
            r#"{"axiom":{"name":10,"levelParams":[],"type":3,"isUnsafe":false}}"#,
            r#"{"axiom":{"name":11,"levelParams":[],"type":5,"isUnsafe":false}}"#,
            r#"{"axiom":{"name":12,"levelParams":[],"type":6,"isUnsafe":false}}"#,
            r#"{"axiom":{"name":13,"levelParams":[2,3],"type":7,"isUnsafe":false}}"#,
            r#"{"axiom":{"name":14,"levelParams":[],"type":1,"isUnsafe":false}}"#,
            r#"{"axiom":{"name":15,"levelParams":[],"type":8,"isUnsafe":false}}"#,
            r#"{"axiom":{"name":16,"levelParams":[],"type":9,"isUnsafe":false}}"#,
            r#"{"axiom":{"name":18,"levelParams":[],"type":10,"isUnsafe":false}}"#,
        ],
        &["ForallScope"],
    );
    let txt_of = |name: &str| {
        render_target_proposition(&syn_exp, syn_exp.resolve_target(name).unwrap())
            .unwrap()
            .text()
            .as_str()
            .to_string()
    };
    assert_eq!(
        txt_of("ForallScope"),
        "(forall (x#0 : Prop), (forall (x#1 : x#0), x#1))"
    );
    assert_eq!(
        txt_of("FunScope"),
        "(fun (x#0 : Prop) => (fun (x#1 : x#0) => x#1))"
    );
    assert_eq!(txt_of("ProjExpr"), "proj(S, 2, Prop)");
    assert_eq!(txt_of("LevelsExpr"), "Sort imax(u, max((u + 2), v))");
    assert_eq!(txt_of("FreeBVar"), "bvar#free(0)");
    assert_eq!(
        txt_of("LongBinder"),
        format!(
            "(forall ({}\u{2026}[16 more characters]#0 : Prop), {}\u{2026}[16 more characters]#0)",
            "b".repeat(64),
            "b".repeat(64)
        )
    );
    assert_eq!(
        txt_of("Quoted63Binder"),
        format!(
            "(forall (\u{00AB}{quoted_63_binder}\u{2026}[0 more characters]#0 : Prop), \u{00AB}{quoted_63_binder}\u{2026}[0 more characters]#0)"
        )
    );
    assert_eq!(txt_of("StrQuotes"), "\"a\\u{0022}b\\\\c\"");

    // 5. Exponential shared DAG stops immediately at 4096 chars (exact
    // `4096 + 12` when unescaped, `omitted_chars() == 0`), plus atomic stop
    // when the 4096 cap falls mid-escape.
    let mut dag = vec![
        r#"{"in":1,"str":{"pre":0,"str":"P"}}"#.to_string(),
        r#"{"in":2,"str":{"pre":0,"str":"Big"}}"#.to_string(),
        r#"{"ie":0,"sort":0}"#.to_string(),
        r#"{"ie":1,"const":{"name":1,"us":[]}}"#.to_string(),
    ];
    for i in 2..=40 {
        dag.push(format!(
            r#"{{"ie":{i},"app":{{"fn":{},"arg":{}}}}}"#,
            i - 1,
            i - 1
        ));
    }
    dag.push(r#"{"axiom":{"name":1,"levelParams":[],"type":0,"isUnsafe":false}}"#.into());
    dag.push(r#"{"axiom":{"name":2,"levelParams":[],"type":40,"isUnsafe":false}}"#.into());
    let exp_dag = parse_owned(&dag, &["Big"]);
    let r_big =
        render_target_proposition(&exp_dag, exp_dag.resolve_target("Big").unwrap()).unwrap();
    assert!(r_big.text().is_truncated());
    assert_eq!(r_big.text().omitted_chars(), 0);
    assert!(r_big.text().as_str().ends_with("\u{2026}[truncated]"));
    assert_eq!(
        r_big.text().as_str().chars().count(),
        MAX_RENDERED_PROPOSITION_CHARS + 12
    );

    // Cap landing mid-`\u{202E}` inside a proposition StrVal must never split
    // the escape sequence or write subsequent shorter characters.
    let mid_esc_str = format!(
        "{}\u{202E}z",
        "a".repeat(MAX_RENDERED_PROPOSITION_CHARS - 4)
    );
    let mid_exp = parse(
        &[
            r#"{"in":1,"str":{"pre":0,"str":"Char"}}"#,
            r#"{"in":2,"str":{"pre":1,"str":"ofNat"}}"#,
            r#"{"in":3,"str":{"pre":0,"str":"String"}}"#,
            r#"{"in":4,"str":{"pre":3,"str":"ofList"}}"#,
            r#"{"in":5,"str":{"pre":0,"str":"MidEsc"}}"#,
            r#"{"ie":0,"sort":0}"#,
            &format!(r#"{{"ie":1,"strVal":"{mid_esc_str}"}}"#),
            r#"{"axiom":{"name":2,"levelParams":[],"type":0,"isUnsafe":false}}"#,
            r#"{"axiom":{"name":4,"levelParams":[],"type":0,"isUnsafe":false}}"#,
            r#"{"axiom":{"name":5,"levelParams":[],"type":1,"isUnsafe":false}}"#,
        ],
        &["MidEsc"],
    );
    let r_mid =
        render_target_proposition(&mid_exp, mid_exp.resolve_target("MidEsc").unwrap()).unwrap();
    assert!(r_mid.text().is_truncated());
    assert_eq!(
        r_mid.text().as_str(),
        format!(
            "\"{}\u{2026}[truncated]",
            "a".repeat(MAX_RENDERED_PROPOSITION_CHARS - 4)
        )
    );
    assert!(r_mid.text().as_str().chars().count() < MAX_RENDERED_PROPOSITION_CHARS + 12);

    // 6. Standalone `render_target_proposition` errors (`MissingTarget`,
    // `DuplicateLevelParam`, `UndeclaredLevelParam`).
    assert_eq!(
        render_target_proposition(&exp, NameId::ANONYMOUS)
            .unwrap_err()
            .kind(),
        RenderErrorKind::MissingTarget
    );
    let bad_lp = parse(
        &[
            r#"{"in":1,"str":{"pre":0,"str":"u"}}"#,
            r#"{"in":2,"str":{"pre":0,"str":"Dup"}}"#,
            r#"{"in":3,"str":{"pre":0,"str":"Und"}}"#,
            r#"{"il":1,"param":1}"#,
            r#"{"ie":0,"sort":0}"#,
            r#"{"ie":1,"sort":1}"#,
            r#"{"axiom":{"name":2,"levelParams":[1,1],"type":0,"isUnsafe":false}}"#,
            r#"{"axiom":{"name":3,"levelParams":[],"type":1,"isUnsafe":false}}"#,
        ],
        &["Dup"],
    );
    assert_eq!(
        render_target_proposition(&bad_lp, bad_lp.resolve_target("Dup").unwrap())
            .unwrap_err()
            .kind(),
        RenderErrorKind::DuplicateLevelParam
    );
    assert_eq!(
        render_target_proposition(&bad_lp, bad_lp.resolve_target("Und").unwrap())
            .unwrap_err()
            .kind(),
        RenderErrorKind::UndeclaredLevelParam
    );
}

#[test]
fn target_type_digest_domain_separation_and_sensitivity() {
    let exp = parse(
        &[
            r#"{"in":1,"str":{"pre":0,"str":"u"}}"#,
            r#"{"in":2,"str":{"pre":0,"str":"v"}}"#,
            r#"{"in":3,"str":{"pre":0,"str":"T0"}}"#,
            r#"{"in":4,"str":{"pre":0,"str":"T1"}}"#,
            r#"{"in":5,"str":{"pre":0,"str":"T1b"}}"#,
            r#"{"in":6,"str":{"pre":0,"str":"T0_arity1"}}"#,
            r#"{"ie":0,"sort":0}"#,
            r#"{"il":1,"param":1}"#,
            r#"{"il":2,"param":2}"#,
            r#"{"ie":1,"sort":1}"#,
            r#"{"ie":2,"sort":2}"#,
            r#"{"axiom":{"name":3,"levelParams":[],"type":0,"isUnsafe":false}}"#,
            r#"{"axiom":{"name":4,"levelParams":[1],"type":1,"isUnsafe":false}}"#,
            r#"{"axiom":{"name":5,"levelParams":[2],"type":2,"isUnsafe":false}}"#,
            r#"{"axiom":{"name":6,"levelParams":[1],"type":0,"isUnsafe":false}}"#,
        ],
        &["T0"],
    );
    let d0 = render_target_proposition(&exp, exp.resolve_target("T0").unwrap())
        .unwrap()
        .target_type_digest();
    let d1 = render_target_proposition(&exp, exp.resolve_target("T1").unwrap())
        .unwrap()
        .target_type_digest();
    let d1b = render_target_proposition(&exp, exp.resolve_target("T1b").unwrap())
        .unwrap()
        .target_type_digest();
    let d0_arity1 = render_target_proposition(&exp, exp.resolve_target("T0_arity1").unwrap())
        .unwrap()
        .target_type_digest();
    // Alpha-equivalent levelParam names yield identical target_type_digest.
    assert_eq!(d1, d1b);
    // Identical type `Prop` with differing `levelParams` arity (0 vs 1) MUST differ.
    assert_ne!(d0, d0_arity1);
    assert_ne!(d0, d1);
    // Independently verify exact `krino.canon/0` `KIND_TARGET_TYPE = 0x06` wire digest.
    let mut hl = Sha256::new();
    hl.update(b"krino.canon/0\0");
    hl.update(&[0x02, 0x00]); // KIND_LEVEL, LevelNode::Zero
    let lvl0 = hl.finalize();
    let mut he = Sha256::new();
    he.update(b"krino.canon/0\0");
    he.update(&[0x03, 0x01]); // KIND_EXPR, ExprNode::Sort
    he.update(lvl0.as_bytes());
    let prop_expr = he.finalize();
    let mut ht = Sha256::new();
    ht.update(b"krino.canon/0\0");
    ht.update(&[0x06]); // KIND_TARGET_TYPE (disjoint from KIND_DECL = 0x04)
    ht.update(&0u64.to_le_bytes());
    ht.update(prop_expr.as_bytes());
    assert_eq!(d0, ht.finalize());
    // Disjoint from standard axiom bundle digests (`KIND_AXIOM_BUNDLE = 0x05`).
    assert_ne!(
        d0,
        expected_standard_axiom_digest(StandardAxiomKind::Propext)
    );
}

fn one_p_base() -> ParsedExport {
    parse(
        &[
            r#"{"in":1,"str":{"pre":0,"str":"A"}}"#,
            r#"{"ie":0,"sort":0}"#,
            r#"{"thm":{"name":1,"levelParams":[],"type":0,"value":0,"all":[1]}}"#,
        ],
        &["A"],
    )
}

#[test]
fn stmt_has_sorry_and_statement_closure_cover_every_expr_and_decl_edge() {
    // 1. Direct `sorryAx` detection across all 11 expression positions in `stmt.value`.
    let make_sorry_pos = |val_expr: usize, with_sorry: bool| {
        let s_expr = if with_sorry {
            r#"{"ie":1,"const":{"name":1,"us":[]}}"#
        } else {
            r#"{"ie":1,"sort":0}"#
        };
        parse(
            &[
                r#"{"in":1,"str":{"pre":0,"str":"sorryAx"}}"#,
                r#"{"in":2,"str":{"pre":0,"str":"x"}}"#,
                r#"{"in":3,"str":{"pre":0,"str":"S"}}"#,
                r#"{"in":4,"str":{"pre":0,"str":"T"}}"#,
                r#"{"ie":0,"sort":0}"#,
                s_expr,
                r#"{"ie":2,"app":{"fn":1,"arg":0}}"#,
                r#"{"ie":3,"app":{"fn":0,"arg":1}}"#,
                r#"{"ie":4,"lam":{"name":2,"type":1,"body":0,"binderInfo":"default"}}"#,
                r#"{"ie":5,"lam":{"name":2,"type":0,"body":1,"binderInfo":"default"}}"#,
                r#"{"ie":6,"forallE":{"name":2,"type":1,"body":0,"binderInfo":"default"}}"#,
                r#"{"ie":7,"forallE":{"name":2,"type":0,"body":1,"binderInfo":"default"}}"#,
                r#"{"ie":8,"letE":{"name":2,"type":1,"value":0,"body":0,"nondep":false}}"#,
                r#"{"ie":9,"letE":{"name":2,"type":0,"value":1,"body":0,"nondep":false}}"#,
                r#"{"ie":10,"letE":{"name":2,"type":0,"value":0,"body":1,"nondep":false}}"#,
                r#"{"ie":11,"proj":{"typeName":3,"idx":0,"struct":1}}"#,
                r#"{"axiom":{"name":1,"levelParams":[],"type":0,"isUnsafe":false}}"#,
                r#"{"axiom":{"name":3,"levelParams":[],"type":0,"isUnsafe":false}}"#,
                &format!(
                    r#"{{"thm":{{"name":4,"levelParams":[],"type":0,"value":{val_expr},"all":[4]}}}}"#
                ),
            ],
            &["T"],
        )
    };
    let proof_t = parse(
        &[
            r#"{"in":1,"str":{"pre":0,"str":"T"}}"#,
            r#"{"ie":0,"sort":0}"#,
            r#"{"thm":{"name":1,"levelParams":[],"type":0,"value":0,"all":[1]}}"#,
        ],
        &["T"],
    );
    for expr_id in 1..=11 {
        assert!(
            compare_exports(&proof_t, &make_sorry_pos(expr_id, true)).is_ok(),
            "sorryAx at expr {expr_id} must be recognized"
        );
        assert_eq!(
            compare_exports(&proof_t, &make_sorry_pos(expr_id, false))
                .unwrap_err()
                .kind(),
            CompareErrorKind::StatementNotAHole,
            "missing sorryAx at expr {expr_id} must reject"
        );
    }

    // 2. Statement closure reaches a mutated `def` via EVERY expr sub-edge
    // and declaration edge (`app.fn/arg`, `lam.ty/body`, `forall.ty/body`,
    // `let.ty/val/body`, `proj.typeName/struct`, `natVal -> Nat`,
    // `strVal -> Char.ofNat & String.ofList`, `def.val`, `opaque.val`, `rec.rhs`).
    let build_edge = |is_stmt: bool, root_ty: usize, mut_which: &str| {
        let mut ls = vec![
            r#"{"in":1,"str":{"pre":0,"str":"sorryAx"}}"#.to_string(),
            r#"{"in":2,"str":{"pre":0,"str":"x"}}"#.into(),
            r#"{"in":3,"str":{"pre":0,"str":"Nat"}}"#.into(),
            r#"{"in":4,"str":{"pre":0,"str":"Char"}}"#.into(),
            r#"{"in":5,"str":{"pre":4,"str":"ofNat"}}"#.into(),
            r#"{"in":6,"str":{"pre":0,"str":"String"}}"#.into(),
            r#"{"in":7,"str":{"pre":6,"str":"ofList"}}"#.into(),
            r#"{"in":8,"str":{"pre":0,"str":"Bad"}}"#.into(),
            r#"{"in":9,"str":{"pre":0,"str":"Op"}}"#.into(),
            r#"{"in":10,"str":{"pre":0,"str":"I"}}"#.into(),
            r#"{"in":11,"str":{"pre":10,"str":"c"}}"#.into(),
            r#"{"in":12,"str":{"pre":10,"str":"rec"}}"#.into(),
            r#"{"in":13,"str":{"pre":0,"str":"T"}}"#.into(),
            r#"{"in":14,"str":{"pre":0,"str":"Alt"}}"#.into(),
            r#"{"in":15,"str":{"pre":0,"str":"DefWrap"}}"#.into(),
            r#"{"in":16,"str":{"pre":0,"str":"Empty"}}"#.into(),
            r#"{"in":17,"str":{"pre":16,"str":"rec"}}"#.into(),
            r#"{"ie":0,"sort":0}"#.into(),
            r#"{"ie":1,"const":{"name":1,"us":[]}}"#.into(),
            r#"{"ie":2,"const":{"name":8,"us":[]}}"#.into(),
            r#"{"ie":3,"const":{"name":14,"us":[]}}"#.into(),
            r#"{"ie":4,"app":{"fn":2,"arg":0}}"#.into(),
            r#"{"ie":5,"app":{"fn":0,"arg":2}}"#.into(),
            r#"{"ie":6,"lam":{"name":2,"type":2,"body":0,"binderInfo":"default"}}"#.into(),
            r#"{"ie":7,"lam":{"name":2,"type":0,"body":2,"binderInfo":"default"}}"#.into(),
            r#"{"ie":8,"forallE":{"name":2,"type":2,"body":0,"binderInfo":"default"}}"#.into(),
            r#"{"ie":9,"forallE":{"name":2,"type":0,"body":2,"binderInfo":"default"}}"#.into(),
            r#"{"ie":10,"letE":{"name":2,"type":2,"value":0,"body":0,"nondep":false}}"#.into(),
            r#"{"ie":11,"letE":{"name":2,"type":0,"value":2,"body":0,"nondep":false}}"#.into(),
            r#"{"ie":12,"letE":{"name":2,"type":0,"value":0,"body":2,"nondep":false}}"#.into(),
            r#"{"ie":13,"proj":{"typeName":8,"idx":0,"struct":0}}"#.into(),
            r#"{"ie":14,"proj":{"typeName":14,"idx":0,"struct":2}}"#.into(),
            r#"{"ie":15,"natVal":"7"}"#.into(),
            r#"{"ie":16,"strVal":"s"}"#.into(),
            r#"{"ie":17,"const":{"name":9,"us":[]}}"#.into(),
            r#"{"ie":18,"const":{"name":10,"us":[]}}"#.into(),
            r#"{"ie":19,"const":{"name":15,"us":[]}}"#.into(),
            r#"{"ie":20,"const":{"name":16,"us":[]}}"#.into(),
            r#"{"axiom":{"name":1,"levelParams":[],"type":0,"isUnsafe":false}}"#.into(),
            r#"{"axiom":{"name":14,"levelParams":[],"type":0,"isUnsafe":false}}"#.into(),
        ];
        let v_for = |name: &str| if is_stmt && mut_which == name { 3 } else { 0 };
        ls.push(format!(r#"{{"def":{{"name":3,"levelParams":[],"type":0,"value":{},"hints":"opaque","safety":"safe","all":[3]}}}}"#, v_for("Nat")));
        ls.push(format!(r#"{{"def":{{"name":5,"levelParams":[],"type":0,"value":{},"hints":"opaque","safety":"safe","all":[5]}}}}"#, v_for("Char.ofNat")));
        ls.push(format!(r#"{{"def":{{"name":7,"levelParams":[],"type":0,"value":{},"hints":"opaque","safety":"safe","all":[7]}}}}"#, v_for("String.ofList")));
        ls.push(format!(r#"{{"def":{{"name":8,"levelParams":[],"type":0,"value":{},"hints":"opaque","safety":"safe","all":[8]}}}}"#, v_for("Bad")));
        ls.push(r#"{"def":{"name":15,"levelParams":[],"type":0,"value":2,"hints":"opaque","safety":"safe","all":[15]}}"#.into());
        ls.push(r#"{"opaque":{"name":9,"levelParams":[],"type":0,"value":2,"all":[9],"isUnsafe":false}}"#.into());
        ls.push(r#"{"inductive":{"types":[{"name":10,"levelParams":[],"type":0,"numParams":0,"numIndices":0,"all":[10],"ctors":[11],"numNested":0,"isRec":false,"isReflexive":false,"isUnsafe":false}],"ctors":[{"name":11,"levelParams":[],"type":0,"induct":10,"cidx":0,"numParams":0,"numFields":0,"isUnsafe":false}],"recs":[{"name":12,"levelParams":[],"type":0,"all":[10],"numParams":0,"numIndices":0,"numMotives":1,"numMinors":1,"rules":[{"ctor":11,"nfields":0,"rhs":2}],"k":false,"isUnsafe":false}]}}"#.into());
        ls.push(format!(
            r#"{{"inductive":{{"types":[{{"name":16,"levelParams":[],"type":0,"numParams":0,"numIndices":0,"all":[16],"ctors":[],"numNested":0,"isRec":false,"isReflexive":false,"isUnsafe":false}}],"ctors":[],"recs":[{{"name":17,"levelParams":[],"type":{},"all":[16],"numParams":0,"numIndices":0,"numMotives":1,"numMinors":0,"rules":[],"k":false,"isUnsafe":false}}]}}}}"#,
            v_for("Empty.rec")
        ));
        let val = if is_stmt { 1 } else { 0 };
        ls.push(format!(
            r#"{{"thm":{{"name":13,"levelParams":[],"type":{root_ty},"value":{val},"all":[13]}}}}"#
        ));
        parse_owned(&ls, &["T"])
    };
    let edge_cases: &[(usize, &str, CompareErrorKind)] = &[
        (4, "Bad", CompareErrorKind::DefValueMismatch),
        (5, "Bad", CompareErrorKind::DefValueMismatch),
        (6, "Bad", CompareErrorKind::DefValueMismatch),
        (7, "Bad", CompareErrorKind::DefValueMismatch),
        (8, "Bad", CompareErrorKind::DefValueMismatch),
        (9, "Bad", CompareErrorKind::DefValueMismatch),
        (10, "Bad", CompareErrorKind::DefValueMismatch),
        (11, "Bad", CompareErrorKind::DefValueMismatch),
        (12, "Bad", CompareErrorKind::DefValueMismatch),
        (13, "Bad", CompareErrorKind::DefValueMismatch),
        (14, "Bad", CompareErrorKind::DefValueMismatch),
        (15, "Nat", CompareErrorKind::DefValueMismatch),
        (16, "Char.ofNat", CompareErrorKind::DefValueMismatch),
        (16, "String.ofList", CompareErrorKind::DefValueMismatch),
        (17, "Bad", CompareErrorKind::DefValueMismatch),
        (18, "Bad", CompareErrorKind::DefValueMismatch),
        (19, "Bad", CompareErrorKind::DefValueMismatch),
        (20, "Empty.rec", CompareErrorKind::DepTypeMismatch),
    ];
    for &(root_ty, target_dep, want_kind) in edge_cases {
        let ep = build_edge(false, root_ty, target_dep);
        let es_ok = build_edge(true, root_ty, "");
        assert!(
            compare_exports(&ep, &es_ok).is_ok(),
            "control failed for root_ty={root_ty} dep={target_dep}"
        );
        let es_bad = build_edge(true, root_ty, target_dep);
        let err = compare_exports(&ep, &es_bad).unwrap_err();
        assert_eq!(err.kind(), want_kind);
        assert_eq!(err.subject().unwrap().as_str(), target_dep);
    }
}

#[test]
fn multi_target_error_attribution_and_verified_shared_skip() {
    // 1. Two targets `[T1, T2]`: `T1` depends on `D_ok` (matches) and `T2`
    // depends on `D_bad` (value differs). Proof assigns `in:2 = D_ok, in:3 = D_bad`
    // while Statement swaps `in:2 = D_bad, in:3 = D_ok`, ensuring `verified_shared`
    // is indexed by `JointNameId` (not raw side-local `NameId`) and that the
    // error reports `target() == "T2"` and `subject() == "D_bad"`.
    let proof = parse(
        &[
            r#"{"in":1,"str":{"pre":0,"str":"Alt"}}"#,
            r#"{"in":2,"str":{"pre":0,"str":"D_ok"}}"#,
            r#"{"in":3,"str":{"pre":0,"str":"D_bad"}}"#,
            r#"{"in":4,"str":{"pre":0,"str":"T1"}}"#,
            r#"{"in":5,"str":{"pre":0,"str":"T2"}}"#,
            r#"{"ie":0,"sort":0}"#,
            r#"{"ie":1,"const":{"name":1,"us":[]}}"#,
            r#"{"ie":2,"const":{"name":2,"us":[]}}"#,
            r#"{"ie":3,"const":{"name":3,"us":[]}}"#,
            r#"{"axiom":{"name":1,"levelParams":[],"type":0,"isUnsafe":false}}"#,
            r#"{"def":{"name":2,"levelParams":[],"type":0,"value":0,"hints":"opaque","safety":"safe","all":[2]}}"#,
            r#"{"def":{"name":3,"levelParams":[],"type":0,"value":0,"hints":"opaque","safety":"safe","all":[3]}}"#,
            r#"{"thm":{"name":4,"levelParams":[],"type":2,"value":0,"all":[4]}}"#,
            r#"{"thm":{"name":5,"levelParams":[],"type":3,"value":0,"all":[5]}}"#,
        ],
        &["T1", "T2"],
    );
    let stmt = parse(
        &[
            r#"{"in":1,"str":{"pre":0,"str":"sorryAx"}}"#,
            r#"{"in":2,"str":{"pre":0,"str":"D_bad"}}"#,
            r#"{"in":3,"str":{"pre":0,"str":"D_ok"}}"#,
            r#"{"in":4,"str":{"pre":0,"str":"Alt"}}"#,
            r#"{"in":5,"str":{"pre":0,"str":"T1"}}"#,
            r#"{"in":6,"str":{"pre":0,"str":"T2"}}"#,
            r#"{"ie":0,"sort":0}"#,
            r#"{"ie":1,"const":{"name":1,"us":[]}}"#,
            r#"{"ie":2,"const":{"name":2,"us":[]}}"#,
            r#"{"ie":3,"const":{"name":3,"us":[]}}"#,
            r#"{"ie":4,"const":{"name":4,"us":[]}}"#,
            r#"{"axiom":{"name":1,"levelParams":[],"type":0,"isUnsafe":false}}"#,
            r#"{"axiom":{"name":4,"levelParams":[],"type":0,"isUnsafe":false}}"#,
            r#"{"def":{"name":2,"levelParams":[],"type":0,"value":4,"hints":"opaque","safety":"safe","all":[2]}}"#,
            r#"{"def":{"name":3,"levelParams":[],"type":0,"value":0,"hints":"opaque","safety":"safe","all":[3]}}"#,
            r#"{"thm":{"name":5,"levelParams":[],"type":3,"value":1,"all":[5]}}"#,
            r#"{"thm":{"name":6,"levelParams":[],"type":2,"value":1,"all":[6]}}"#,
        ],
        &["T1", "T2"],
    );
    let err = compare_exports(&proof, &stmt).unwrap_err();
    assert_eq!(err.kind(), CompareErrorKind::DefValueMismatch);
    assert_eq!(err.target().unwrap().as_str(), "T2");
    assert_eq!(err.subject().unwrap().as_str(), "D_bad");
    assert!(err.to_string().contains("target T2"));
    assert!(err.to_string().contains("subject D_bad"));

    // 2. Two targets `[T1, T2]` sharing a parametric `def SharedParam`: the
    // second target skips re-comparing `SharedParam` (strictly fewer steps than
    // twice a single target) while still reporting `compared_dep_count() == 1`.
    let build_shared = |is_stmt: bool| {
        let val = if is_stmt { 1 } else { 0 };
        parse(
            &[
                r#"{"in":1,"str":{"pre":0,"str":"sorryAx"}}"#,
                r#"{"in":2,"str":{"pre":0,"str":"u"}}"#,
                r#"{"in":3,"str":{"pre":0,"str":"SharedParam"}}"#,
                r#"{"in":4,"str":{"pre":0,"str":"T1"}}"#,
                r#"{"in":5,"str":{"pre":0,"str":"T2"}}"#,
                r#"{"il":1,"param":2}"#,
                r#"{"ie":0,"sort":0}"#,
                r#"{"ie":1,"const":{"name":1,"us":[]}}"#,
                r#"{"ie":2,"sort":1}"#,
                r#"{"ie":3,"app":{"fn":2,"arg":2}}"#,
                r#"{"ie":4,"app":{"fn":3,"arg":3}}"#,
                r#"{"ie":5,"app":{"fn":4,"arg":4}}"#,
                r#"{"ie":6,"const":{"name":3,"us":[0]}}"#,
                r#"{"axiom":{"name":1,"levelParams":[],"type":0,"isUnsafe":false}}"#,
                r#"{"def":{"name":3,"levelParams":[2],"type":2,"value":5,"hints":"opaque","safety":"safe","all":[3]}}"#,
                &format!(
                    r#"{{"thm":{{"name":4,"levelParams":[],"type":6,"value":{val},"all":[4]}}}}"#
                ),
                &format!(
                    r#"{{"thm":{{"name":5,"levelParams":[],"type":6,"value":{val},"all":[5]}}}}"#
                ),
            ],
            &["T1", "T2"],
        )
    };
    let sp = build_shared(false);
    let ss = build_shared(true);
    let single = compare_export_targets(&sp, &ss, &["T1"]).expect("single match");
    let both = compare_exports(&sp, &ss).expect("both match");
    assert_eq!(both.targets().len(), 2);
    assert_eq!(both.targets()[0].compared_dep_count(), 1);
    assert_eq!(both.targets()[1].compared_dep_count(), 1);
    assert_eq!(
        both.expr_comparison_steps(),
        single.expr_comparison_steps(),
        "expected verified_shared skip to avoid re-comparing SharedParam: both={} single={}",
        both.expr_comparison_steps(),
        single.expr_comparison_steps()
    );
}

#[test]
fn compare_handoff_valid_missing_statement_and_tampered_statement() {
    let dir = TempDirGuard(unique_temp_dir("handoff"));
    let proof_bytes = build_export_bytes(&[
        r#"{"in":1,"str":{"pre":0,"str":"T"}}"#,
        r#"{"in":2,"str":{"pre":0,"str":"Z"}}"#,
        r#"{"ie":0,"sort":0}"#,
        r#"{"thm":{"name":1,"levelParams":[],"type":0,"value":0,"all":[1]}}"#,
    ]);
    let stmt_bytes = build_export_bytes(&[
        r#"{"in":1,"str":{"pre":0,"str":"sorryAx"}}"#,
        r#"{"in":2,"str":{"pre":0,"str":"T"}}"#,
        r#"{"ie":0,"sort":0}"#,
        r#"{"ie":1,"const":{"name":1,"us":[]}}"#,
        r#"{"axiom":{"name":1,"levelParams":[],"type":0,"isUnsafe":false}}"#,
        r#"{"thm":{"name":2,"levelParams":[],"type":0,"value":1,"all":[2]}}"#,
    ]);

    // 1. Sealed dual bundle -> `AllManifestTargets` + `Match`.
    let sealed_dual = dir.0.join("sealed-dual");
    let chk_dir = dir.0.join("chk-dual");
    fs::create_dir(&sealed_dual).expect("mkdir sealed-dual");
    fs::create_dir(&chk_dir).expect("mkdir chk-dual");
    let sealed = seal_export_bundle(&SealBundleRequest {
        output_dir: &sealed_dual,
        proof_filename: "proof.ndjson",
        proof_bytes: &proof_bytes,
        statement: Some(("statement.ndjson", &stmt_bytes)),
        targets: &["T"],
        rewrite_spans: None,
        source_sha256: sha256(b"theorem T : Prop := by trivial\n"),
        exporter_sha256: sha256(b"exporter"),
        compile_job_id: 1,
        limits: ExportLimits::default(),
    })
    .expect("seal dual");
    let handoff = open_for_check(
        &sealed.manifest_path,
        &sealed_dual,
        &chk_dir,
        sealed.seal_digest,
        ExportLimits::default(),
    )
    .expect("open dual");
    let cmp = compare_handoff(&handoff, ExportLimits::default()).expect("compare handoff");
    assert_eq!(cmp.scope(), ComparisonScope::AllManifestTargets);
    assert_eq!(cmp.targets().len(), 1);
    assert_eq!(cmp.targets()[0].outcome(), CompareOutcome::Match);

    // 2. Tamper with the statement copy inside CheckedHandoff -> single-pass
    // load rejects with `ExportLoad(DigestMismatch)` attributed to `statement:`.
    let stmt_copy = handoff.statement_path().expect("stmt path").to_path_buf();
    let mut tampered = stmt_bytes.clone();
    assert!(tampered.ends_with(b"\n"));
    let replace_at = tampered
        .windows(7)
        .position(|w| w == b"sorryAx")
        .expect("sorryAx present");
    tampered[replace_at] = b'S';
    fs::remove_file(&stmt_copy).expect("unlink readonly stmt copy");
    fs::write(&stmt_copy, &tampered).expect("write tampered stmt copy");
    let err_tamper = compare_handoff(&handoff, ExportLimits::default()).unwrap_err();
    assert_eq!(
        err_tamper.kind(),
        CompareErrorKind::ExportLoad(ExportLoadErrorKind::DigestMismatch)
    );
    assert!(
        err_tamper.message().starts_with("statement: "),
        "expected statement attribution, got {:?}",
        err_tamper.message()
    );

    // 2b. Tamper with the proof copy inside a fresh CheckedHandoff -> rejects
    // with `ExportLoad(DigestMismatch)` attributed to `proof:`.
    let chk_proof_dir = dir.0.join("chk-proof-tamper");
    fs::create_dir(&chk_proof_dir).expect("mkdir chk-proof-tamper");
    let handoff_p = open_for_check(
        &sealed.manifest_path,
        &sealed_dual,
        &chk_proof_dir,
        sealed.seal_digest,
        ExportLimits::default(),
    )
    .expect("open dual for proof tamper");
    let proof_copy = handoff_p.proof_path().to_path_buf();
    let mut tampered_p = proof_bytes.clone();
    let p_at = tampered_p
        .windows(3)
        .position(|w| w == b"\"Z\"")
        .expect("\"Z\" present");
    tampered_p[p_at + 1] = b'Y';
    fs::remove_file(&proof_copy).expect("unlink readonly proof copy");
    fs::write(&proof_copy, &tampered_p).expect("write tampered proof copy");
    let err_p_tamper = compare_handoff(&handoff_p, ExportLimits::default()).unwrap_err();
    assert_eq!(
        err_p_tamper.kind(),
        CompareErrorKind::ExportLoad(ExportLoadErrorKind::DigestMismatch)
    );
    assert!(
        err_p_tamper.message().starts_with("proof: "),
        "expected proof attribution, got {:?}",
        err_p_tamper.message()
    );

    // 3. Proof-only sealed bundle -> `MissingStatementExport`.
    let sealed_single = dir.0.join("sealed-single");
    let chk_single = dir.0.join("chk-single");
    fs::create_dir(&sealed_single).expect("mkdir sealed-single");
    fs::create_dir(&chk_single).expect("mkdir chk-single");
    let single = seal_export_bundle(&SealBundleRequest {
        output_dir: &sealed_single,
        proof_filename: "proof.ndjson",
        proof_bytes: &proof_bytes,
        statement: None,
        targets: &["T"],
        rewrite_spans: None,
        source_sha256: sha256(b"theorem T : Prop := by trivial\n"),
        exporter_sha256: sha256(b"exporter"),
        compile_job_id: 2,
        limits: ExportLimits::default(),
    })
    .expect("seal single");
    let handoff_single = open_for_check(
        &single.manifest_path,
        &sealed_single,
        &chk_single,
        single.seal_digest,
        ExportLimits::default(),
    )
    .expect("open single");
    assert_eq!(
        compare_handoff(&handoff_single, ExportLimits::default())
            .unwrap_err()
            .kind(),
        CompareErrorKind::MissingStatementExport
    );
}
