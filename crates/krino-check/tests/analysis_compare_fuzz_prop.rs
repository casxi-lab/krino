#![forbid(unsafe_code)]

//! Deterministic fixed-seed fuzz tests, alpha-invariance and single-point
//! sensitivity property tests, exhaustive Unicode safe-render table checks,
//! worst-case complexity boundary checks, and synthetic dual-side large-export
//! memory verification for proof-side axiom analysis, statement comparison,
//! and minimal proposition rendering (`krino_check::{analyze, compare, render}`).

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::Cursor;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use krino_check::analyze::{
    ALL_ANALYSIS_ERROR_KINDS, AnalysisErrorKind, analyze_export, analyze_export_targets,
    analyze_handoff_proof,
};
use krino_check::compare::{
    ALL_COMPARE_ERROR_KINDS, CompareErrorKind, CompareOutcome, compare_export_targets,
    compare_exports, compare_handoff,
};
use krino_check::export::{
    ExportErrorKind, ExportLimits, ExportLoadErrorKind, NameComponent, NameId, ParsedExport,
    parse_export_stream,
};
use krino_check::header::HeaderErrorKind;
use krino_check::render::{
    MAX_RENDERED_NAME_CHARS, MAX_RENDERED_PROPOSITION_CHARS, RenderErrorKind, is_display_id_shaped,
    is_display_unsafe_char, render_name_bounded, render_name_components_bounded,
    render_target_proposition,
};
use krino_check::seal::{SealBundleRequest, open_for_check, seal_export_bundle};
use krino_check::sha256::sha256;
use krino_check::whitelist::{
    EXPORTER_NAME, EXPORTER_VERSION, FORMAT_VERSION, LEAN_GITHASH, LEAN_VERSION,
};

const ANALYSIS_FUZZ_SEED: u64 = 0x4B52_494E_4F5F_414E;
const ANALYSIS_FUZZ_ITERATIONS: usize = 1_024;
const COMPARE_FUZZ_SEED: u64 = 0x4B52_494E_4F5F_434D;
const COMPARE_FUZZ_ITERATIONS: usize = 2_048;
const PROPERTY_SEED: u64 = 0x4B52_494E_4F5F_5052;
const PROPERTY_TRIALS: usize = 256;
const RENDER_FUZZ_SEED: u64 = 0x4B52_494E_4F5F_524E;
const RENDER_FUZZ_ITERATIONS: usize = 5_000;

struct SplitMix64 {
    state: u64,
}

impl SplitMix64 {
    fn new(seed: u64) -> Self {
        Self { state: seed }
    }
    fn next_u64(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.state;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }
    fn next_usize(&mut self, bound: usize) -> usize {
        (self.next_u64() as usize) % bound
    }
    fn next_bool(&mut self) -> bool {
        (self.next_u64() & 1) == 1
    }
}

struct TempDir(PathBuf);

impl TempDir {
    fn new(prefix: &str) -> Self {
        static COUNTER: AtomicU64 = AtomicU64::new(0);
        let pid = std::process::id();
        for _ in 0..1024 {
            let seq = COUNTER.fetch_add(1, Ordering::Relaxed);
            let p = std::env::temp_dir().join(format!("{prefix}-{pid}-{seq}"));
            match fs::create_dir(&p) {
                Ok(()) => return Self(p),
                Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => continue,
                Err(e) => panic!("failed to create temp dir {}: {e}", p.display()),
            }
        }
        panic!("failed to allocate unique temp dir");
    }
    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn header_line() -> String {
    format!(
        r#"{{"meta":{{"exporter":{{"name":"{EXPORTER_NAME}","version":"{EXPORTER_VERSION}"}},"format":{{"version":"{FORMAT_VERSION}"}},"lean":{{"version":"{LEAN_VERSION}","githash":"{LEAN_GITHASH}"}}}}}}"#
    )
}

fn build_bytes(lines: &[String]) -> Vec<u8> {
    let mut out = header_line();
    out.push('\n');
    for line in lines {
        out.push_str(line);
        out.push('\n');
    }
    out.into_bytes()
}

fn parse_lines(lines: &[String], targets: &[&str]) -> ParsedExport {
    parse_export_stream(
        &mut Cursor::new(build_bytes(lines)),
        targets,
        ExportLimits::default(),
    )
    .expect("synthetic export should parse")
}

/// Parameters controlling generation of a rich randomized format 3.1.0 export
/// pair containing `def`, `opaque`, `thm`, `inductive`, `quot`, `axiom`,
/// `natVal`, `strVal`, `proj`, `letE`, `lam`, `forallE`, and 2 universe level
/// parameters (`u`, `v`).
struct GraphSpec {
    is_stmt: bool,
    pad_tables: usize,
    lp_u: String,
    lp_v: String,
    swap_def_lp_order: bool,
    dup_lp_on: Option<&'static str>,
    undecl_lp_on: Option<&'static str>,
    binder_names: [String; 3],
    binder_infos: [&'static str; 3],
    let_nondep: bool,
    non_semantic_all_extra: bool,
    target_kind_override: Option<&'static str>,
    stmt_is_hole: bool,
    target_lp_arity_extra: bool,
    target_type_flip: bool,
    target_const_rename: bool,
    nat_lit_flip: bool,
    str_lit_flip: bool,
    interior_step_flip: bool,
    dep_kind_flip: bool,
    dep_lp_arity_extra: bool,
    dep_type_flip: bool,
    def_val_flip: bool,
    def_hints: String,
    opaque_val_flip: bool,
    ind_mut: Option<usize>,
    quot_kind: &'static str,
    expr_shape_seed: u64,
}

impl GraphSpec {
    fn base(is_stmt: bool, seed: u64) -> Self {
        Self {
            is_stmt,
            pad_tables: 0,
            lp_u: "u".into(),
            lp_v: "v".into(),
            swap_def_lp_order: false,
            dup_lp_on: None,
            undecl_lp_on: None,
            binder_names: ["x".into(), "y".into(), "z".into()],
            binder_infos: ["default", "implicit", "strictImplicit"],
            let_nondep: false,
            non_semantic_all_extra: false,
            target_kind_override: None,
            stmt_is_hole: is_stmt,
            target_lp_arity_extra: false,
            target_type_flip: false,
            target_const_rename: false,
            nat_lit_flip: false,
            str_lit_flip: false,
            interior_step_flip: false,
            dep_kind_flip: false,
            dep_lp_arity_extra: false,
            dep_type_flip: false,
            def_val_flip: false,
            def_hints: r#"{"regular":2}"#.into(),
            opaque_val_flip: false,
            ind_mut: None,
            quot_kind: "type",
            expr_shape_seed: seed,
        }
    }

    fn build_lines(&self) -> Vec<String> {
        let mut rng = SplitMix64::new(self.expr_shape_seed);
        let mut lines = Vec::new();
        let mut next_n = 1usize;
        let mut push_str_name = |pre: usize, s: &str| -> usize {
            let id = next_n;
            next_n += 1;
            lines.push(format!(
                r#"{{"in":{id},"str":{{"pre":{pre},"str":"{s}"}}}}"#
            ));
            id
        };

        // Optional table-index padding so proof and statement use distinct IDs.
        for i in 0..self.pad_tables {
            let _ = push_str_name(0, &format!("PadN{i}"));
        }

        let n_sorry = push_str_name(0, "sorryAx");
        let n_u = push_str_name(0, &self.lp_u);
        let n_v = push_str_name(0, &self.lp_v);
        let n_w = push_str_name(0, "w_extra");
        let n_b0 = push_str_name(0, &self.binder_names[0]);
        let n_b1 = push_str_name(0, &self.binder_names[1]);
        let n_b2 = push_str_name(0, &self.binder_names[2]);
        let n_nat = push_str_name(0, "Nat");
        let n_char = push_str_name(0, "Char");
        let n_char_of_nat = push_str_name(n_char, "ofNat");
        let n_string = push_str_name(0, "String");
        let n_string_of_list = push_str_name(n_string, "ofList");
        let n_ax = push_str_name(0, "BaseAx");
        let n_alt = push_str_name(0, "AltAx");
        let n_def = push_str_name(0, "DepDef");
        let n_opq = push_str_name(0, "DepOpq");
        let n_quot = push_str_name(0, "DepQuot");
        let n_thm = push_str_name(0, "DepThm");
        let n_ind = push_str_name(0, "DepInd");
        let n_ctor = push_str_name(n_ind, "mk");
        let n_rec = push_str_name(n_ind, "rec");
        let n_target = push_str_name(0, "TargetThm");

        // Universe levels.
        let mut next_l = 1usize;
        for _ in 0..self.pad_tables {
            lines.push(format!(r#"{{"il":{next_l},"succ":0}}"#));
            next_l += 1;
        }
        let l_u = next_l;
        lines.push(format!(r#"{{"il":{l_u},"param":{n_u}}}"#));
        next_l += 1;
        let l_v = next_l;
        lines.push(format!(r#"{{"il":{l_v},"param":{n_v}}}"#));
        next_l += 1;
        let l_w = next_l;
        lines.push(format!(r#"{{"il":{l_w},"param":{n_w}}}"#));
        next_l += 1;
        let l_su = next_l;
        lines.push(format!(r#"{{"il":{l_su},"succ":{l_u}}}"#));
        next_l += 1;
        let l_max = next_l;
        lines.push(format!(r#"{{"il":{l_max},"max":[{l_su},{l_v}]}}"#));
        next_l += 1;
        let l_imax = next_l;
        lines.push(format!(r#"{{"il":{l_imax},"imax":[{l_u},{l_max}]}}"#));
        next_l += 1;
        let l_one = next_l;
        lines.push(format!(r#"{{"il":{l_one},"succ":0}}"#));

        // Expressions.
        let mut next_e = 0usize;
        let e_prop = next_e;
        lines.push(format!(r#"{{"ie":{e_prop},"sort":0}}"#));
        next_e += 1;
        for _ in 0..self.pad_tables {
            lines.push(format!(r#"{{"ie":{next_e},"sort":{l_one}}}"#));
            next_e += 1;
        }
        let e_sorry = next_e;
        lines.push(format!(
            r#"{{"ie":{e_sorry},"const":{{"name":{n_sorry},"us":[]}}}}"#
        ));
        next_e += 1;
        let e_ax = next_e;
        lines.push(format!(
            r#"{{"ie":{e_ax},"const":{{"name":{n_ax},"us":[]}}}}"#
        ));
        next_e += 1;
        let e_alt = next_e;
        lines.push(format!(
            r#"{{"ie":{e_alt},"const":{{"name":{n_alt},"us":[]}}}}"#
        ));
        next_e += 1;
        let e_bvar0 = next_e;
        lines.push(format!(r#"{{"ie":{e_bvar0},"bvar":0}}"#));
        next_e += 1;
        let e_sort_imax = next_e;
        lines.push(format!(r#"{{"ie":{e_sort_imax},"sort":{l_imax}}}"#));
        next_e += 1;
        let e_sort_w = next_e;
        lines.push(format!(r#"{{"ie":{e_sort_w},"sort":{l_w}}}"#));
        next_e += 1;
        let e_nat_lit = next_e;
        let base_lit_n = 10 + rng.next_usize(900);
        let lit_n = if self.nat_lit_flip {
            base_lit_n + 1000
        } else {
            base_lit_n
        };
        lines.push(format!(r#"{{"ie":{e_nat_lit},"natVal":"{lit_n}"}}"#));
        next_e += 1;
        let e_str_lit = next_e;
        let base_lit_k = rng.next_usize(999);
        let lit_s = if self.str_lit_flip {
            format!("mut_{base_lit_k}")
        } else {
            format!("tok_{base_lit_k}")
        };
        lines.push(format!(r#"{{"ie":{e_str_lit},"strVal":"{lit_s}"}}"#));
        next_e += 1;
        let e_proj = next_e;
        lines.push(format!(
            r#"{{"ie":{e_proj},"proj":{{"typeName":{n_ind},"idx":0,"struct":{e_ax}}}}}"#
        ));
        next_e += 1;
        let e_def_ref = next_e;
        lines.push(format!(
            r#"{{"ie":{e_def_ref},"const":{{"name":{n_def},"us":[{l_one},0]}}}}"#
        ));
        next_e += 1;
        let e_opq_ref = next_e;
        lines.push(format!(
            r#"{{"ie":{e_opq_ref},"const":{{"name":{n_opq},"us":[]}}}}"#
        ));
        next_e += 1;
        let e_quot_ref = next_e;
        lines.push(format!(
            r#"{{"ie":{e_quot_ref},"const":{{"name":{n_quot},"us":[]}}}}"#
        ));
        next_e += 1;
        let e_thm_ref = next_e;
        lines.push(format!(
            r#"{{"ie":{e_thm_ref},"const":{{"name":{n_thm},"us":[]}}}}"#
        ));
        next_e += 1;
        let e_ctor_ref = next_e;
        lines.push(format!(
            r#"{{"ie":{e_ctor_ref},"const":{{"name":{n_ctor},"us":[]}}}}"#
        ));
        next_e += 1;

        // Randomized multi-depth expression DAG for `DepDef.value` (parametric
        // in `u`, `v`; rooted over `e_lam` / `e_let` so `u` vs `v` asymmetry is
        // always present and every trial exercises distinct random AST shapes).
        let e_lam = next_e;
        lines.push(format!(
            r#"{{"ie":{e_lam},"lam":{{"name":{n_b0},"type":{e_sort_imax},"body":{e_bvar0},"binderInfo":"{}"}}}}"#,
            self.binder_infos[0]
        ));
        next_e += 1;
        let e_let = next_e;
        lines.push(format!(
            r#"{{"ie":{e_let},"letE":{{"name":{n_b1},"type":{e_prop},"value":{e_lam},"body":{e_bvar0},"nondep":{}}}}}"#,
            self.let_nondep
        ));
        next_e += 1;
        let def_levels = [0usize, l_one, l_u, l_v, l_su, l_max, l_imax];
        let binder_pool = [n_b0, n_b1, n_b2];
        let mut def_pool = vec![e_let, e_prop, e_ax, e_sort_imax, e_nat_lit, e_str_lit];
        let def_steps = 3 + rng.next_usize(6);
        let mut e_def_body = e_let;
        for _ in 0..def_steps {
            let cur = next_e;
            let op = rng.next_usize(6);
            let a = def_pool[rng.next_usize(def_pool.len())];
            let b = def_pool[rng.next_usize(def_pool.len())];
            let bn = binder_pool[rng.next_usize(binder_pool.len())];
            let bi = self.binder_infos[rng.next_usize(self.binder_infos.len())];
            let use_bvar = rng.next_bool();
            let nondep = self.let_nondep ^ rng.next_bool();
            let lvl = def_levels[rng.next_usize(def_levels.len())];
            let lit_k = rng.next_usize(100_000);
            match op {
                0 => lines.push(format!(
                    r#"{{"ie":{cur},"app":{{"fn":{e_def_body},"arg":{a}}}}}"#
                )),
                1 => {
                    let body = if use_bvar { e_bvar0 } else { e_def_body };
                    lines.push(format!(
                        r#"{{"ie":{cur},"lam":{{"name":{bn},"type":{a},"body":{body},"binderInfo":"{bi}"}}}}"#
                    ));
                }
                2 => {
                    let body = if use_bvar { e_bvar0 } else { e_def_body };
                    lines.push(format!(
                        r#"{{"ie":{cur},"forallE":{{"name":{bn},"type":{a},"body":{body},"binderInfo":"{bi}"}}}}"#
                    ));
                }
                3 => {
                    let body = if use_bvar { e_bvar0 } else { e_def_body };
                    lines.push(format!(
                        r#"{{"ie":{cur},"letE":{{"name":{bn},"type":{a},"value":{b},"body":{body},"nondep":{nondep}}}}}"#
                    ));
                }
                4 => lines.push(format!(r#"{{"ie":{cur},"sort":{lvl}}}"#)),
                _ => {
                    if use_bvar {
                        lines.push(format!(r#"{{"ie":{cur},"natVal":"{lit_k}"}}"#));
                    } else {
                        lines.push(format!(r#"{{"ie":{cur},"strVal":"d_{lit_k}"}}"#));
                    }
                }
            }
            next_e += 1;
            def_pool.push(cur);
            e_def_body = cur;
        }
        // Always re-anchor `e_let` so `u`/`v` asymmetry cannot be shadowed away.
        let e_def_anchored = next_e;
        lines.push(format!(
            r#"{{"ie":{e_def_anchored},"app":{{"fn":{e_def_body},"arg":{e_let}}}}}"#
        ));
        next_e += 1;
        e_def_body = e_def_anchored;
        let e_def_body_alt = next_e;
        lines.push(format!(
            r#"{{"ie":{e_def_body_alt},"app":{{"fn":{e_def_body},"arg":{e_alt}}}}}"#
        ));
        next_e += 1;

        // Target theorem type: genuinely randomized multi-depth DAG incorporating
        // every dependency kind, `u`/`v` asymmetric `Sort(imax)`, `letE`, `lam`,
        // `forallE`, `proj`, `natVal`, and `strVal`.
        let e_const_slot = if self.target_const_rename {
            e_alt
        } else {
            e_ax
        };
        let deps_chain = [
            e_def_ref,
            e_opq_ref,
            e_quot_ref,
            e_thm_ref,
            e_ctor_ref,
            e_proj,
            e_nat_lit,
            e_str_lit,
            e_sort_imax,
            e_const_slot,
        ];
        let mut acc = e_ax;
        for &d in &deps_chain {
            let cur = next_e;
            lines.push(format!(r#"{{"ie":{cur},"app":{{"fn":{acc},"arg":{d}}}}}"#));
            next_e += 1;
            acc = cur;
        }
        let mut ty_pool = vec![
            acc,
            e_prop,
            e_ax,
            e_def_ref,
            e_opq_ref,
            e_quot_ref,
            e_thm_ref,
            e_ctor_ref,
            e_proj,
            e_nat_lit,
            e_str_lit,
            e_sort_imax,
        ];
        let ty_steps = 3 + rng.next_usize(6);
        let flip_idx = rng.next_usize(ty_steps);
        let mut ty_rand = acc;
        let mut ty_chain = acc;
        for step_i in 0..ty_steps {
            let cur = next_e;
            let op = rng.next_usize(7);
            let a = ty_pool[rng.next_usize(ty_pool.len())];
            let b = ty_pool[rng.next_usize(ty_pool.len())];
            let bn = binder_pool[rng.next_usize(binder_pool.len())];
            let bi = self.binder_infos[rng.next_usize(self.binder_infos.len())];
            let use_bvar = rng.next_bool();
            let nondep = self.let_nondep ^ rng.next_bool();
            let lvl = def_levels[rng.next_usize(def_levels.len())];
            let pidx = rng.next_usize(4);
            let lit_k = rng.next_usize(100_000);
            let do_flip = self.interior_step_flip && step_i == flip_idx;
            match op {
                0 => {
                    let arg = if do_flip { e_alt } else { a };
                    lines.push(format!(
                        r#"{{"ie":{cur},"app":{{"fn":{ty_rand},"arg":{arg}}}}}"#
                    ));
                }
                1 => {
                    let ty_a = if do_flip { e_alt } else { a };
                    let body = if use_bvar { e_bvar0 } else { ty_rand };
                    lines.push(format!(
                        r#"{{"ie":{cur},"lam":{{"name":{bn},"type":{ty_a},"body":{body},"binderInfo":"{bi}"}}}}"#
                    ));
                }
                2 => {
                    let ty_a = if do_flip { e_alt } else { a };
                    let body = if use_bvar { e_bvar0 } else { ty_rand };
                    lines.push(format!(
                        r#"{{"ie":{cur},"forallE":{{"name":{bn},"type":{ty_a},"body":{body},"binderInfo":"{bi}"}}}}"#
                    ));
                }
                3 => {
                    let val_b = if do_flip { e_alt } else { b };
                    let body = if use_bvar { e_bvar0 } else { ty_rand };
                    lines.push(format!(
                        r#"{{"ie":{cur},"letE":{{"name":{bn},"type":{a},"value":{val_b},"body":{body},"nondep":{nondep}}}}}"#
                    ));
                }
                4 => {
                    let idx_val = if do_flip { pidx + 1 } else { pidx };
                    lines.push(format!(
                        r#"{{"ie":{cur},"proj":{{"typeName":{n_ind},"idx":{idx_val},"struct":{a}}}}}"#
                    ));
                }
                5 => {
                    let lvl_val = if do_flip {
                        if lvl == 0 { l_one } else { 0 }
                    } else {
                        lvl
                    };
                    lines.push(format!(r#"{{"ie":{cur},"sort":{lvl_val}}}"#));
                }
                _ => {
                    let lit_val = if do_flip { lit_k + 1 } else { lit_k };
                    if use_bvar {
                        lines.push(format!(r#"{{"ie":{cur},"natVal":"{lit_val}"}}"#));
                    } else {
                        lines.push(format!(r#"{{"ie":{cur},"strVal":"t_{lit_val}"}}"#));
                    }
                }
            }
            next_e += 1;
            ty_pool.push(cur);
            ty_rand = cur;
            // Chain every step into `ty_chain` so every interior step remains
            // reachable from `TargetThm.type` even if a later step emits a leaf.
            let chained = next_e;
            lines.push(format!(
                r#"{{"ie":{chained},"app":{{"fn":{ty_chain},"arg":{cur}}}}}"#
            ));
            next_e += 1;
            ty_chain = chained;
        }
        // Anchor all required deps, `letE` (`nondep`), and the full randomized
        // step chain into `TargetThm.type`.
        let e_target_let = next_e;
        lines.push(format!(
            r#"{{"ie":{e_target_let},"letE":{{"name":{n_b1},"type":{e_sort_imax},"value":{acc},"body":{ty_chain},"nondep":{}}}}}"#,
            self.let_nondep
        ));
        next_e += 1;
        let e_target_ty = next_e;
        lines.push(format!(
            r#"{{"ie":{e_target_ty},"forallE":{{"name":{n_b2},"type":{e_prop},"body":{e_target_let},"binderInfo":"{}"}}}}"#,
            self.binder_infos[2]
        ));
        next_e += 1;
        let e_target_ty_alt = next_e;
        lines.push(format!(
            r#"{{"ie":{e_target_ty_alt},"forallE":{{"name":{n_b2},"type":{e_alt},"body":{e_target_let},"binderInfo":"{}"}}}}"#,
            self.binder_infos[2]
        ));

        // Base axioms & implicit literal constants.
        for cid in [n_sorry, n_nat, n_char_of_nat, n_string_of_list, n_ax, n_alt] {
            lines.push(format!(
                r#"{{"axiom":{{"name":{cid},"levelParams":[],"type":{e_prop},"isUnsafe":false}}}}"#
            ));
        }

        // DepDef (2 level params, hints, value, optional non-semantic `all`).
        let def_lps = if self.dup_lp_on == Some("DepDef") {
            format!("[{n_u},{n_u}]")
        } else if self.swap_def_lp_order {
            format!("[{n_v},{n_u}]")
        } else {
            format!("[{n_u},{n_v}]")
        };
        let def_val = if self.undecl_lp_on == Some("DepDef") {
            e_sort_w
        } else if self.def_val_flip {
            e_def_body_alt
        } else {
            e_def_body
        };
        let def_all = if self.non_semantic_all_extra {
            format!("[{n_def},{n_ax}]")
        } else {
            format!("[{n_def}]")
        };
        lines.push(format!(
            r#"{{"def":{{"name":{n_def},"levelParams":{def_lps},"type":{e_prop},"value":{def_val},"hints":{},"safety":"safe","all":{def_all}}}}}"#,
            self.def_hints
        ));

        // DepOpq (with optional kind / lp-arity / type / value mutations).
        let opq_lps = if self.dep_lp_arity_extra {
            format!("[{n_u}]")
        } else {
            "[]".into()
        };
        let opq_ty = if self.dep_type_flip { e_alt } else { e_prop };
        let opq_val = if self.opaque_val_flip { e_alt } else { e_ax };
        let opq_all = if self.non_semantic_all_extra {
            format!("[{n_opq},{n_alt}]")
        } else {
            format!("[{n_opq}]")
        };
        if self.dep_kind_flip {
            lines.push(format!(
                r#"{{"axiom":{{"name":{n_opq},"levelParams":{opq_lps},"type":{opq_ty},"isUnsafe":false}}}}"#
            ));
        } else {
            lines.push(format!(
                r#"{{"opaque":{{"name":{n_opq},"levelParams":{opq_lps},"type":{opq_ty},"value":{opq_val},"all":{opq_all},"isUnsafe":false}}}}"#
            ));
        }

        // DepQuot.
        lines.push(format!(
            r#"{{"quot":{{"name":{n_quot},"levelParams":[],"type":{e_prop},"kind":"{}"}}}}"#,
            self.quot_kind
        ));

        // DepThm (statement comparison compares type only, ignoring value & `all`).
        let dthm_val = if self.is_stmt { e_sorry } else { e_ax };
        let dthm_all = if self.non_semantic_all_extra {
            format!("[{n_thm},{n_ax}]")
        } else {
            format!("[{n_thm}]")
        };
        lines.push(format!(
            r#"{{"thm":{{"name":{n_thm},"levelParams":[],"type":{e_prop},"value":{dthm_val},"all":{dthm_all}}}}}"#
        ));

        // DepInd block.
        let ind_is_rec = self.ind_mut == Some(0);
        let ctor_nfields = usize::from(self.ind_mut == Some(1));
        let rec_rhs = if self.ind_mut == Some(2) { e_alt } else { e_ax };
        let rec_k = self.ind_mut == Some(3);
        lines.push(format!(
            r#"{{"inductive":{{"types":[{{"name":{n_ind},"levelParams":[],"type":{e_prop},"numParams":0,"numIndices":0,"all":[{n_ind}],"ctors":[{n_ctor}],"numNested":0,"isRec":{ind_is_rec},"isReflexive":false,"isUnsafe":false}}],"ctors":[{{"name":{n_ctor},"levelParams":[],"type":{e_prop},"induct":{n_ind},"cidx":0,"numParams":0,"numFields":{ctor_nfields},"isUnsafe":false}}],"recs":[{{"name":{n_rec},"levelParams":[],"type":{e_prop},"all":[{n_ind}],"numParams":0,"numIndices":0,"numMotives":1,"numMinors":1,"rules":[{{"ctor":{n_ctor},"nfields":0,"rhs":{rec_rhs}}}],"k":{rec_k},"isUnsafe":false}}]}}}}"#
        ));

        // TargetThm (2 level params `[u, v]` used in `TargetThm.type`).
        let t_lps = if self.dup_lp_on == Some("TargetThm") {
            format!("[{n_u},{n_u}]")
        } else if self.target_lp_arity_extra {
            format!("[{n_u},{n_v},{n_w}]")
        } else {
            format!("[{n_u},{n_v}]")
        };
        let t_ty = if self.undecl_lp_on == Some("TargetThm") {
            e_sort_w
        } else if self.target_type_flip {
            e_target_ty_alt
        } else {
            e_target_ty
        };
        let t_val = if self.stmt_is_hole { e_sorry } else { e_ax };
        let t_all = if self.non_semantic_all_extra {
            format!("[{n_target},{n_ax}]")
        } else {
            format!("[{n_target}]")
        };
        match self.target_kind_override {
            Some("axiom") => lines.push(format!(
                r#"{{"axiom":{{"name":{n_target},"levelParams":{t_lps},"type":{t_ty},"isUnsafe":false}}}}"#
            )),
            Some("def") => lines.push(format!(
                r#"{{"def":{{"name":{n_target},"levelParams":{t_lps},"type":{t_ty},"value":{t_val},"hints":"opaque","safety":"safe","all":{t_all}}}}}"#
            )),
            _ => lines.push(format!(
                r#"{{"thm":{{"name":{n_target},"levelParams":{t_lps},"type":{t_ty},"value":{t_val},"all":{t_all}}}}}"#
            )),
        }
        lines
    }
}

#[test]
fn fixed_seed_fuzz_hits_every_reachable_analysis_compare_and_render_error() {
    // 1. Analysis fuzz: 1,024 deterministic iterations across randomized exports
    //    hitting every end-to-end reachable AnalysisErrorKind + ExportLoad.
    let mut a_rng = SplitMix64::new(ANALYSIS_FUZZ_SEED);
    let mut a_hits: BTreeMap<AnalysisErrorKind, usize> = BTreeMap::new();
    let mut r_hits: BTreeMap<RenderErrorKind, usize> = BTreeMap::new();

    for iter in 0..ANALYSIS_FUZZ_ITERATIONS {
        let mut spec = GraphSpec::base(false, a_rng.next_u64());
        let mode = if iter < 12 {
            iter % 8
        } else {
            a_rng.next_usize(8)
        };
        match mode {
            0 => {
                // Valid export -> empty target slice -> EmptyTargets.
                let exp = parse_lines(&spec.build_lines(), &["TargetThm"]);
                let err = analyze_export_targets(&exp, &[]).unwrap_err();
                assert_eq!(err.kind(), AnalysisErrorKind::EmptyTargets);
                *a_hits.entry(err.kind()).or_insert(0) += 1;
            }
            1 => {
                // Invalid target syntax -> InvalidTarget.
                let exp = parse_lines(&spec.build_lines(), &["TargetThm"]);
                let bad = ["", "a..b", ".lead", "trail.", "a\0b"][a_rng.next_usize(5)];
                let err = analyze_export_targets(&exp, &[bad]).unwrap_err();
                assert_eq!(err.kind(), AnalysisErrorKind::InvalidTarget);
                *a_hits.entry(err.kind()).or_insert(0) += 1;
            }
            2 => {
                // Duplicate target -> DuplicateTarget.
                let exp = parse_lines(&spec.build_lines(), &["TargetThm"]);
                let err = analyze_export_targets(&exp, &["TargetThm", "TargetThm"]).unwrap_err();
                assert_eq!(err.kind(), AnalysisErrorKind::DuplicateTarget);
                *a_hits.entry(err.kind()).or_insert(0) += 1;
            }
            3 => {
                // Missing or binder-only target -> MissingTarget (analyze + render).
                let exp = parse_lines(&spec.build_lines(), &["TargetThm"]);
                let missing = if a_rng.next_bool() { "NoSuchDecl" } else { "x" };
                let err = analyze_export_targets(&exp, &[missing]).unwrap_err();
                assert_eq!(err.kind(), AnalysisErrorKind::MissingTarget);
                *a_hits.entry(err.kind()).or_insert(0) += 1;
                let r_err = render_target_proposition(&exp, NameId::ANONYMOUS).unwrap_err();
                assert_eq!(r_err.kind(), RenderErrorKind::MissingTarget);
                *r_hits.entry(r_err.kind()).or_insert(0) += 1;
            }
            4 => {
                // Duplicate levelParam -> DuplicateLevelParam (analyze + render).
                let on_target = a_rng.next_bool();
                spec.dup_lp_on = Some(if on_target { "TargetThm" } else { "DepDef" });
                let exp = parse_lines(&spec.build_lines(), &["TargetThm"]);
                let err = analyze_export(&exp).unwrap_err();
                assert_eq!(err.kind(), AnalysisErrorKind::DuplicateLevelParam);
                *a_hits.entry(err.kind()).or_insert(0) += 1;
                if on_target {
                    let tid = exp.resolve_target("TargetThm").unwrap();
                    let r_err = render_target_proposition(&exp, tid).unwrap_err();
                    assert_eq!(r_err.kind(), RenderErrorKind::DuplicateLevelParam);
                    *r_hits.entry(r_err.kind()).or_insert(0) += 1;
                }
            }
            5 => {
                // Undeclared levelParam -> UndeclaredLevelParam (analyze + render).
                let on_target = a_rng.next_bool();
                spec.undecl_lp_on = Some(if on_target { "TargetThm" } else { "DepDef" });
                let exp = parse_lines(&spec.build_lines(), &["TargetThm"]);
                let err = analyze_export(&exp).unwrap_err();
                assert_eq!(err.kind(), AnalysisErrorKind::UndeclaredLevelParam);
                *a_hits.entry(err.kind()).or_insert(0) += 1;
                if on_target {
                    let tid = exp.resolve_target("TargetThm").unwrap();
                    let r_err = render_target_proposition(&exp, tid).unwrap_err();
                    assert_eq!(r_err.kind(), RenderErrorKind::UndeclaredLevelParam);
                    *r_hits.entry(r_err.kind()).or_insert(0) += 1;
                }
            }
            _ => {
                // Valid export analyzes cleanly with exact expected axiom set
                // and renders safely.
                let exp = parse_lines(&spec.build_lines(), &["TargetThm"]);
                let res = analyze_export(&exp).expect("valid fuzz export must analyze");
                assert_eq!(res.targets().len(), 1);
                let rec = &res.targets()[0];
                assert!(rec.sorry_ax().is_none(), "valid fuzz export has no sorryAx");
                let ax_names: Vec<String> = rec
                    .axioms()
                    .iter()
                    .map(|a| render_name_bounded(&exp, a.name()).as_str().to_owned())
                    .collect();
                assert_eq!(
                    ax_names,
                    vec!["BaseAx", "Char.ofNat", "Nat", "String.ofList"],
                    "valid fuzz export axiom closure drifted"
                );
                let tid = exp.resolve_target("TargetThm").unwrap();
                let rendered = render_target_proposition(&exp, tid).expect("valid render");
                assert!(
                    rendered
                        .text()
                        .as_str()
                        .chars()
                        .all(|c| !is_display_unsafe_char(c))
                );
            }
        }
    }

    // Exercise ExportLoad paths on analyze_handoff_proof via sealed-handoff tampering.
    {
        let dir = TempDir::new("krino-fuzz-an-load");
        let proof_bytes = build_bytes(&GraphSpec::base(false, 7).build_lines());
        for (idx, tamper) in ["digest", "olean", "parse", "missing"].iter().enumerate() {
            let s_dir = dir.path().join(format!("s-{idx}"));
            let c_dir = dir.path().join(format!("c-{idx}"));
            fs::create_dir(&s_dir).unwrap();
            fs::create_dir(&c_dir).unwrap();
            let sealed = seal_export_bundle(&SealBundleRequest {
                output_dir: &s_dir,
                proof_filename: "proof.ndjson",
                proof_bytes: &proof_bytes,
                statement: None,
                targets: &["TargetThm"],
                rewrite_spans: None,
                source_sha256: sha256(b"theorem TargetThm : Prop := by trivial\n"),
                exporter_sha256: sha256(b"exporter"),
                compile_job_id: (idx + 1) as u64,
                limits: ExportLimits::default(),
            })
            .unwrap();
            let handoff = open_for_check(
                &sealed.manifest_path,
                &s_dir,
                &c_dir,
                sealed.seal_digest,
                ExportLimits::default(),
            )
            .unwrap();
            let p_copy = handoff.proof_path().to_path_buf();
            fs::remove_file(&p_copy).unwrap();
            let want = match *tamper {
                "digest" => {
                    let mut bad = proof_bytes.clone();
                    let pos = bad.windows(5).position(|w| w == b"\"tok_").unwrap();
                    bad[pos + 1] = b'T';
                    fs::write(&p_copy, &bad).unwrap();
                    ExportLoadErrorKind::DigestMismatch
                }
                "olean" => {
                    fs::write(&p_copy, b"olean\0\0\0").unwrap();
                    ExportLoadErrorKind::OleanMagicRejected
                }
                "parse" => {
                    fs::write(&p_copy, b"not-json\n").unwrap();
                    ExportLoadErrorKind::ExportValidation(ExportErrorKind::InvalidHeader(
                        HeaderErrorKind::MalformedJson,
                    ))
                }
                "missing" => ExportLoadErrorKind::NotFound,
                _ => unreachable!(),
            };
            let err = analyze_handoff_proof(&handoff, ExportLimits::default()).unwrap_err();
            assert_eq!(err.kind(), AnalysisErrorKind::ExportLoad(want));
            *a_hits.entry(err.kind()).or_insert(0) += 1;
        }
    }

    let reachable_analysis = [
        AnalysisErrorKind::EmptyTargets,
        AnalysisErrorKind::InvalidTarget,
        AnalysisErrorKind::DuplicateTarget,
        AnalysisErrorKind::MissingTarget,
        AnalysisErrorKind::DuplicateLevelParam,
        AnalysisErrorKind::UndeclaredLevelParam,
    ];
    for kind in reachable_analysis {
        assert!(
            a_hits.get(&kind).copied().unwrap_or(0) > 0,
            "reachable AnalysisErrorKind::{kind:?} had 0 fuzz hits"
        );
    }
    assert!(
        a_hits
            .keys()
            .any(|k| matches!(k, AnalysisErrorKind::ExportLoad(_))),
        "AnalysisErrorKind::ExportLoad had 0 fuzz hits"
    );
    let defensive_analysis: BTreeSet<_> = ALL_ANALYSIS_ERROR_KINDS
        .iter()
        .copied()
        .filter(|k| !reachable_analysis.contains(k))
        .collect();
    assert_eq!(
        defensive_analysis,
        BTreeSet::from([AnalysisErrorKind::UndeclaredConstant])
    );

    for rk in [
        RenderErrorKind::MissingTarget,
        RenderErrorKind::DuplicateLevelParam,
        RenderErrorKind::UndeclaredLevelParam,
    ] {
        assert!(
            r_hits.get(&rk).copied().unwrap_or(0) > 0,
            "reachable RenderErrorKind::{rk:?} had 0 fuzz hits"
        );
    }

    // 2. Statement-comparison fuzz: 2,048 deterministic iterations hitting all
    //    20 end-to-end reachable CompareErrorKind variants + ExportLoad.
    let mut c_rng = SplitMix64::new(COMPARE_FUZZ_SEED);
    let mut c_hits: BTreeMap<CompareErrorKind, usize> = BTreeMap::new();
    let dir = TempDir::new("krino-fuzz-cmp-load");

    for iter in 0..COMPARE_FUZZ_ITERATIONS {
        let shape_seed = c_rng.next_u64();
        let mut p_spec = GraphSpec::base(false, shape_seed);
        let mut s_spec = GraphSpec::base(true, shape_seed);
        s_spec.pad_tables = c_rng.next_usize(3);
        let mode = if iter < 22 {
            iter
        } else {
            c_rng.next_usize(23)
        };

        let mut record_err = |res: Result<_, krino_check::compare::CompareError>,
                              want: CompareErrorKind| {
            let err = res.expect_err("fuzz mutation must reject");
            assert_eq!(
                err.kind(),
                want,
                "compare fuzz mode {mode} iter {iter}: expected {want:?}, got {:?} ({})",
                err.kind(),
                err.message()
            );
            assert!(err.message().chars().all(|c| !is_display_unsafe_char(c)));
            *c_hits.entry(err.kind()).or_insert(0) += 1;
        };

        match mode {
            0 => {
                let p = parse_lines(&p_spec.build_lines(), &["TargetThm"]);
                let s = parse_lines(&s_spec.build_lines(), &["TargetThm"]);
                record_err(
                    compare_export_targets(&p, &s, &[]),
                    CompareErrorKind::EmptyTargets,
                );
            }
            1 => {
                let p = parse_lines(&p_spec.build_lines(), &["TargetThm"]);
                let s = parse_lines(&s_spec.build_lines(), &["TargetThm"]);
                let bad = ["", "a..b", ".x", "x."][c_rng.next_usize(4)];
                record_err(
                    compare_export_targets(&p, &s, &[bad]),
                    CompareErrorKind::InvalidTarget,
                );
            }
            2 => {
                let p = parse_lines(&p_spec.build_lines(), &["TargetThm"]);
                let s = parse_lines(&s_spec.build_lines(), &["TargetThm"]);
                record_err(
                    compare_export_targets(&p, &s, &["TargetThm", "TargetThm"]),
                    CompareErrorKind::DuplicateTarget,
                );
            }
            3 => {
                let p = parse_lines(&p_spec.build_lines(), &["TargetThm"]);
                let s = parse_lines(&s_spec.build_lines(), &["DepThm"]);
                record_err(
                    compare_exports(&p, &s),
                    CompareErrorKind::TargetListMismatch,
                );
            }
            4 => {
                let p = parse_lines(&p_spec.build_lines(), &["TargetThm"]);
                let s = parse_lines(&s_spec.build_lines(), &["TargetThm"]);
                record_err(
                    compare_export_targets(&p, &s, &["NonexistentTarget"]),
                    CompareErrorKind::MissingTarget,
                );
            }
            5 => {
                if c_rng.next_bool() {
                    p_spec.target_kind_override = Some("axiom");
                } else {
                    s_spec.target_kind_override = Some("def");
                }
                let p = parse_lines(&p_spec.build_lines(), &["TargetThm"]);
                let s = parse_lines(&s_spec.build_lines(), &["TargetThm"]);
                record_err(
                    compare_exports(&p, &s),
                    CompareErrorKind::TargetKindMismatch,
                );
            }
            6 => {
                s_spec.stmt_is_hole = false;
                let p = parse_lines(&p_spec.build_lines(), &["TargetThm"]);
                let s = parse_lines(&s_spec.build_lines(), &["TargetThm"]);
                record_err(compare_exports(&p, &s), CompareErrorKind::StatementNotAHole);
            }
            7 => {
                let which = if c_rng.next_bool() {
                    "TargetThm"
                } else {
                    "DepDef"
                };
                if c_rng.next_bool() {
                    p_spec.dup_lp_on = Some(which);
                } else {
                    s_spec.dup_lp_on = Some(which);
                }
                let p = parse_lines(&p_spec.build_lines(), &["TargetThm"]);
                let s = parse_lines(&s_spec.build_lines(), &["TargetThm"]);
                record_err(
                    compare_exports(&p, &s),
                    CompareErrorKind::DuplicateLevelParam,
                );
            }
            8 => {
                let which = if c_rng.next_bool() {
                    "TargetThm"
                } else {
                    "DepDef"
                };
                if c_rng.next_bool() {
                    p_spec.undecl_lp_on = Some(which);
                } else {
                    s_spec.undecl_lp_on = Some(which);
                }
                let p = parse_lines(&p_spec.build_lines(), &["TargetThm"]);
                let s = parse_lines(&s_spec.build_lines(), &["TargetThm"]);
                record_err(
                    compare_exports(&p, &s),
                    CompareErrorKind::UndeclaredLevelParam,
                );
            }
            9 => {
                s_spec.target_lp_arity_extra = true;
                let p = parse_lines(&p_spec.build_lines(), &["TargetThm"]);
                let s = parse_lines(&s_spec.build_lines(), &["TargetThm"]);
                record_err(
                    compare_exports(&p, &s),
                    CompareErrorKind::TargetLevelParamsMismatch,
                );
            }
            10 => {
                s_spec.target_type_flip = true;
                let p = parse_lines(&p_spec.build_lines(), &["TargetThm"]);
                let s = parse_lines(&s_spec.build_lines(), &["TargetThm"]);
                record_err(
                    compare_exports(&p, &s),
                    CompareErrorKind::TargetTypeMismatch,
                );
            }
            11 => {
                s_spec.dep_kind_flip = true;
                let p = parse_lines(&p_spec.build_lines(), &["TargetThm"]);
                let s = parse_lines(&s_spec.build_lines(), &["TargetThm"]);
                record_err(compare_exports(&p, &s), CompareErrorKind::DepKindMismatch);
            }
            12 => {
                s_spec.dep_lp_arity_extra = true;
                let p = parse_lines(&p_spec.build_lines(), &["TargetThm"]);
                let s = parse_lines(&s_spec.build_lines(), &["TargetThm"]);
                record_err(
                    compare_exports(&p, &s),
                    CompareErrorKind::DepLevelParamsMismatch,
                );
            }
            13 => {
                s_spec.dep_type_flip = true;
                let p = parse_lines(&p_spec.build_lines(), &["TargetThm"]);
                let s = parse_lines(&s_spec.build_lines(), &["TargetThm"]);
                record_err(compare_exports(&p, &s), CompareErrorKind::DepTypeMismatch);
            }
            14 => {
                s_spec.def_val_flip = true;
                let p = parse_lines(&p_spec.build_lines(), &["TargetThm"]);
                let s = parse_lines(&s_spec.build_lines(), &["TargetThm"]);
                record_err(compare_exports(&p, &s), CompareErrorKind::DefValueMismatch);
            }
            15 => {
                s_spec.def_hints =
                    [r#"{"regular":3}"#, r#""abbrev""#, r#""opaque""#][c_rng.next_usize(3)].into();
                let p = parse_lines(&p_spec.build_lines(), &["TargetThm"]);
                let s = parse_lines(&s_spec.build_lines(), &["TargetThm"]);
                record_err(compare_exports(&p, &s), CompareErrorKind::DefHintsMismatch);
            }
            16 => {
                s_spec.opaque_val_flip = true;
                let p = parse_lines(&p_spec.build_lines(), &["TargetThm"]);
                let s = parse_lines(&s_spec.build_lines(), &["TargetThm"]);
                record_err(
                    compare_exports(&p, &s),
                    CompareErrorKind::OpaqueValueMismatch,
                );
            }
            17 => {
                s_spec.ind_mut = Some(c_rng.next_usize(4));
                let p = parse_lines(&p_spec.build_lines(), &["TargetThm"]);
                let s = parse_lines(&s_spec.build_lines(), &["TargetThm"]);
                record_err(compare_exports(&p, &s), CompareErrorKind::InductiveMismatch);
            }
            18 => {
                s_spec.quot_kind = ["ctor", "lift", "ind"][c_rng.next_usize(3)];
                let p = parse_lines(&p_spec.build_lines(), &["TargetThm"]);
                let s = parse_lines(&s_spec.build_lines(), &["TargetThm"]);
                record_err(compare_exports(&p, &s), CompareErrorKind::QuotKindMismatch);
            }
            19 if iter < 32 => {
                // Proof-only handoff -> MissingStatementExport.
                let s_dir = dir.path().join(format!("ms-s-{iter}"));
                let c_dir = dir.path().join(format!("ms-c-{iter}"));
                fs::create_dir(&s_dir).unwrap();
                fs::create_dir(&c_dir).unwrap();
                let p_bytes = build_bytes(&p_spec.build_lines());
                let sealed = seal_export_bundle(&SealBundleRequest {
                    output_dir: &s_dir,
                    proof_filename: "proof.ndjson",
                    proof_bytes: &p_bytes,
                    statement: None,
                    targets: &["TargetThm"],
                    rewrite_spans: None,
                    source_sha256: sha256(b"theorem TargetThm : Prop := by trivial\n"),
                    exporter_sha256: sha256(b"exporter"),
                    compile_job_id: (iter + 1) as u64,
                    limits: ExportLimits::default(),
                })
                .unwrap();
                let handoff = open_for_check(
                    &sealed.manifest_path,
                    &s_dir,
                    &c_dir,
                    sealed.seal_digest,
                    ExportLimits::default(),
                )
                .unwrap();
                record_err(
                    compare_handoff(&handoff, ExportLimits::default()),
                    CompareErrorKind::MissingStatementExport,
                );
            }
            20 | 21 if iter < 40 => {
                // Tampered proof or statement side in CheckedHandoff -> ExportLoad.
                let s_dir = dir.path().join(format!("el-s-{iter}"));
                let c_dir = dir.path().join(format!("el-c-{iter}"));
                fs::create_dir(&s_dir).unwrap();
                fs::create_dir(&c_dir).unwrap();
                let p_bytes = build_bytes(&p_spec.build_lines());
                let s_bytes = build_bytes(&s_spec.build_lines());
                let sealed = seal_export_bundle(&SealBundleRequest {
                    output_dir: &s_dir,
                    proof_filename: "proof.ndjson",
                    proof_bytes: &p_bytes,
                    statement: Some(("statement.ndjson", &s_bytes)),
                    targets: &["TargetThm"],
                    rewrite_spans: None,
                    source_sha256: sha256(b"theorem TargetThm : Prop := by trivial\n"),
                    exporter_sha256: sha256(b"exporter"),
                    compile_job_id: (iter + 100) as u64,
                    limits: ExportLimits::default(),
                })
                .unwrap();
                let handoff = open_for_check(
                    &sealed.manifest_path,
                    &s_dir,
                    &c_dir,
                    sealed.seal_digest,
                    ExportLimits::default(),
                )
                .unwrap();
                let (path, mut bytes, side_prefix) = if mode == 20 {
                    (handoff.proof_path().to_path_buf(), p_bytes, "proof: ")
                } else {
                    (
                        handoff.statement_path().unwrap().to_path_buf(),
                        s_bytes,
                        "statement: ",
                    )
                };
                let pos = bytes.windows(5).position(|w| w == b"\"tok_").unwrap();
                bytes[pos + 1] = b'T';
                fs::remove_file(&path).unwrap();
                fs::write(&path, &bytes).unwrap();
                let err = compare_handoff(&handoff, ExportLimits::default()).unwrap_err();
                assert_eq!(
                    err.kind(),
                    CompareErrorKind::ExportLoad(ExportLoadErrorKind::DigestMismatch)
                );
                assert!(err.message().starts_with(side_prefix));
                *c_hits.entry(err.kind()).or_insert(0) += 1;
            }
            _ => {
                let p = parse_lines(&p_spec.build_lines(), &["TargetThm"]);
                let s = parse_lines(&s_spec.build_lines(), &["TargetThm"]);
                let ok = compare_exports(&p, &s).expect("matching pair must pass");
                assert_eq!(ok.targets()[0].outcome(), CompareOutcome::Match);
            }
        }
    }

    let reachable_compare = [
        CompareErrorKind::EmptyTargets,
        CompareErrorKind::InvalidTarget,
        CompareErrorKind::DuplicateTarget,
        CompareErrorKind::TargetListMismatch,
        CompareErrorKind::MissingStatementExport,
        CompareErrorKind::MissingTarget,
        CompareErrorKind::TargetKindMismatch,
        CompareErrorKind::StatementNotAHole,
        CompareErrorKind::DuplicateLevelParam,
        CompareErrorKind::UndeclaredLevelParam,
        CompareErrorKind::TargetLevelParamsMismatch,
        CompareErrorKind::TargetTypeMismatch,
        CompareErrorKind::DepKindMismatch,
        CompareErrorKind::DepLevelParamsMismatch,
        CompareErrorKind::DepTypeMismatch,
        CompareErrorKind::DefValueMismatch,
        CompareErrorKind::DefHintsMismatch,
        CompareErrorKind::OpaqueValueMismatch,
        CompareErrorKind::InductiveMismatch,
        CompareErrorKind::QuotKindMismatch,
    ];
    for kind in reachable_compare {
        assert!(
            c_hits.get(&kind).copied().unwrap_or(0) > 0,
            "reachable CompareErrorKind::{kind:?} had 0 fuzz hits"
        );
    }
    assert!(
        c_hits
            .keys()
            .any(|k| matches!(k, CompareErrorKind::ExportLoad(_))),
        "CompareErrorKind::ExportLoad had 0 fuzz hits"
    );
    let defensive_compare: BTreeSet<_> = ALL_COMPARE_ERROR_KINDS
        .iter()
        .copied()
        .filter(|k| !reachable_compare.contains(k))
        .collect();
    assert_eq!(
        defensive_compare,
        BTreeSet::from([
            CompareErrorKind::DepOnlyInProof,
            CompareErrorKind::DepOnlyInStatement,
            CompareErrorKind::UndeclaredConstant,
            CompareErrorKind::IndexOverflow,
        ])
    );
}

#[test]
fn property_alpha_invariance_and_single_point_semantic_sensitivity() {
    let mut rng = SplitMix64::new(PROPERTY_SEED);
    let infos = ["default", "implicit", "strictImplicit", "instImplicit"];

    for trial in 0..PROPERTY_TRIALS {
        let shape_seed = rng.next_u64();
        let p_spec = GraphSpec::base(false, shape_seed);
        let mut s_spec = GraphSpec::base(true, shape_seed);
        // Apply randomized non-semantic transformations:
        // binder names, binderInfo, letE.nondep, bijective levelParam rename,
        // non-semantic `all` lists, and export-local ID padding.
        s_spec.pad_tables = 1 + rng.next_usize(5);
        s_spec.lp_u = format!("u_{trial}");
        s_spec.lp_v = format!("v_{trial}");
        s_spec.binder_names = [
            format!("b0_{trial}"),
            format!("b1_{trial}"),
            format!("b2_{trial}"),
        ];
        s_spec.binder_infos = [
            infos[rng.next_usize(infos.len())],
            infos[rng.next_usize(infos.len())],
            infos[rng.next_usize(infos.len())],
        ];
        s_spec.let_nondep = rng.next_bool();
        s_spec.non_semantic_all_extra = rng.next_bool();

        let p = parse_lines(&p_spec.build_lines(), &["TargetThm"]);
        let s = parse_lines(&s_spec.build_lines(), &["TargetThm"]);
        let cmp = compare_exports(&p, &s).expect("alpha-equivalent pair must match");
        assert_eq!(cmp.targets()[0].outcome(), CompareOutcome::Match);

        // `target_type_digest` is invariant under all non-semantic changes
        // (including 2-param `levelParams` renaming, `letE.nondep`,
        // `binderInfo`, and binder names directly inside `TargetThm.type`).
        let dp = render_target_proposition(&p, p.resolve_target("TargetThm").unwrap())
            .unwrap()
            .target_type_digest();
        let ds = render_target_proposition(&s, s.resolve_target("TargetThm").unwrap())
            .unwrap()
            .target_type_digest();
        assert_eq!(dp, ds, "trial {trial}: target_type_digest drifted");

        // Single-point semantic mutations across 10 categories MUST reject with
        // the exact expected `CompareErrorKind`.
        let single_mut = trial % 10;
        match single_mut {
            0 => {
                // Swap `levelParams` order on 2-param `DepDef`.
                s_spec.swap_def_lp_order = true;
                let s_bad = parse_lines(&s_spec.build_lines(), &["TargetThm"]);
                assert_eq!(
                    compare_exports(&p, &s_bad).unwrap_err().kind(),
                    CompareErrorKind::DefValueMismatch
                );
            }
            1 => {
                // Pure constant-name substitution (`BaseAx` -> `AltAx`, same node kind).
                s_spec.target_const_rename = true;
                let s_bad = parse_lines(&s_spec.build_lines(), &["TargetThm"]);
                assert_eq!(
                    compare_exports(&p, &s_bad).unwrap_err().kind(),
                    CompareErrorKind::TargetTypeMismatch
                );
            }
            2 => {
                // `NatVal` literal content mutation inside `TargetThm.type`.
                s_spec.nat_lit_flip = true;
                let s_bad = parse_lines(&s_spec.build_lines(), &["TargetThm"]);
                assert_eq!(
                    compare_exports(&p, &s_bad).unwrap_err().kind(),
                    CompareErrorKind::TargetTypeMismatch
                );
            }
            3 => {
                // `StrVal` literal content mutation inside `TargetThm.type`.
                s_spec.str_lit_flip = true;
                let s_bad = parse_lines(&s_spec.build_lines(), &["TargetThm"]);
                assert_eq!(
                    compare_exports(&p, &s_bad).unwrap_err().kind(),
                    CompareErrorKind::TargetTypeMismatch
                );
            }
            4 => {
                // Perturb one randomly selected interior step in `TargetThm.type`.
                s_spec.interior_step_flip = true;
                let s_bad = parse_lines(&s_spec.build_lines(), &["TargetThm"]);
                assert_eq!(
                    compare_exports(&p, &s_bad).unwrap_err().kind(),
                    CompareErrorKind::TargetTypeMismatch
                );
            }
            5 => {
                // Same-hints `def` value mutation.
                s_spec.def_val_flip = true;
                let s_bad = parse_lines(&s_spec.build_lines(), &["TargetThm"]);
                assert_eq!(
                    compare_exports(&p, &s_bad).unwrap_err().kind(),
                    CompareErrorKind::DefValueMismatch
                );
            }
            6 => {
                // Same-value `def` hints mutation.
                s_spec.def_hints = r#"{"regular":5}"#.into();
                let s_bad = parse_lines(&s_spec.build_lines(), &["TargetThm"]);
                assert_eq!(
                    compare_exports(&p, &s_bad).unwrap_err().kind(),
                    CompareErrorKind::DefHintsMismatch
                );
            }
            7 => {
                // `opaque` value mutation.
                s_spec.opaque_val_flip = true;
                let s_bad = parse_lines(&s_spec.build_lines(), &["TargetThm"]);
                assert_eq!(
                    compare_exports(&p, &s_bad).unwrap_err().kind(),
                    CompareErrorKind::OpaqueValueMismatch
                );
            }
            8 => {
                // `inductive` block/recursor single-field mutation (all 4 variants evenly).
                s_spec.ind_mut = Some((trial / 10) % 4);
                let s_bad = parse_lines(&s_spec.build_lines(), &["TargetThm"]);
                assert_eq!(
                    compare_exports(&p, &s_bad).unwrap_err().kind(),
                    CompareErrorKind::InductiveMismatch
                );
            }
            9 => {
                // `quot` kind mutation.
                s_spec.quot_kind = "lift";
                let s_bad = parse_lines(&s_spec.build_lines(), &["TargetThm"]);
                assert_eq!(
                    compare_exports(&p, &s_bad).unwrap_err().kind(),
                    CompareErrorKind::QuotKindMismatch
                );
            }
            _ => unreachable!(),
        }
    }
}

#[test]
fn exhaustive_unicode_render_tables_and_randomized_adversarial_safety() {
    // 1. Exhaustive sweep over all 1,112,064 Unicode scalar values verifying
    //    exact per-scalar set equality against independent Lean 4.37.1
    //    `isIdFirst` / `isIdRest` and `con-ron` `display_unsafe_char` range
    //    tables, exact counts, and strict disjointness.
    fn ref_letter_like(v: u32) -> bool {
        (0x03B1..=0x03C9).contains(&v) && v != 0x03BB
            || (0x0391..=0x03A9).contains(&v) && v != 0x03A0 && v != 0x03A3
            || (0x03CA..=0x03FB).contains(&v)
            || (0x1F00..=0x1FFE).contains(&v)
            || (0x2100..=0x214F).contains(&v)
            || (0x1D49C..=0x1D59F).contains(&v)
            || (0x0100..=0x017F).contains(&v)
            || (0x00C0..=0x00FF).contains(&v) && v != 0x00D7 && v != 0x00F7
    }
    fn ref_sub_alnum(v: u32) -> bool {
        (0x2080..=0x2089).contains(&v)
            || (0x2090..=0x209C).contains(&v)
            || (0x1D62..=0x1D6A).contains(&v)
            || v == 0x2C7C
    }
    fn ref_is_id_first(ch: char) -> bool {
        ch.is_ascii_alphabetic() || ch == '_' || ref_letter_like(ch as u32)
    }
    fn ref_is_id_rest(ch: char) -> bool {
        let v = ch as u32;
        ch.is_ascii_alphanumeric()
            || matches!(ch, '_' | '\'' | '!' | '?')
            || ref_letter_like(v)
            || ref_sub_alnum(v)
    }
    fn ref_is_display_unsafe(ch: char) -> bool {
        const UNSAFE_RANGES: &[(u32, u32)] = &[
            (0x0000, 0x001F),
            (0x007F, 0x00A0),
            (0x00AD, 0x00AD),
            (0x0600, 0x0605),
            (0x061C, 0x061C),
            (0x06DD, 0x06DD),
            (0x070F, 0x070F),
            (0x0890, 0x0891),
            (0x08E2, 0x08E2),
            (0x1680, 0x1680),
            (0x180E, 0x180E),
            (0x2000, 0x200F),
            (0x2028, 0x202F),
            (0x205F, 0x2064),
            (0x2066, 0x206F),
            (0x3000, 0x3000),
            (0xFEFF, 0xFEFF),
            (0xFFF9, 0xFFFB),
            (0x110BD, 0x110BD),
            (0x110CD, 0x110CD),
            (0x13430, 0x1343F),
            (0x1BCA0, 0x1BCA3),
            (0x1D173, 0x1D17A),
            (0xE0001, 0xE0001),
            (0xE0020, 0xE007F),
        ];
        let v = ch as u32;
        UNSAFE_RANGES.iter().any(|&(lo, hi)| (lo..=hi).contains(&v))
    }

    let mut first_count = 0usize;
    let mut rest_count = 0usize;
    let mut unsafe_count = 0usize;
    let mut single_buf = [0u8; 4];
    let mut pair_buf = [0u8; 5];
    pair_buf[0] = b'a';

    for ch in '\0'..=char::MAX {
        let s1 = ch.encode_utf8(&mut single_buf);
        let is_first = is_display_id_shaped(s1);
        let n = s1.len();
        pair_buf[1..1 + n].copy_from_slice(s1.as_bytes());
        let s2 = std::str::from_utf8(&pair_buf[..1 + n]).unwrap();
        let is_rest = is_display_id_shaped(s2);
        let is_unsafe = is_display_unsafe_char(ch);

        assert_eq!(
            is_first,
            ref_is_id_first(ch),
            "isIdFirst set mismatch at U+{:04X}",
            ch as u32
        );
        assert_eq!(
            is_rest,
            ref_is_id_rest(ch),
            "isIdRest set mismatch at U+{:04X}",
            ch as u32
        );
        assert_eq!(
            is_unsafe,
            ref_is_display_unsafe(ch),
            "display_unsafe_char set mismatch at U+{:04X}",
            ch as u32
        );

        if is_first {
            first_count += 1;
            assert!(is_rest, "every isIdFirst char {ch:?} must also be isIdRest");
            assert!(
                !is_unsafe,
                "isIdFirst char {ch:?} must never be display_unsafe_char"
            );
        }
        if is_rest {
            rest_count += 1;
            assert!(
                !is_unsafe,
                "isIdRest char {ch:?} must never be display_unsafe_char"
            );
        }
        if is_unsafe {
            unsafe_count += 1;
        }
    }
    assert_eq!(first_count, 935, "exact Lean 4.37.1 isIdFirst scalar count");
    assert_eq!(rest_count, 981, "exact Lean 4.37.1 isIdRest scalar count");
    assert_eq!(
        unsafe_count, 253,
        "exact con-ron display_unsafe_char scalar count"
    );

    // Explicit outer-boundary exclusions directly adjacent to every allowed range.
    let outer_excluded: &[char] = &[
        '\u{00BF}',
        '\u{00D7}',
        '\u{00F7}',
        '\u{0180}',
        '\u{0390}',
        '\u{03A0}',
        '\u{03A3}',
        '\u{03AA}',
        '\u{03B0}',
        '\u{03BB}',
        '\u{03FC}',
        '\u{1D61}',
        '\u{1D6B}',
        '\u{1EFF}',
        '\u{1FFF}',
        '\u{207F}',
        '\u{208A}',
        '\u{208F}',
        '\u{209D}',
        '\u{20FF}',
        '\u{2150}',
        '\u{2C7B}',
        '\u{2C7D}',
        '\u{3164}',
        '\u{1D49B}',
        '\u{1D5A0}',
    ];
    for &ch in outer_excluded {
        let mut b = [0u8; 4];
        let s1 = ch.encode_utf8(&mut b);
        assert!(
            !is_display_id_shaped(s1),
            "outer boundary U+{:04X} must not be id-first",
            ch as u32
        );
        let s2 = format!("a{ch}");
        assert!(
            !is_display_id_shaped(&s2),
            "outer boundary U+{:04X} must not be id-rest",
            ch as u32
        );
    }

    // 2. 5,000 randomized adversarial strings through bounded safe name rendering.
    let alphabet: &[char] = &[
        'a',
        'Z',
        '0',
        '9',
        '_',
        '.',
        '#',
        '\\',
        '"',
        '\'',
        '!',
        '?',
        ' ',
        '\u{0000}',
        '\u{0007}',
        '\u{000A}',
        '\u{001B}',
        '\u{007F}',
        '\u{0085}',
        '\u{00A0}',
        '\u{00AB}',
        '\u{00AD}',
        '\u{00BB}',
        '\u{039F}',
        '\u{03BB}',
        '\u{061C}',
        '\u{200B}',
        '\u{200F}',
        '\u{202A}',
        '\u{202E}',
        '\u{2066}',
        '\u{2069}',
        '\u{3000}',
        '\u{3164}',
        '\u{FEFF}',
        '\u{FFF9}',
        '\u{1D173}',
        '\u{E0001}',
        '\u{E007F}',
    ];
    let mut rng = SplitMix64::new(RENDER_FUZZ_SEED);
    for _ in 0..RENDER_FUZZ_ITERATIONS {
        let segs = 1 + rng.next_usize(4);
        let mut owned: Vec<String> = Vec::with_capacity(segs);
        let mut kinds: Vec<bool> = Vec::with_capacity(segs);
        let mut nums: Vec<u64> = Vec::with_capacity(segs);
        for _ in 0..segs {
            let is_num = rng.next_usize(5) == 0;
            kinds.push(is_num);
            if is_num {
                nums.push(rng.next_u64() % 10_000);
                owned.push(String::new());
            } else {
                let len = if rng.next_usize(20) == 0 {
                    500 + rng.next_usize(150)
                } else {
                    rng.next_usize(24)
                };
                let mut s = String::with_capacity(len);
                for _ in 0..len {
                    s.push(alphabet[rng.next_usize(alphabet.len())]);
                }
                owned.push(s);
                nums.push(0);
            }
        }
        let comps: Vec<NameComponent<'_>> = (0..segs)
            .map(|i| {
                if kinds[i] {
                    NameComponent::Num(nums[i])
                } else {
                    NameComponent::Str(&owned[i])
                }
            })
            .collect();
        let rendered = render_name_components_bounded(&comps, MAX_RENDERED_NAME_CHARS);
        assert!(
            rendered
                .as_str()
                .chars()
                .all(|c| !is_display_unsafe_char(c)),
            "raw unsafe char leaked in {:?}",
            rendered.as_str()
        );
        if rendered.is_truncated() {
            let prefix = rendered
                .as_str()
                .split('\u{2026}')
                .next()
                .expect("ellipsis prefix");
            assert!(
                prefix.chars().count() <= MAX_RENDERED_NAME_CHARS,
                "truncated prefix exceeded cap: {}",
                prefix.chars().count()
            );
            assert!(rendered.as_str().ends_with(" more characters]"));
        } else {
            assert_eq!(rendered.omitted_chars(), 0);
            assert!(rendered.as_str().chars().count() <= MAX_RENDERED_NAME_CHARS);
        }
    }
}

#[test]
fn exponential_dag_and_four_worst_case_complexity_boundaries() {
    // 1. 60-layer 5-copy/layer shared expr + level DAG (`2^60` logical tree):
    //    strict linear ground steps, fast analysis, early-stop 4096-char render.
    const LAYERS: usize = 60;
    const COPIES: usize = 5;
    let build_dag = |is_stmt: bool| {
        let mut ls = vec![
            r#"{"in":1,"str":{"pre":0,"str":"sorryAx"}}"#.to_string(),
            r#"{"in":2,"str":{"pre":0,"str":"T"}}"#.to_string(),
        ];
        let mut prev_l = Vec::with_capacity(COPIES);
        let mut next_l = 1usize;
        for _ in 0..COPIES {
            ls.push(format!(r#"{{"il":{next_l},"succ":0}}"#));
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
                ls.push(format!(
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
            ls.push(format!(r#"{{"ie":{next_e},"sort":{lid}}}"#));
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
                ls.push(format!(
                    r#"{{"ie":{id},"app":{{"fn":{},"arg":{}}}}}"#,
                    prev_e[i], prev_e[rhs]
                ));
                cur_e.push(id);
            }
            prev_e = cur_e;
        }
        let sorry_e = next_e;
        ls.push(format!(
            r#"{{"ie":{sorry_e},"const":{{"name":1,"us":[]}}}}"#
        ));
        ls.push(r#"{"axiom":{"name":1,"levelParams":[],"type":0,"isUnsafe":false}}"#.into());
        let val = if is_stmt { sorry_e } else { 0 };
        ls.push(format!(
            r#"{{"thm":{{"name":2,"levelParams":[],"type":{},"value":{val},"all":[2]}}}}"#,
            prev_e[0]
        ));
        parse_lines(&ls, &["T"])
    };
    let dp = build_dag(false);
    let ds = build_dag(true);
    let dcmp = compare_exports(&dp, &ds).expect("60-layer DAG must match");
    assert!(dcmp.expr_comparison_steps() <= dp.expr_count() + ds.expr_count());
    assert!(dcmp.level_comparison_steps() <= dp.level_count() + ds.level_count());
    let dan = analyze_export(&dp).expect("60-layer DAG must analyze");
    assert!(dan.targets()[0].is_axiom_free());
    let drend = render_target_proposition(&dp, dp.resolve_target("T").unwrap()).unwrap();
    assert!(drend.text().is_truncated());
    assert_eq!(
        drend.text().as_str().chars().count(),
        MAX_RENDERED_PROPOSITION_CHARS + 12
    );

    // 2. Worst-case boundary (1): deeply nested hierarchical name chain
    //    (128 components referenced across 128 DISTINCT `Const` nodes, so
    //    canonical expression hashing encodes the full 128-component chain 128
    //    separate times without `ExprId` memo collapsing them).
    {
        let build = |is_stmt: bool| {
            let mut ls = vec![r#"{"in":1,"str":{"pre":0,"str":"sorryAx"}}"#.to_string()];
            let mut parent = 0usize;
            for i in 2..=129 {
                ls.push(format!(
                    r#"{{"in":{i},"str":{{"pre":{parent},"str":"s{i}"}}}}"#
                ));
                parent = i;
            }
            let deep_name = parent;
            let t_name = 130usize;
            ls.push(format!(r#"{{"in":{t_name},"str":{{"pre":0,"str":"T"}}}}"#));
            ls.push(r#"{"il":1,"succ":0}"#.into());
            ls.push(r#"{"ie":0,"sort":0}"#.into());
            ls.push(r#"{"ie":1,"const":{"name":1,"us":[]}}"#.into());
            let mut next_e = 2usize;
            let mut acc = 0usize;
            for k in 0..128usize {
                let c_id = next_e;
                next_e += 1;
                // Distinct `Const` node per occurrence (alternating level args
                // is unnecessary for `ExprId` distinctness, and each has its own
                // `ExprId` so `canonical_expr_digest` hashes the full name chain
                // 128 separate times).
                let us = if k % 2 == 0 { "[]" } else { "[0]" };
                ls.push(format!(
                    r#"{{"ie":{c_id},"const":{{"name":{deep_name},"us":{us}}}}}"#
                ));
                let a_id = next_e;
                next_e += 1;
                ls.push(format!(
                    r#"{{"ie":{a_id},"app":{{"fn":{acc},"arg":{c_id}}}}}"#
                ));
                acc = a_id;
            }
            ls.push(r#"{"axiom":{"name":1,"levelParams":[],"type":0,"isUnsafe":false}}"#.into());
            ls.push(format!(
                r#"{{"axiom":{{"name":{deep_name},"levelParams":[],"type":0,"isUnsafe":false}}}}"#
            ));
            let val = if is_stmt { 1 } else { 0 };
            ls.push(format!(
                r#"{{"thm":{{"name":{t_name},"levelParams":[],"type":{acc},"value":{val},"all":[{t_name}]}}}}"#
            ));
            parse_lines(&ls, &["T"])
        };
        let p = build(false);
        let s = build(true);
        assert!(analyze_export(&p).is_ok());
        // `render_target_proposition` exercises `canonical_target_type_digest`
        // across all 128 distinct `Const` occurrences of the 128-component name.
        let r = render_target_proposition(&p, p.resolve_target("T").unwrap())
            .expect("deep name proposition render");
        assert!(r.text().is_truncated());
        let cmp = compare_exports(&p, &s).expect("deep hierarchical name chain must match");
        assert!(cmp.expr_comparison_steps() >= 256);
        assert!(cmp.expr_comparison_steps() <= p.expr_count() + s.expr_count());
    }

    // 3. Worst-case boundary (2): mutual inductive block with B = 24 members
    //    referenced by a `propext`-named axiom so `analyze_export` actually
    //    runs `canonical_axiom_bundle_digest` across all 3*B = 72 members
    //    (O(B^2) block-list hashing) and detects a single-bit change on the
    //    last sorted member `Mut_23.rec`.
    {
        const B: usize = 24;
        let build = |is_stmt: bool, flip_last_rec_k: bool| {
            let mut ls = vec![
                r#"{"in":1,"str":{"pre":0,"str":"sorryAx"}}"#.to_string(),
                r#"{"in":2,"str":{"pre":0,"str":"T"}}"#.to_string(),
                r#"{"in":3,"str":{"pre":0,"str":"propext"}}"#.to_string(),
            ];
            let mut next_n = 4usize;
            let mut t_ids = Vec::with_capacity(B);
            let mut c_ids = Vec::with_capacity(B);
            let mut r_ids = Vec::with_capacity(B);
            for i in 0..B {
                let tid = next_n;
                next_n += 1;
                ls.push(format!(
                    r#"{{"in":{tid},"str":{{"pre":0,"str":"Mut_{i:02}"}}}}"#
                ));
                let cid = next_n;
                next_n += 1;
                ls.push(format!(
                    r#"{{"in":{cid},"str":{{"pre":{tid},"str":"mk"}}}}"#
                ));
                let rid = next_n;
                next_n += 1;
                ls.push(format!(
                    r#"{{"in":{rid},"str":{{"pre":{tid},"str":"rec"}}}}"#
                ));
                t_ids.push(tid);
                c_ids.push(cid);
                r_ids.push(rid);
            }
            ls.push(r#"{"ie":0,"sort":0}"#.into());
            ls.push(r#"{"ie":1,"const":{"name":1,"us":[]}}"#.into());
            ls.push(format!(
                r#"{{"ie":2,"const":{{"name":{},"us":[]}}}}"#,
                t_ids[0]
            ));
            ls.push(r#"{"ie":3,"const":{"name":3,"us":[]}}"#.into());
            ls.push(r#"{"axiom":{"name":1,"levelParams":[],"type":0,"isUnsafe":false}}"#.into());
            let all_json = format!(
                "[{}]",
                t_ids
                    .iter()
                    .map(ToString::to_string)
                    .collect::<Vec<_>>()
                    .join(",")
            );
            let types_json = (0..B)
                .map(|i| {
                    format!(
                        r#"{{"name":{},"levelParams":[],"type":0,"numParams":0,"numIndices":0,"all":{all_json},"ctors":[{}],"numNested":0,"isRec":true,"isReflexive":false,"isUnsafe":false}}"#,
                        t_ids[i], c_ids[i]
                    )
                })
                .collect::<Vec<_>>()
                .join(",");
            let ctors_json = (0..B)
                .map(|i| {
                    format!(
                        r#"{{"name":{},"levelParams":[],"type":0,"induct":{},"cidx":0,"numParams":0,"numFields":0,"isUnsafe":false}}"#,
                        c_ids[i], t_ids[i]
                    )
                })
                .collect::<Vec<_>>()
                .join(",");
            let recs_json = (0..B)
                .map(|i| {
                    let k_flag = flip_last_rec_k && i == B - 1;
                    format!(
                        r#"{{"name":{},"levelParams":[],"type":0,"all":{all_json},"numParams":0,"numIndices":0,"numMotives":1,"numMinors":1,"rules":[{{"ctor":{},"nfields":0,"rhs":0}}],"k":{k_flag},"isUnsafe":false}}"#,
                        r_ids[i], c_ids[i]
                    )
                })
                .collect::<Vec<_>>()
                .join(",");
            ls.push(format!(
                r#"{{"inductive":{{"types":[{types_json}],"ctors":[{ctors_json}],"recs":[{recs_json}]}}}}"#
            ));
            ls.push(r#"{"axiom":{"name":3,"levelParams":[],"type":2,"isUnsafe":false}}"#.into());
            let val = if is_stmt { 1 } else { 0 };
            ls.push(format!(
                r#"{{"thm":{{"name":2,"levelParams":[],"type":3,"value":{val},"all":[2]}}}}"#
            ));
            parse_lines(&ls, &["T"])
        };
        let p = build(false, false);
        let p_mut = build(false, true);
        let s = build(true, false);
        let an_p = analyze_export(&p).expect("analyze 24-member block bundle");
        let an_m = analyze_export(&p_mut).expect("analyze mutated 24-member block bundle");
        let rec_p = &an_p.targets()[0].other()[0];
        let rec_m = &an_m.targets()[0].other()[0];
        assert!(rec_p.impersonated_standard() && rec_m.impersonated_standard());
        assert_ne!(
            rec_p.canonical_digest().unwrap(),
            rec_m.canonical_digest().unwrap(),
            "bundle digest must hash the last sorted block member Mut_23.rec"
        );
        let cmp = compare_exports(&p, &s).expect("24-member mutual inductive must match");
        assert_eq!(cmp.targets()[0].compared_dep_count(), 3 * B + 1);
    }

    // 4. Worst-case boundary (3): 48 declarations sharing a 24-layer parametric DAG.
    {
        const DECLS: usize = 48;
        const DEPTH: usize = 24;
        let build = |is_stmt: bool| {
            let mut ls = vec![
                r#"{"in":1,"str":{"pre":0,"str":"sorryAx"}}"#.to_string(),
                r#"{"in":2,"str":{"pre":0,"str":"u"}}"#.to_string(),
                r#"{"in":3,"str":{"pre":0,"str":"v"}}"#.to_string(),
                r#"{"in":4,"str":{"pre":0,"str":"T"}}"#.to_string(),
            ];
            for i in 0..DECLS {
                ls.push(format!(
                    r#"{{"in":{},"str":{{"pre":0,"str":"P{i:02}"}}}}"#,
                    i + 5
                ));
            }
            ls.push(r#"{"il":1,"param":2}"#.into());
            ls.push(r#"{"il":2,"param":3}"#.into());
            ls.push(r#"{"il":3,"max":[1,2]}"#.into());
            ls.push(r#"{"ie":0,"sort":0}"#.into());
            ls.push(r#"{"ie":1,"const":{"name":1,"us":[]}}"#.into());
            ls.push(r#"{"ie":2,"sort":3}"#.into());
            let mut prev = 2usize;
            let mut next_e = 3usize;
            for _ in 0..DEPTH {
                let id = next_e;
                next_e += 1;
                ls.push(format!(
                    r#"{{"ie":{id},"app":{{"fn":{prev},"arg":{prev}}}}}"#
                ));
                prev = id;
            }
            let root_e = prev;
            let mut acc = 0usize;
            for i in 0..DECLS {
                let ce = next_e;
                next_e += 1;
                ls.push(format!(
                    r#"{{"ie":{ce},"const":{{"name":{},"us":[0,0]}}}}"#,
                    i + 5
                ));
                let ae = next_e;
                next_e += 1;
                ls.push(format!(r#"{{"ie":{ae},"app":{{"fn":{acc},"arg":{ce}}}}}"#));
                acc = ae;
            }
            ls.push(r#"{"axiom":{"name":1,"levelParams":[],"type":0,"isUnsafe":false}}"#.into());
            for i in 0..DECLS {
                let lps = if i % 2 == 0 { "[2,3]" } else { "[3,2]" };
                ls.push(format!(
                    r#"{{"def":{{"name":{},"levelParams":{lps},"type":{root_e},"value":{root_e},"hints":"opaque","safety":"safe","all":[{}]}}}}"#,
                    i + 5,
                    i + 5
                ));
            }
            let val = if is_stmt { 1 } else { 0 };
            ls.push(format!(
                r#"{{"thm":{{"name":4,"levelParams":[],"type":{acc},"value":{val},"all":[4]}}}}"#
            ));
            parse_lines(&ls, &["T"])
        };
        let p = build(false);
        let s = build(true);
        assert!(analyze_export(&p).is_ok());
        let cmp = compare_exports(&p, &s).expect("48 parametric decls must match");
        assert_eq!(cmp.targets()[0].compared_dep_count(), DECLS);
        // Each declaration resets parametric memo (`>= DECLS * DEPTH` steps)
        // while staying bounded by `O(DECLS * (E_p + E_s))` (never `2^DEPTH`).
        assert!(cmp.expr_comparison_steps() >= DECLS * DEPTH);
        assert!(cmp.expr_comparison_steps() <= (DECLS + 1) * (p.expr_count() + s.expr_count()));
        assert!(cmp.level_comparison_steps() <= (DECLS + 1) * (p.level_count() + s.level_count()));
    }

    // 5. Worst-case boundary (4): 48 distinct targets sharing a 48-decl
    //    parametric closure. Each target walks its own closure independently,
    //    while `CompareCtx::verified_shared` skips re-comparing the 48 shared
    //    parametric `def`s across targets so total comparison steps equal a
    //    single target's steps (directly catching removal of `verified_shared`).
    {
        const N: usize = 48;
        let build = |is_stmt: bool| {
            let mut ls = vec![
                r#"{"in":1,"str":{"pre":0,"str":"sorryAx"}}"#.to_string(),
                r#"{"in":2,"str":{"pre":0,"str":"u"}}"#.to_string(),
            ];
            for i in 0..N {
                ls.push(format!(
                    r#"{{"in":{},"str":{{"pre":0,"str":"D{i:02}"}}}}"#,
                    3 + i
                ));
            }
            for i in 0..N {
                ls.push(format!(
                    r#"{{"in":{},"str":{{"pre":0,"str":"Goal_{i:02}"}}}}"#,
                    3 + N + i
                ));
            }
            ls.push(r#"{"il":1,"param":2}"#.into());
            ls.push(r#"{"ie":0,"sort":0}"#.into());
            ls.push(r#"{"ie":1,"const":{"name":1,"us":[]}}"#.into());
            ls.push(r#"{"ie":2,"sort":1}"#.into());
            ls.push(r#"{"ie":3,"app":{"fn":2,"arg":2}}"#.into());
            let mut prev_e = 0usize;
            let mut next_e = 4usize;
            for i in 0..N {
                let ce = next_e;
                next_e += 1;
                ls.push(format!(
                    r#"{{"ie":{ce},"const":{{"name":{},"us":[0]}}}}"#,
                    3 + i
                ));
                let ae = next_e;
                next_e += 1;
                ls.push(format!(
                    r#"{{"ie":{ae},"app":{{"fn":{prev_e},"arg":{ce}}}}}"#
                ));
                prev_e = ae;
            }
            ls.push(r#"{"axiom":{"name":1,"levelParams":[],"type":0,"isUnsafe":false}}"#.into());
            for i in 0..N {
                ls.push(format!(
                    r#"{{"def":{{"name":{},"levelParams":[2],"type":2,"value":3,"hints":"opaque","safety":"safe","all":[{}]}}}}"#,
                    3 + i,
                    3 + i
                ));
            }
            let val = if is_stmt { 1 } else { 0 };
            let mut tnames = Vec::with_capacity(N);
            for i in 0..N {
                ls.push(format!(
                    r#"{{"thm":{{"name":{},"levelParams":[],"type":{prev_e},"value":{val},"all":[{}]}}}}"#,
                    3 + N + i,
                    3 + N + i
                ));
                tnames.push(format!("Goal_{i:02}"));
            }
            let trefs: Vec<&str> = tnames.iter().map(String::as_str).collect();
            parse_lines(&ls, &trefs)
        };
        let p = build(false);
        let s = build(true);
        let an = analyze_export(&p).expect("48 overlapping targets must analyze");
        assert_eq!(an.targets().len(), N);
        let cmp_one = compare_export_targets(&p, &s, &["Goal_00"])
            .expect("single overlapping target compare");
        let cmp_all = compare_exports(&p, &s).expect("48 overlapping targets must compare");
        assert_eq!(cmp_all.targets().len(), N);
        assert_eq!(
            cmp_all.expr_comparison_steps(),
            cmp_one.expr_comparison_steps(),
            "verified_shared must skip re-comparing 48 shared parametric defs across targets"
        );
        assert_eq!(
            cmp_all.level_comparison_steps(),
            cmp_one.level_comparison_steps(),
            "verified_shared must avoid extra parametric level steps across targets"
        );
    }
}

#[test]
fn synthetic_large_dual_export_memory_matches_analytical_model() {
    // Build a deterministic pair of ~1.6 MiB/side exports (~3.2 MiB combined
    // raw: 36,000 exprs, 2,000 names, 400 decls per side), retain both in
    // memory, run proof-side analysis + statement-side comparison, and check
    // `estimated_heap_bytes()` against the dual-side analytical memory model.
    const NAMES: usize = 2_000;
    const DECLS: usize = 400;
    const EXPRS_PER_DECL: usize = 90;

    let build_large = |is_stmt: bool| -> Vec<u8> {
        let mut out = header_line();
        out.push('\n');
        out.push_str(r#"{"in":1,"str":{"pre":0,"str":"sorryAx"}}"#);
        out.push('\n');
        out.push_str(r#"{"in":2,"str":{"pre":0,"str":"TargetLarge"}}"#);
        out.push('\n');
        for i in 0..NAMES {
            let id = 3 + i;
            out.push_str(&format!(
                r#"{{"in":{id},"str":{{"pre":0,"str":"Sym_{i:04}"}}}}"#
            ));
            out.push('\n');
        }
        out.push_str(r#"{"ie":0,"sort":0}"#);
        out.push('\n');
        out.push_str(r#"{"ie":1,"const":{"name":1,"us":[]}}"#);
        out.push('\n');
        let mut next_e = 2usize;
        let mut decl_roots = Vec::with_capacity(DECLS);
        for d in 0..DECLS {
            let mut acc = 0usize;
            for step in 0..EXPRS_PER_DECL {
                let id = next_e;
                next_e += 1;
                let rhs = if step == 0 && d > 0 {
                    // Chain each decl into the prior decl so all 400 sit in the
                    // target's statement-comparison closure.
                    let c_id = id;
                    out.push_str(&format!(
                        r#"{{"ie":{c_id},"const":{{"name":{},"us":[]}}}}"#,
                        3 + (d - 1)
                    ));
                    out.push('\n');
                    acc = c_id;
                    continue;
                } else {
                    acc
                };
                out.push_str(&format!(
                    r#"{{"ie":{id},"app":{{"fn":{acc},"arg":{rhs}}}}}"#
                ));
                out.push('\n');
                acc = id;
            }
            decl_roots.push(acc);
        }
        let last_ref = next_e;
        out.push_str(&format!(
            r#"{{"ie":{last_ref},"const":{{"name":{},"us":[]}}}}"#,
            3 + DECLS - 1
        ));
        out.push('\n');
        out.push_str(r#"{"axiom":{"name":1,"levelParams":[],"type":0,"isUnsafe":false}}"#);
        out.push('\n');
        for (d, &root) in decl_roots.iter().enumerate() {
            let cid = 3 + d;
            out.push_str(&format!(
                r#"{{"def":{{"name":{cid},"levelParams":[],"type":0,"value":{root},"hints":"opaque","safety":"safe","all":[{cid}]}}}}"#
            ));
            out.push('\n');
        }
        let val = if is_stmt { 1 } else { 0 };
        out.push_str(&format!(
            r#"{{"thm":{{"name":2,"levelParams":[],"type":{last_ref},"value":{val},"all":[2]}}}}"#
        ));
        out.push('\n');
        out.into_bytes()
    };

    let p_bytes = build_large(false);
    let s_bytes = build_large(true);
    assert!(
        p_bytes.len() > 1_500_000 && s_bytes.len() > 1_500_000,
        "expected >1.5 MiB per side, got proof={} stmt={}",
        p_bytes.len(),
        s_bytes.len()
    );

    let proof = parse_export_stream(
        &mut Cursor::new(&p_bytes),
        &["TargetLarge"],
        ExportLimits::default(),
    )
    .expect("parse large proof");
    let stmt = parse_export_stream(
        &mut Cursor::new(&s_bytes),
        &["TargetLarge"],
        ExportLimits::default(),
    )
    .expect("parse large stmt");

    let an = analyze_export(&proof).expect("analyze large proof");
    assert!(an.targets()[0].is_axiom_free());
    let cmp = compare_exports(&proof, &stmt).expect("compare large dual pair");
    assert_eq!(cmp.targets()[0].compared_dep_count(), DECLS);
    assert!(cmp.expr_comparison_steps() <= proof.expr_count() + stmt.expr_count());

    let p_heap = proof.estimated_heap_bytes();
    let s_heap = stmt.estimated_heap_bytes();
    let combined_raw = p_bytes.len() + s_bytes.len();
    let combined_heap = p_heap + s_heap;
    // Pin exact 64-bit table entry sizes relied upon by the documented
    // dual-side analytical memory model.
    #[cfg(target_pointer_width = "64")]
    {
        use krino_check::export::{
            DeclKind, DeclRecord, ExprNode, InductiveBlock, LevelNode, NameNode, RecursorRule,
        };
        use std::mem::size_of;
        assert_eq!(size_of::<NameNode>(), 32);
        assert_eq!(size_of::<LevelNode>(), 12);
        assert_eq!(size_of::<ExprNode>(), 24);
        assert_eq!(size_of::<RecursorRule>(), 16);
        assert_eq!(size_of::<InductiveBlock>(), 72);
        assert_eq!(size_of::<DeclKind>(), 88);
        assert_eq!(size_of::<DeclRecord>(), 120);

        // Check `estimated_heap_bytes()` directly against the power-of-two
        // analytical formula (`<= 5%` tolerance; expected within `< 1%`).
        let cap = |n: usize| if n == 0 { 0 } else { n.next_power_of_two() };
        let buckets = |n: usize| {
            if n == 0 {
                0
            } else {
                (n * 8).div_ceil(7).max(4).next_power_of_two()
            }
        };
        let (n, l, e, d) = (
            proof.unique_name_count(),
            proof.level_count(),
            proof.expr_count(),
            proof.decls().len(),
        );
        // Each `Sym_XXXX` segment is 8 bytes; `sorryAx` (7) and `TargetLarge` (11).
        let avg_seg = 8usize;
        let predicted_side = 32 * cap(n)
            + avg_seg * n
            + 41 * buckets(n)
            + avg_seg * n
            + 12 * cap(l)
            + 24 * cap(e)
            + 120 * cap(d)
            + 9 * buckets(d)
            + 4 * d;
        assert!(
            p_heap.abs_diff(predicted_side) * 20 <= p_heap,
            "proof heap {p_heap} deviated >5% from power-of-two analytical model {predicted_side}"
        );
        assert!(
            s_heap.abs_diff(predicted_side) * 20 <= s_heap,
            "stmt heap {s_heap} deviated >5% from power-of-two analytical model {predicted_side}"
        );
    }
    // Retained dual-side heap stays compact (< 4x raw NDJSON bytes) and above
    // the exact lower bound of compact `ExprNode` (24 B) + `DeclRecord` tables.
    assert!(
        combined_heap > (proof.expr_count() + stmt.expr_count()) * 24,
        "heap estimate {combined_heap} fell below 24 B/expr floor"
    );
    assert!(
        combined_heap < combined_raw * 4,
        "heap estimate {combined_heap} exceeded 4x raw bytes {combined_raw}"
    );
    let vm_hwm_kib = fs::read_to_string("/proc/self/status").ok().and_then(|s| {
        s.lines().find_map(|l| {
            l.strip_prefix("VmHWM:")?
                .split_whitespace()
                .next()?
                .parse::<u64>()
                .ok()
        })
    });
    if let Some(hwm) = vm_hwm_kib {
        assert!(hwm > 0 && hwm < 512 * 1024, "unexpected VmHWM={hwm} KiB");
    }
    println!(
        "SYNTH_MEM proof_raw={} proof_n={} proof_l={} proof_e={} proof_d={} proof_heap={} stmt_raw={} stmt_heap={} combined_raw={} combined_heap={} vm_hwm_kib={:?}",
        p_bytes.len(),
        proof.unique_name_count(),
        proof.level_count(),
        proof.expr_count(),
        proof.decls().len(),
        p_heap,
        s_bytes.len(),
        s_heap,
        combined_raw,
        combined_heap,
        vm_hwm_kib,
    );
}
