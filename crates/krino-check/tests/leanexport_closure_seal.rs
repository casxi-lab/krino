#![forbid(unsafe_code)]

//! Pinned-toolchain integration test compiling corpus modules, exporting them
//! with `leanexport`, validating format 3.1.0 closure, sealing and opening via
//! `open_for_check`, verifying closure self-sufficiency with
//! `leanchecker-paranoid --from-export`, and testing post-check reverification.

use std::collections::HashMap;
use std::fs;
use std::io::{BufReader, Cursor};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};

use krino_check::export::{
    BinderInfo, DeclKind, ExportErrorKind, ExportLimits, ExprId, ExprNode, LevelId, LevelNode,
    NameComponent, NameId, NameNode, ParsedExport, QuotKind, ReducibilityHints,
    load_proof_from_handoff, parse_export_stream, validate_export_stream,
};
use krino_check::json::{JsonValue, parse_json_line};
use krino_check::seal::{SealBundleRequest, open_for_check, seal_export_bundle};
use krino_check::sha256::sha256;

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

struct Toolchain {
    root: PathBuf,
    lean: PathBuf,
    leanexport: PathBuf,
    paranoid: PathBuf,
}

impl Toolchain {
    fn from_env() -> Self {
        let root = match std::env::var_os("KRINO_LEAN_TOOLCHAIN_DIR") {
            Some(v) if !v.is_empty() => PathBuf::from(v),
            _ => panic!(
                "KRINO_LEAN_TOOLCHAIN_DIR must be set to the unpacked pinned Lean toolchain directory"
            ),
        };
        let bin = root.join("bin");
        let lean = bin.join("lean");
        let leanexport = bin.join("leanexport");
        let paranoid = bin.join("leanchecker-paranoid");
        for (name, p) in [
            ("lean", &lean),
            ("leanexport", &leanexport),
            ("leanchecker-paranoid", &paranoid),
        ] {
            assert!(
                p.is_file(),
                "pinned {name} binary not found at {}",
                p.display()
            );
        }
        Self {
            root,
            lean,
            leanexport,
            paranoid,
        }
    }

    fn compile_and_export(
        &self,
        work_dir: &Path,
        module: &str,
        source: &str,
        targets: &[&str],
    ) -> Vec<u8> {
        let lean_file = format!("{module}.lean");
        let olean_file = format!("{module}.olean");
        fs::write(work_dir.join(&lean_file), source).expect("write lean source");

        let compile = Command::new(&self.lean)
            .args(["-o", &olean_file, &lean_file])
            .current_dir(work_dir)
            .env_clear()
            .stdin(Stdio::null())
            .output()
            .unwrap_or_else(|e| panic!("failed to run {}: {e}", self.lean.display()));
        assert!(
            compile.status.success(),
            "lean failed on {module} ({}): stdout={:?} stderr={:?}",
            compile.status,
            String::from_utf8_lossy(&compile.stdout),
            String::from_utf8_lossy(&compile.stderr),
        );

        let mut args: Vec<&str> = vec![module, "--"];
        args.extend_from_slice(targets);
        let export = Command::new(&self.leanexport)
            .args(args)
            .current_dir(work_dir)
            .env_clear()
            .env("LEAN_SYSROOT", &self.root)
            .env("LEAN_PATH", work_dir)
            .env("LEAN_ABORT_ON_PANIC", "1")
            .stdin(Stdio::null())
            .output()
            .unwrap_or_else(|e| panic!("failed to run {}: {e}", self.leanexport.display()));
        assert!(
            export.status.success(),
            "leanexport failed on {module} ({}): stdout={:?} stderr={:?}",
            export.status,
            String::from_utf8_lossy(&export.stdout),
            String::from_utf8_lossy(&export.stderr),
        );
        export.stdout
    }

    fn verify_closure_oracle(&self, export_path: &Path) {
        let out = Command::new(&self.paranoid)
            .arg("--from-export")
            .arg(export_path)
            .env_clear()
            .env("LEAN_ABORT_ON_PANIC", "1")
            .stdin(Stdio::null())
            .output()
            .unwrap_or_else(|e| panic!("failed to run {}: {e}", self.paranoid.display()));
        assert!(
            out.status.success(),
            "leanchecker-paranoid rejected {} ({}): stdout={:?} stderr={:?}",
            export_path.display(),
            out.status,
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr),
        );
    }

    fn verify_closure_oracle_rejects(&self, export_path: &Path, expected_name: &str) {
        let out = Command::new(&self.paranoid)
            .arg("--from-export")
            .arg(export_path)
            .env_clear()
            .env("LEAN_ABORT_ON_PANIC", "1")
            .stdin(Stdio::null())
            .output()
            .unwrap_or_else(|e| panic!("failed to run {}: {e}", self.paranoid.display()));
        let stdout = String::from_utf8_lossy(&out.stdout);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            out.status.code().is_some_and(|code| code != 0),
            "leanchecker-paranoid did not exit with a non-zero code on {} ({}): stdout={stdout:?} stderr={stderr:?}",
            export_path.display(),
            out.status,
        );
        assert!(
            mentions_constant(&stdout, expected_name) || mentions_constant(&stderr, expected_name),
            "leanchecker-paranoid rejection of {} ({}) did not name exact constant {expected_name:?}: stdout={stdout:?} stderr={stderr:?}",
            export_path.display(),
            out.status,
        );
    }
}

fn mentions_constant(output: &str, name: &str) -> bool {
    output
        .split(|c: char| !(c.is_alphanumeric() || matches!(c, '_' | '.' | '\'' | '!' | '?')))
        .any(|t| {
            let t = t.trim_end_matches('.');
            t.strip_prefix('\'')
                .and_then(|s| s.strip_suffix('\''))
                .unwrap_or(t)
                == name
        })
}

/// Removes the declaration line defining `target_path` (e.g. `&["Nat"]` or
/// `&["Char", "ofNat"]`) from a real format 3.1.0 NDJSON export.
fn strip_declaration(export_bytes: &[u8], target_path: &[&str]) -> Vec<u8> {
    let text = std::str::from_utf8(export_bytes).expect("export is UTF-8");
    let mut parents: HashMap<u64, (u64, String)> = HashMap::new();
    let mut target_id: Option<u64> = None;
    let mut kept = String::with_capacity(export_bytes.len());
    let mut removed = 0usize;

    let matches_target = |id: u64, parents: &HashMap<u64, (u64, String)>| -> bool {
        let mut rev = Vec::new();
        let mut cur = id;
        while cur != 0 {
            let Some((p, seg)) = parents.get(&cur) else {
                return false;
            };
            rev.push(seg.as_str());
            cur = *p;
        }
        rev.reverse();
        rev.as_slice() == target_path
    };

    for (idx, line) in text.lines().enumerate() {
        if idx == 0 {
            kept.push_str(line);
            kept.push('\n');
            continue;
        }
        let JsonValue::Object(obj) = parse_json_line(line, 32).expect("valid export JSON line")
        else {
            panic!("export line must be JSON object");
        };
        if let Some(JsonValue::Number(n_str)) = obj.get("in") {
            let id: u64 = n_str.parse().unwrap();
            if let Some(JsonValue::Object(s_obj)) = obj.get("str") {
                let JsonValue::Number(pre) = &s_obj["pre"] else {
                    panic!("pre")
                };
                let JsonValue::String(seg) = &s_obj["str"] else {
                    panic!("str")
                };
                parents.insert(id, (pre.parse().unwrap(), seg.clone()));
                if matches_target(id, &parents) {
                    target_id = Some(id);
                }
            }
        } else if let Some(tid) = target_id {
            let defines_tid = |o: &std::collections::BTreeMap<String, JsonValue>| -> bool {
                let check_name = |v: &JsonValue| matches!(v, JsonValue::Object(m) if matches!(m.get("name"), Some(JsonValue::Number(s)) if s.parse::<u64>().ok() == Some(tid)));
                for k in ["axiom", "def", "opaque", "thm", "quot"] {
                    if let Some(v) = o.get(k)
                        && check_name(v)
                    {
                        return true;
                    }
                }
                if let Some(JsonValue::Object(ind)) = o.get("inductive") {
                    for arr_key in ["types", "ctors", "recs"] {
                        if let Some(JsonValue::Array(items)) = ind.get(arr_key)
                            && items.iter().any(check_name)
                        {
                            return true;
                        }
                    }
                }
                false
            };
            if defines_tid(&obj) {
                removed += 1;
                continue;
            }
        }
        kept.push_str(line);
        kept.push('\n');
    }

    assert_eq!(
        removed, 1,
        "expected to remove exactly 1 declaration for {target_path:?}, removed {removed}"
    );
    kept.into_bytes()
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum OwnedComp {
    Str(String),
    Num(u64),
}

enum RawName {
    Anonymous,
    Str { parent: usize, seg: String },
    Num { parent: usize, idx: u64 },
}

enum RawLevel {
    Zero,
    Succ(u32),
    Max(u32, u32),
    Imax(u32, u32),
    Param(usize),
}

enum RawExpr {
    BVar(u64),
    Sort(u32),
    Const {
        name: usize,
        us: Vec<u32>,
    },
    App {
        func: u32,
        arg: u32,
    },
    Lam {
        name: usize,
        ty: u32,
        body: u32,
        info: BinderInfo,
    },
    ForallE {
        name: usize,
        ty: u32,
        body: u32,
        info: BinderInfo,
    },
    LetE {
        name: usize,
        ty: u32,
        value: u32,
        body: u32,
        nondep: bool,
    },
    Proj {
        type_name: usize,
        idx: u64,
        struct_expr: u32,
    },
    NatVal(String),
    StrVal(String),
}

fn j_u64(v: &JsonValue) -> u64 {
    let JsonValue::Number(s) = v else {
        panic!("expected number, got {v:?}");
    };
    s.parse().expect("u64")
}

fn j_u32(v: &JsonValue) -> u32 {
    u32::try_from(j_u64(v)).expect("u32")
}

fn j_usize(v: &JsonValue) -> usize {
    usize::try_from(j_u64(v)).expect("usize")
}

fn j_str(v: &JsonValue) -> &str {
    let JsonValue::String(s) = v else {
        panic!("expected string, got {v:?}");
    };
    s.as_str()
}

fn j_bool(v: &JsonValue) -> bool {
    let JsonValue::Bool(b) = v else {
        panic!("expected bool, got {v:?}");
    };
    *b
}

fn j_obj(v: &JsonValue) -> &std::collections::BTreeMap<String, JsonValue> {
    let JsonValue::Object(m) = v else {
        panic!("expected object, got {v:?}");
    };
    m
}

fn j_arr(v: &JsonValue) -> &[JsonValue] {
    let JsonValue::Array(a) = v else {
        panic!("expected array, got {v:?}");
    };
    a.as_slice()
}

fn j_binder_info(s: &str) -> BinderInfo {
    match s {
        "default" => BinderInfo::Default,
        "implicit" => BinderInfo::Implicit,
        "strictImplicit" => BinderInfo::StrictImplicit,
        "instImplicit" => BinderInfo::InstImplicit,
        other => panic!("unexpected binderInfo {other:?}"),
    }
}

fn expand_raw_name(raw_names: &[RawName], mut id: usize) -> Vec<OwnedComp> {
    let mut parts = Vec::new();
    while id != 0 {
        match &raw_names[id] {
            RawName::Anonymous => break,
            RawName::Str { parent, seg } => {
                parts.push(OwnedComp::Str(seg.clone()));
                id = *parent;
            }
            RawName::Num { parent, idx } => {
                parts.push(OwnedComp::Num(*idx));
                id = *parent;
            }
        }
    }
    parts.reverse();
    parts
}

fn parsed_name_owned(parsed: &ParsedExport, id: NameId) -> Vec<OwnedComp> {
    parsed
        .name_components(id)
        .into_iter()
        .map(|c| match c {
            NameComponent::Str(s) => OwnedComp::Str(s.to_owned()),
            NameComponent::Num(n) => OwnedComp::Num(n),
        })
        .collect()
}

fn assert_name_eq(raw_names: &[RawName], raw_id: usize, parsed: &ParsedExport, pid: NameId) {
    assert_eq!(
        expand_raw_name(raw_names, raw_id),
        parsed_name_owned(parsed, pid),
        "retained NameId mismatch for raw name {raw_id}"
    );
}

fn assert_name_list_eq(
    raw_names: &[RawName],
    raw_arr: &[JsonValue],
    parsed: &ParsedExport,
    pids: &[NameId],
) {
    assert_eq!(raw_arr.len(), pids.len(), "name list length mismatch");
    for (rv, &pid) in raw_arr.iter().zip(pids.iter()) {
        assert_name_eq(raw_names, j_usize(rv), parsed, pid);
    }
}

fn lookup_raw_in_parsed(raw_names: &[RawName], raw_id: usize, parsed: &ParsedExport) -> NameId {
    let owned = expand_raw_name(raw_names, raw_id);
    let borrowed: Vec<NameComponent<'_>> = owned
        .iter()
        .map(|c| match c {
            OwnedComp::Str(s) => NameComponent::Str(s.as_str()),
            OwnedComp::Num(n) => NameComponent::Num(*n),
        })
        .collect();
    parsed
        .lookup_name(&borrowed)
        .unwrap_or_else(|| panic!("parsed export missing name {owned:?}"))
}

struct RawTables {
    names: Vec<RawName>,
    levels: Vec<RawLevel>,
    exprs: Vec<RawExpr>,
}

fn verify_level_dag(raw: &RawTables, parsed: &ParsedExport, root: LevelId, visited: &mut [bool]) {
    let mut stack = vec![root];
    while let Some(lid) = stack.pop() {
        let idx = lid.raw() as usize;
        if visited[idx] {
            continue;
        }
        visited[idx] = true;
        match (&raw.levels[idx], parsed.level(lid)) {
            (RawLevel::Zero, LevelNode::Zero) => {}
            (RawLevel::Succ(a), LevelNode::Succ(pa)) => {
                assert_eq!(*a, pa.raw());
                stack.push(pa);
            }
            (RawLevel::Max(a, b), LevelNode::Max(pa, pb)) => {
                assert_eq!((*a, *b), (pa.raw(), pb.raw()));
                stack.push(pa);
                stack.push(pb);
            }
            (RawLevel::Imax(a, b), LevelNode::Imax(pa, pb)) => {
                assert_eq!((*a, *b), (pa.raw(), pb.raw()));
                stack.push(pa);
                stack.push(pb);
            }
            (RawLevel::Param(n), LevelNode::Param(pn)) => {
                assert_name_eq(&raw.names, *n, parsed, pn);
            }
            (_, other) => panic!("level mismatch at il:{idx}, retained {other:?}"),
        }
    }
}

fn verify_expr_dag(
    raw: &RawTables,
    parsed: &ParsedExport,
    root: ExprId,
    visited_exprs: &mut [bool],
    visited_levels: &mut [bool],
) {
    let mut stack = vec![root];
    while let Some(eid) = stack.pop() {
        let idx = eid.raw() as usize;
        if visited_exprs[idx] {
            continue;
        }
        visited_exprs[idx] = true;
        match (&raw.exprs[idx], parsed.expr(eid)) {
            (RawExpr::BVar(i), ExprNode::BVar(pi)) => assert_eq!(*i, pi),
            (RawExpr::Sort(l), ExprNode::Sort(pl)) => {
                assert_eq!(*l, pl.raw());
                verify_level_dag(raw, parsed, pl, visited_levels);
            }
            (RawExpr::Const { name, us }, ExprNode::Const { name: pn, levels }) => {
                assert_name_eq(&raw.names, *name, parsed, pn);
                let pl = parsed.const_levels(levels);
                assert_eq!(
                    us.len(),
                    pl.len(),
                    "const level arg count mismatch at ie:{idx}"
                );
                for (&ru, &pu) in us.iter().zip(pl.iter()) {
                    assert_eq!(ru, pu.raw());
                    verify_level_dag(raw, parsed, pu, visited_levels);
                }
            }
            (RawExpr::App { func, arg }, ExprNode::App { func: pf, arg: pa }) => {
                assert_eq!((*func, *arg), (pf.raw(), pa.raw()));
                stack.push(pf);
                stack.push(pa);
            }
            (
                RawExpr::Lam {
                    name,
                    ty,
                    body,
                    info,
                },
                ExprNode::Lam {
                    name: pn,
                    ty: pt,
                    body: pb,
                    info: pi,
                },
            ) => {
                assert_name_eq(&raw.names, *name, parsed, pn);
                assert_eq!((*ty, *body, *info), (pt.raw(), pb.raw(), pi));
                stack.push(pt);
                stack.push(pb);
            }
            (
                RawExpr::ForallE {
                    name,
                    ty,
                    body,
                    info,
                },
                ExprNode::ForallE {
                    name: pn,
                    ty: pt,
                    body: pb,
                    info: pi,
                },
            ) => {
                assert_name_eq(&raw.names, *name, parsed, pn);
                assert_eq!((*ty, *body, *info), (pt.raw(), pb.raw(), pi));
                stack.push(pt);
                stack.push(pb);
            }
            (
                RawExpr::LetE {
                    name,
                    ty,
                    value,
                    body,
                    nondep,
                },
                ExprNode::LetE {
                    name: pn,
                    ty: pt,
                    value: pv,
                    body: pb,
                    nondep: pnd,
                },
            ) => {
                assert_name_eq(&raw.names, *name, parsed, pn);
                assert_eq!(
                    (*ty, *value, *body, *nondep),
                    (pt.raw(), pv.raw(), pb.raw(), pnd)
                );
                stack.push(pt);
                stack.push(pv);
                stack.push(pb);
            }
            (
                RawExpr::Proj {
                    type_name,
                    idx: pidx,
                    struct_expr,
                },
                ExprNode::Proj {
                    type_name: ptn,
                    idx: ppidx,
                    struct_expr: ps,
                },
            ) => {
                assert_name_eq(&raw.names, *type_name, parsed, ptn);
                assert_eq!((*pidx, *struct_expr), (ppidx, ps.raw()));
                stack.push(ps);
            }
            (RawExpr::NatVal(s), ExprNode::NatVal(lit)) => assert_eq!(s, parsed.nat_val(lit)),
            (RawExpr::StrVal(s), ExprNode::StrVal(lit)) => assert_eq!(s, parsed.str_val(lit)),
            (_, other) => panic!("expr mismatch at ie:{idx}, retained {other:?}"),
        }
    }
}

/// Independently parses the real format 3.1.0 export with `parse_json_line` and
/// checks every declaration and every reachable expression/level node field-by-field
/// against `ParsedExport`.
fn verify_parsed_against_raw_json(export_bytes: &[u8], parsed: &ParsedExport) {
    let text = std::str::from_utf8(export_bytes).expect("export UTF-8");
    let mut raw_names = vec![RawName::Anonymous];
    let mut raw_levels = vec![RawLevel::Zero];
    let mut raw_exprs: Vec<RawExpr> = Vec::new();
    let mut decl_objs: Vec<(&'static str, JsonValue)> = Vec::new();

    for (line_idx, line) in text.lines().enumerate() {
        if line_idx == 0 {
            continue;
        }
        let JsonValue::Object(mut obj) = parse_json_line(line, 32).expect("valid export JSON")
        else {
            panic!("export line must be JSON object");
        };
        if let Some(id_v) = obj.remove("in") {
            assert_eq!(j_usize(&id_v), raw_names.len());
            if let Some(s) = obj.remove("str") {
                let m = j_obj(&s);
                raw_names.push(RawName::Str {
                    parent: j_usize(&m["pre"]),
                    seg: j_str(&m["str"]).to_owned(),
                });
            } else if let Some(n) = obj.remove("num") {
                let m = j_obj(&n);
                raw_names.push(RawName::Num {
                    parent: j_usize(&m["pre"]),
                    idx: j_u64(&m["i"]),
                });
            } else {
                panic!("unexpected name line: {line}");
            }
        } else if let Some(id_v) = obj.remove("il") {
            assert_eq!(j_usize(&id_v), raw_levels.len());
            if let Some(v) = obj.remove("succ") {
                raw_levels.push(RawLevel::Succ(j_u32(&v)));
            } else if let Some(v) = obj.remove("param") {
                raw_levels.push(RawLevel::Param(j_usize(&v)));
            } else if let Some(v) = obj.remove("max") {
                let a = j_arr(&v);
                raw_levels.push(RawLevel::Max(j_u32(&a[0]), j_u32(&a[1])));
            } else if let Some(v) = obj.remove("imax") {
                let a = j_arr(&v);
                raw_levels.push(RawLevel::Imax(j_u32(&a[0]), j_u32(&a[1])));
            } else {
                panic!("unexpected level line: {line}");
            }
        } else if let Some(id_v) = obj.remove("ie") {
            assert_eq!(j_usize(&id_v), raw_exprs.len());
            let expr = if let Some(v) = obj.remove("bvar") {
                RawExpr::BVar(j_u64(&v))
            } else if let Some(v) = obj.remove("sort") {
                RawExpr::Sort(j_u32(&v))
            } else if let Some(v) = obj.remove("natVal") {
                RawExpr::NatVal(j_str(&v).to_owned())
            } else if let Some(v) = obj.remove("strVal") {
                RawExpr::StrVal(j_str(&v).to_owned())
            } else if let Some(v) = obj.remove("const") {
                let m = j_obj(&v);
                RawExpr::Const {
                    name: j_usize(&m["name"]),
                    us: j_arr(&m["us"]).iter().map(j_u32).collect(),
                }
            } else if let Some(v) = obj.remove("app") {
                let m = j_obj(&v);
                RawExpr::App {
                    func: j_u32(&m["fn"]),
                    arg: j_u32(&m["arg"]),
                }
            } else if let Some(v) = obj.remove("lam") {
                let m = j_obj(&v);
                RawExpr::Lam {
                    name: j_usize(&m["name"]),
                    ty: j_u32(&m["type"]),
                    body: j_u32(&m["body"]),
                    info: j_binder_info(j_str(&m["binderInfo"])),
                }
            } else if let Some(v) = obj.remove("forallE") {
                let m = j_obj(&v);
                RawExpr::ForallE {
                    name: j_usize(&m["name"]),
                    ty: j_u32(&m["type"]),
                    body: j_u32(&m["body"]),
                    info: j_binder_info(j_str(&m["binderInfo"])),
                }
            } else if let Some(v) = obj.remove("letE") {
                let m = j_obj(&v);
                RawExpr::LetE {
                    name: j_usize(&m["name"]),
                    ty: j_u32(&m["type"]),
                    value: j_u32(&m["value"]),
                    body: j_u32(&m["body"]),
                    nondep: j_bool(&m["nondep"]),
                }
            } else if let Some(v) = obj.remove("proj") {
                let m = j_obj(&v);
                RawExpr::Proj {
                    type_name: j_usize(&m["typeName"]),
                    idx: j_u64(&m["idx"]),
                    struct_expr: j_u32(&m["struct"]),
                }
            } else {
                panic!("unexpected expr line: {line}");
            };
            raw_exprs.push(expr);
        } else {
            let (kind_tag, payload) = ["axiom", "quot", "def", "opaque", "thm", "inductive"]
                .into_iter()
                .find_map(|k| obj.remove(k).map(|v| (k, v)))
                .unwrap_or_else(|| panic!("unexpected declaration line: {line}"));
            decl_objs.push((kind_tag, payload));
        }
    }

    let raw = RawTables {
        names: raw_names,
        levels: raw_levels,
        exprs: raw_exprs,
    };
    assert_eq!(parsed.unique_name_count(), raw.names.len());
    assert_eq!(parsed.level_count(), raw.levels.len());
    assert_eq!(parsed.expr_count(), raw.exprs.len());

    let mut visited_exprs = vec![false; raw.exprs.len()];
    let mut visited_levels = vec![false; raw.levels.len()];
    let mut expected_decl_order: Vec<NameId> = Vec::new();
    let mut checked_decls = 0usize;

    for (kind_tag, payload) in &decl_objs {
        if *kind_tag == "inductive" {
            let ind = j_obj(payload);
            let types = j_arr(&ind["types"]);
            let ctors = j_arr(&ind["ctors"]);
            let recs = j_arr(&ind["recs"]);

            let first_tid =
                lookup_raw_in_parsed(&raw.names, j_usize(&j_obj(&types[0])["name"]), parsed);
            let block_id = parsed
                .decl(first_tid)
                .expect("first inductive type")
                .inductive_block()
                .expect("inductive block");
            let block = parsed.inductive_block(block_id);
            assert_eq!(block.types().len(), types.len());
            assert_eq!(block.ctors().len(), ctors.len());
            assert_eq!(block.recs().len(), recs.len());

            for (i, item) in types.iter().enumerate() {
                let m = j_obj(item);
                let raw_name = j_usize(&m["name"]);
                let nid = lookup_raw_in_parsed(&raw.names, raw_name, parsed);
                assert_eq!(block.types()[i], nid);
                expected_decl_order.push(nid);
                let decl = parsed.decl(nid).expect("inductive type decl");
                assert_eq!(decl.name(), nid);
                assert_name_list_eq(
                    &raw.names,
                    j_arr(&m["levelParams"]),
                    parsed,
                    decl.level_params(),
                );
                assert_eq!(decl.ty().raw(), j_u32(&m["type"]));
                verify_expr_dag(
                    &raw,
                    parsed,
                    decl.ty(),
                    &mut visited_exprs,
                    &mut visited_levels,
                );
                match decl.kind() {
                    DeclKind::InductiveType {
                        block: b,
                        num_params,
                        num_indices,
                        all,
                        ctors: dc,
                        num_nested,
                        is_rec,
                        is_reflexive,
                    } => {
                        assert_eq!(*b, block_id);
                        assert_eq!(*num_params, j_u64(&m["numParams"]));
                        assert_eq!(*num_indices, j_u64(&m["numIndices"]));
                        assert_eq!(*num_nested, j_u64(&m["numNested"]));
                        assert_eq!(*is_rec, j_bool(&m["isRec"]));
                        assert_eq!(*is_reflexive, j_bool(&m["isReflexive"]));
                        assert_name_list_eq(&raw.names, j_arr(&m["all"]), parsed, all);
                        assert_name_list_eq(&raw.names, j_arr(&m["ctors"]), parsed, dc);
                    }
                    other => panic!("expected InductiveType, got {other:?}"),
                }
                checked_decls += 1;
            }
            for (i, item) in ctors.iter().enumerate() {
                let m = j_obj(item);
                let raw_name = j_usize(&m["name"]);
                let nid = lookup_raw_in_parsed(&raw.names, raw_name, parsed);
                assert_eq!(block.ctors()[i], nid);
                expected_decl_order.push(nid);
                let decl = parsed.decl(nid).expect("inductive ctor decl");
                assert_eq!(decl.name(), nid);
                assert_name_list_eq(
                    &raw.names,
                    j_arr(&m["levelParams"]),
                    parsed,
                    decl.level_params(),
                );
                assert_eq!(decl.ty().raw(), j_u32(&m["type"]));
                verify_expr_dag(
                    &raw,
                    parsed,
                    decl.ty(),
                    &mut visited_exprs,
                    &mut visited_levels,
                );
                match decl.kind() {
                    DeclKind::InductiveCtor {
                        block: b,
                        induct,
                        cidx,
                        num_params,
                        num_fields,
                    } => {
                        assert_eq!(*b, block_id);
                        assert_name_eq(&raw.names, j_usize(&m["induct"]), parsed, *induct);
                        assert_eq!(*cidx, j_u64(&m["cidx"]));
                        assert_eq!(*num_params, j_u64(&m["numParams"]));
                        assert_eq!(*num_fields, j_u64(&m["numFields"]));
                    }
                    other => panic!("expected InductiveCtor, got {other:?}"),
                }
                checked_decls += 1;
            }
            for (i, item) in recs.iter().enumerate() {
                let m = j_obj(item);
                let raw_name = j_usize(&m["name"]);
                let nid = lookup_raw_in_parsed(&raw.names, raw_name, parsed);
                assert_eq!(block.recs()[i], nid);
                expected_decl_order.push(nid);
                let decl = parsed.decl(nid).expect("inductive rec decl");
                assert_eq!(decl.name(), nid);
                assert_name_list_eq(
                    &raw.names,
                    j_arr(&m["levelParams"]),
                    parsed,
                    decl.level_params(),
                );
                assert_eq!(decl.ty().raw(), j_u32(&m["type"]));
                verify_expr_dag(
                    &raw,
                    parsed,
                    decl.ty(),
                    &mut visited_exprs,
                    &mut visited_levels,
                );
                match decl.kind() {
                    DeclKind::InductiveRec {
                        block: b,
                        all,
                        num_params,
                        num_indices,
                        num_motives,
                        num_minors,
                        rules,
                        k,
                    } => {
                        assert_eq!(*b, block_id);
                        assert_name_list_eq(&raw.names, j_arr(&m["all"]), parsed, all);
                        assert_eq!(*num_params, j_u64(&m["numParams"]));
                        assert_eq!(*num_indices, j_u64(&m["numIndices"]));
                        assert_eq!(*num_motives, j_u64(&m["numMotives"]));
                        assert_eq!(*num_minors, j_u64(&m["numMinors"]));
                        assert_eq!(*k, j_bool(&m["k"]));
                        let raw_rules = j_arr(&m["rules"]);
                        assert_eq!(raw_rules.len(), rules.len());
                        for (rr, pr) in raw_rules.iter().zip(rules.iter()) {
                            let rm = j_obj(rr);
                            assert_name_eq(&raw.names, j_usize(&rm["ctor"]), parsed, pr.ctor());
                            assert_eq!(j_u64(&rm["nfields"]), pr.nfields());
                            assert_eq!(j_u32(&rm["rhs"]), pr.rhs().raw());
                            verify_expr_dag(
                                &raw,
                                parsed,
                                pr.rhs(),
                                &mut visited_exprs,
                                &mut visited_levels,
                            );
                        }
                    }
                    other => panic!("expected InductiveRec, got {other:?}"),
                }
                checked_decls += 1;
            }
            continue;
        }

        let m = j_obj(payload);
        let raw_name = j_usize(&m["name"]);
        let nid = lookup_raw_in_parsed(&raw.names, raw_name, parsed);
        expected_decl_order.push(nid);
        let decl = parsed.decl(nid).expect("simple decl");
        assert_eq!(decl.name(), nid);
        assert_name_list_eq(
            &raw.names,
            j_arr(&m["levelParams"]),
            parsed,
            decl.level_params(),
        );
        assert_eq!(decl.ty().raw(), j_u32(&m["type"]));
        verify_expr_dag(
            &raw,
            parsed,
            decl.ty(),
            &mut visited_exprs,
            &mut visited_levels,
        );
        match (*kind_tag, decl.kind()) {
            ("axiom", DeclKind::Axiom) => {}
            ("quot", DeclKind::Quot { kind }) => {
                let expected = match j_str(&m["kind"]) {
                    "type" => QuotKind::Type,
                    "ctor" => QuotKind::Ctor,
                    "lift" => QuotKind::Lift,
                    "ind" => QuotKind::Ind,
                    other => panic!("unexpected quot kind {other:?}"),
                };
                assert_eq!(*kind, expected);
            }
            ("def", DeclKind::Def { value, hints, all }) => {
                assert_eq!(value.raw(), j_u32(&m["value"]));
                let expected_hints = match &m["hints"] {
                    JsonValue::String(s) if s == "opaque" => ReducibilityHints::Opaque,
                    JsonValue::String(s) if s == "abbrev" => ReducibilityHints::Abbrev,
                    JsonValue::Object(hm) => ReducibilityHints::Regular(j_u32(&hm["regular"])),
                    other => panic!("unexpected hints {other:?}"),
                };
                assert_eq!(*hints, expected_hints);
                assert_name_list_eq(&raw.names, j_arr(&m["all"]), parsed, all);
                verify_expr_dag(
                    &raw,
                    parsed,
                    *value,
                    &mut visited_exprs,
                    &mut visited_levels,
                );
            }
            ("opaque", DeclKind::Opaque { value, all }) => {
                assert_eq!(value.raw(), j_u32(&m["value"]));
                assert_name_list_eq(&raw.names, j_arr(&m["all"]), parsed, all);
                verify_expr_dag(
                    &raw,
                    parsed,
                    *value,
                    &mut visited_exprs,
                    &mut visited_levels,
                );
            }
            ("thm", DeclKind::Thm { value, all }) => {
                assert_eq!(value.raw(), j_u32(&m["value"]));
                assert_name_list_eq(&raw.names, j_arr(&m["all"]), parsed, all);
                verify_expr_dag(
                    &raw,
                    parsed,
                    *value,
                    &mut visited_exprs,
                    &mut visited_levels,
                );
            }
            (tag, other) => panic!("decl kind mismatch for {tag}: retained {other:?}"),
        }
        checked_decls += 1;
    }

    assert_eq!(checked_decls, parsed.decls().len());
    let actual_decl_order: Vec<NameId> = parsed.decls().iter().map(|d| d.name()).collect();
    assert_eq!(
        actual_decl_order, expected_decl_order,
        "parsed.decls() stream declaration order mismatch"
    );
    assert!(
        visited_exprs.iter().all(|&v| v),
        "expected every exported ie record to be reached from declarations ({} unvisited)",
        visited_exprs.iter().filter(|&&v| !v).count()
    );
}

#[test]
#[ignore = "requires pinned Lean toolchain"]
fn pinned_corpus_exports_validate_seal_open_check_oracle_and_reverify() {
    let tc = Toolchain::from_env();
    let exporter_sha = sha256(&fs::read(&tc.leanexport).expect("read leanexport"));
    let corpus_dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../corpus/core");
    let tmp = TempDir::new("krino-corpus-seal");
    let priv_parent = tmp.path().join("private");
    fs::create_dir(&priv_parent).unwrap();

    let positive_cases: &[(&str, &str, &[&str])] = &[
        ("induction", "InductionCase", &["total_append"]),
        ("indexed", "IndexedCase", &["Vec.length_toList"]),
        (
            "quotient",
            "QuotientCase",
            &["Same.equivalence", "Difference.shift"],
        ),
        (
            "numbers",
            "NumbersCase",
            &["factors_of_mersenne_67", "remainder"],
        ),
        ("recursion", "RecursionCase", &["euclid_zero"]),
    ];

    let mut induction_export: Option<Vec<u8>> = None;
    let mut numbers_export: Option<Vec<u8>> = None;

    for (idx, &(file_stem, module_name, targets)) in positive_cases.iter().enumerate() {
        let src_path = corpus_dir.join(format!("{file_stem}.lean"));
        let source = fs::read_to_string(&src_path)
            .unwrap_or_else(|e| panic!("read {}: {e}", src_path.display()));
        let work_dir = tmp.path().join(format!("work-{file_stem}"));
        fs::create_dir(&work_dir).unwrap();

        let export_bytes = tc.compile_and_export(&work_dir, module_name, &source, targets);
        let mut reader = BufReader::new(Cursor::new(export_bytes.as_slice()));
        let validated = validate_export_stream(&mut reader, targets, ExportLimits::default())
            .unwrap_or_else(|e| panic!("validate_export_stream failed for {file_stem}: {e}"));
        assert_eq!(validated.bytes, export_bytes.len() as u64);
        assert!(validated.declaration_count >= targets.len() as u64);

        let handoff_dir = tmp.path().join(format!("handoff-{file_stem}"));
        let bundle = seal_export_bundle(&SealBundleRequest {
            output_dir: &handoff_dir,
            proof_filename: "proof.ndjson",
            proof_bytes: &export_bytes,
            statement: None,
            targets,
            rewrite_spans: None,
            source_sha256: sha256(source.as_bytes()),
            exporter_sha256: exporter_sha,
            compile_job_id: (idx as u64) + 1,
            limits: ExportLimits::default(),
        })
        .unwrap_or_else(|e| panic!("seal_export_bundle failed for {file_stem}: {e}"));

        let handoff = open_for_check(
            &bundle.manifest_path,
            &handoff_dir,
            &priv_parent,
            bundle.seal_digest,
            ExportLimits::default(),
        )
        .unwrap_or_else(|e| panic!("open_for_check failed for {file_stem}: {e}"));

        let parsed = load_proof_from_handoff(&handoff, ExportLimits::default())
            .unwrap_or_else(|e| panic!("load_proof_from_handoff failed for {file_stem}: {e}"));
        assert_eq!(parsed.summary(), &validated);
        assert_eq!(parsed.targets().len(), targets.len());
        for &tid in parsed.targets() {
            assert!(
                matches!(
                    parsed.decl(tid).expect("target decl").kind(),
                    DeclKind::Thm { .. }
                ),
                "expected theorem target in {file_stem}"
            );
        }
        verify_parsed_against_raw_json(&export_bytes, &parsed);
        let min_heap = parsed.expr_count() * std::mem::size_of::<ExprNode>()
            + parsed.level_count() * std::mem::size_of::<LevelNode>()
            + parsed.unique_name_count() * std::mem::size_of::<NameNode>();
        assert!(
            parsed.estimated_heap_bytes() >= min_heap,
            "estimated_heap_bytes {} < lower bound {min_heap} for {file_stem}",
            parsed.estimated_heap_bytes()
        );

        tc.verify_closure_oracle(handoff.proof_path());
        handoff
            .reverify_after_check()
            .unwrap_or_else(|e| panic!("reverify_after_check failed for {file_stem}: {e}"));

        if file_stem == "induction" {
            induction_export = Some(export_bytes);
        } else if file_stem == "numbers" {
            numbers_export = Some(export_bytes);
        }
    }

    // Negative: evaluation.lean has no theorems (empty targets / missing theorem).
    let eval_source =
        fs::read_to_string(corpus_dir.join("evaluation.lean")).expect("read evaluation.lean");
    let eval_work = tmp.path().join("work-evaluation");
    fs::create_dir(&eval_work).unwrap();
    let eval_export = tc.compile_and_export(&eval_work, "EvalCase", &eval_source, &["fib"]);
    let mut r1 = BufReader::new(Cursor::new(eval_export.as_slice()));
    let e1 = validate_export_stream(&mut r1, &[], ExportLimits::default()).unwrap_err();
    let mut r1p = BufReader::new(Cursor::new(eval_export.as_slice()));
    let e1p = parse_export_stream(&mut r1p, &[], ExportLimits::default()).unwrap_err();
    assert_eq!(e1.kind(), ExportErrorKind::EmptyTargets);
    assert_eq!(e1, e1p);
    let mut r2 = BufReader::new(Cursor::new(eval_export.as_slice()));
    let e2 = validate_export_stream(&mut r2, &["nonexistent_theorem"], ExportLimits::default())
        .unwrap_err();
    let mut r2p = BufReader::new(Cursor::new(eval_export.as_slice()));
    let e2p = parse_export_stream(&mut r2p, &["nonexistent_theorem"], ExportLimits::default())
        .unwrap_err();
    assert_eq!(e2.kind(), ExportErrorKind::MissingTarget);
    assert_eq!(e2, e2p);

    // Negative: deleting the real Nat inductive declaration from numbers.lean breaks closure.
    let broken_nat = strip_declaration(&numbers_export.expect("numbers export"), &["Nat"]);
    let mut r_nat = BufReader::new(Cursor::new(broken_nat.as_slice()));
    let err_nat = validate_export_stream(
        &mut r_nat,
        &["factors_of_mersenne_67", "remainder"],
        ExportLimits::default(),
    )
    .unwrap_err();
    let mut r_nat_p = BufReader::new(Cursor::new(broken_nat.as_slice()));
    let err_nat_p = parse_export_stream(
        &mut r_nat_p,
        &["factors_of_mersenne_67", "remainder"],
        ExportLimits::default(),
    )
    .unwrap_err();
    assert_eq!(err_nat.kind(), ExportErrorKind::UndeclaredConstant);
    assert_eq!(err_nat, err_nat_p);
    assert!(
        err_nat.message().starts_with("id "),
        "unexpected Nat rejection detail: {:?}",
        err_nat.message()
    );
    let broken_nat_file = tmp.path().join("stripped-case-1.ndjson");
    fs::write(&broken_nat_file, &broken_nat).unwrap();
    tc.verify_closure_oracle_rejects(&broken_nat_file, "Nat");

    // Negative: deleting helper `total` from induction.lean breaks closure for both validator and oracle.
    let broken_total = strip_declaration(&induction_export.expect("induction export"), &["total"]);
    let mut r_total = BufReader::new(Cursor::new(broken_total.as_slice()));
    let err_total =
        validate_export_stream(&mut r_total, &["total_append"], ExportLimits::default())
            .unwrap_err();
    let mut r_total_p = BufReader::new(Cursor::new(broken_total.as_slice()));
    let err_total_p =
        parse_export_stream(&mut r_total_p, &["total_append"], ExportLimits::default())
            .unwrap_err();
    assert_eq!(err_total.kind(), ExportErrorKind::UndeclaredConstant);
    assert_eq!(err_total, err_total_p);
    assert!(
        err_total.message().starts_with("id "),
        "unexpected helper rejection detail: {:?}",
        err_total.message()
    );
    let broken_total_file = tmp.path().join("stripped-case-2.ndjson");
    fs::write(&broken_total_file, &broken_total).unwrap();
    tc.verify_closure_oracle_rejects(&broken_total_file, "total");

    // String-literal closure: real export passes validator and oracle; stripping Char.ofNat or
    // String.ofList is rejected by krino-check (leanchecker-paranoid does not unfold the literal on rfl).
    let str_work = tmp.path().join("work-strlit");
    fs::create_dir(&str_work).unwrap();
    let str_src = "def s : String := \"hi\"\ntheorem t : s = \"hi\" := rfl\n";
    let str_export = tc.compile_and_export(&str_work, "StrLitCase", str_src, &["t"]);
    let mut r_str = BufReader::new(Cursor::new(str_export.as_slice()));
    let str_val = validate_export_stream(&mut r_str, &["t"], ExportLimits::default())
        .expect("real string-literal export validates");
    let mut r_str_parse = BufReader::new(Cursor::new(str_export.as_slice()));
    let str_parsed = parse_export_stream(&mut r_str_parse, &["t"], ExportLimits::default())
        .expect("real string-literal export parses");
    assert_eq!(str_parsed.summary(), &str_val);
    verify_parsed_against_raw_json(&str_export, &str_parsed);
    let char_of_nat = str_parsed
        .implicit_char_of_nat()
        .expect("implicit Char.ofNat present in string-literal export");
    let string_of_list = str_parsed
        .implicit_string_of_list()
        .expect("implicit String.ofList present in string-literal export");
    assert!(
        str_parsed.decl(char_of_nat).is_some(),
        "implicit Char.ofNat must be declared"
    );
    assert!(
        str_parsed.decl(string_of_list).is_some(),
        "implicit String.ofList must be declared"
    );
    let str_export_file = str_work.join("strlit.ndjson");
    fs::write(&str_export_file, &str_export).unwrap();
    tc.verify_closure_oracle(&str_export_file);

    for dep in [&["Char", "ofNat"][..], &["String", "ofList"][..]] {
        let broken = strip_declaration(&str_export, dep);
        let mut r = BufReader::new(Cursor::new(broken.as_slice()));
        let err = validate_export_stream(&mut r, &["t"], ExportLimits::default()).unwrap_err();
        let mut rp = BufReader::new(Cursor::new(broken.as_slice()));
        let err_p = parse_export_stream(&mut rp, &["t"], ExportLimits::default()).unwrap_err();
        assert_eq!(
            err.kind(),
            ExportErrorKind::UndeclaredConstant,
            "stripping {dep:?} must fail UndeclaredConstant"
        );
        assert_eq!(err, err_p);
        assert_eq!(
            err.message(),
            "literal dep undeclared",
            "unexpected string-literal dep rejection detail for {dep:?}: {:?}",
            err.message()
        );
    }
}
