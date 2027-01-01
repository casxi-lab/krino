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
    DeclKind, ExportErrorKind, ExportLimits, load_proof_from_handoff, validate_export_stream,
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
        assert!(parsed.estimated_heap_bytes() > 0);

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
    assert_eq!(
        validate_export_stream(&mut r1, &[], ExportLimits::default())
            .unwrap_err()
            .kind(),
        ExportErrorKind::EmptyTargets
    );
    let mut r2 = BufReader::new(Cursor::new(eval_export.as_slice()));
    assert_eq!(
        validate_export_stream(&mut r2, &["nonexistent_theorem"], ExportLimits::default())
            .unwrap_err()
            .kind(),
        ExportErrorKind::MissingTarget
    );

    // Negative: deleting the real Nat inductive declaration from numbers.lean breaks closure.
    let broken_nat = strip_declaration(&numbers_export.expect("numbers export"), &["Nat"]);
    let mut r_nat = BufReader::new(Cursor::new(broken_nat.as_slice()));
    let err_nat = validate_export_stream(
        &mut r_nat,
        &["factors_of_mersenne_67", "remainder"],
        ExportLimits::default(),
    )
    .unwrap_err();
    assert_eq!(err_nat.kind(), ExportErrorKind::UndeclaredConstant);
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
    assert_eq!(err_total.kind(), ExportErrorKind::UndeclaredConstant);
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
    validate_export_stream(&mut r_str, &["t"], ExportLimits::default())
        .expect("real string-literal export validates");
    let str_export_file = str_work.join("strlit.ndjson");
    fs::write(&str_export_file, &str_export).unwrap();
    tc.verify_closure_oracle(&str_export_file);

    for dep in [&["Char", "ofNat"][..], &["String", "ofList"][..]] {
        let broken = strip_declaration(&str_export, dep);
        let mut r = BufReader::new(Cursor::new(broken.as_slice()));
        let err = validate_export_stream(&mut r, &["t"], ExportLimits::default()).unwrap_err();
        assert_eq!(
            err.kind(),
            ExportErrorKind::UndeclaredConstant,
            "stripping {dep:?} must fail UndeclaredConstant"
        );
        assert_eq!(
            err.message(),
            "literal dep undeclared",
            "unexpected string-literal dep rejection detail for {dep:?}: {:?}",
            err.message()
        );
    }
}
