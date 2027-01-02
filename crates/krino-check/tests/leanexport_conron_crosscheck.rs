#![forbid(unsafe_code)]

//! Pinned-toolchain cross-check integration test comparing `krino-check`'s
//! proof-side axiom analyzer and statement-side comparator directly against
//! the pinned `con-ron --verified --jobs=1` and `con-ron --verified --jobs=1
//! --compare` binaries across all 29 frozen corpus/inline/generated cases,
//! verifying `Lean.collectAxioms` parity on every inline comparison sample and
//! dual-target axiom analysis on multi-target core corpus bundles, plus
//! dedicated standalone dual-side memory tests (`measure_quotient_dual_memory`
//! and `measure_sig_with_proof_memory`) so each large real-world export pair
//! can be measured in an isolated process (`--exact --test-threads=1`) alongside
//! standing `estimated_heap_bytes` ratios and wide `< 512 MiB` Linux `VmHWM`
//! process-peak guards.
//!
//! `con-ron` is invoked here strictly as a test oracle for cross-checking;
//! `krino-check` library code itself never spawns subprocesses.

use std::collections::BTreeSet;
use std::fs;
use std::io::Cursor;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Instant;

use krino_check::analyze::{AxiomClass, StandardAxiomKind, TargetAxiomAnalysis, analyze_export};
use krino_check::compare::{CompareErrorKind, CompareOutcome, compare_exports};
use krino_check::export::{ExportLimits, NameComponent, ParsedExport, parse_export_stream};
use krino_check::json::{JsonValue, parse_json};
use krino_check::render::render_name_bounded;
use krino_check::rewrite::rewrite_proof_spans_to_sorry;
use krino_check::seal::RewriteSpan;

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

struct ConRonRun {
    exit_code: i32,
    elapsed_ms: u128,
    reported_t: Option<String>,
    stdout: String,
    stderr: String,
}

struct Toolchain {
    root: PathBuf,
    lean: PathBuf,
    leanexport: PathBuf,
    con_ron: PathBuf,
    span_script: PathBuf,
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
        let con_ron = bin.join("con-ron");
        let span_script = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../krino-export/lean/extract_proof_spans.lean");
        for (name, p) in [
            ("lean", &lean),
            ("leanexport", &leanexport),
            ("con-ron", &con_ron),
            ("extract_proof_spans.lean", &span_script),
        ] {
            assert!(p.is_file(), "pinned {name} not found at {}", p.display());
        }
        Self {
            root,
            lean,
            leanexport,
            con_ron,
            span_script,
        }
    }

    fn compile_module(&self, work_dir: &Path, module: &str, source: &str) {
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
    }

    fn export_module(&self, work_dir: &Path, module: &str, targets: &[&str]) -> Vec<u8> {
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

    fn compile_and_export(
        &self,
        work_dir: &Path,
        module: &str,
        source: &str,
        targets: &[&str],
    ) -> Vec<u8> {
        self.compile_module(work_dir, module, source);
        self.export_module(work_dir, module, targets)
    }

    fn rewrite_to_statement_source(
        &self,
        work_dir: &Path,
        module: &str,
        source: &str,
        targets: &[&str],
    ) -> String {
        let src_path = work_dir.join(format!("{module}_src.lean"));
        let out_json = work_dir.join(format!("{module}_spans.json"));
        fs::write(&src_path, source).expect("write span src");
        let mut args: Vec<String> = vec![
            "--run".into(),
            self.span_script.to_str().unwrap().into(),
            module.into(),
            src_path.to_str().unwrap().into(),
            out_json.to_str().unwrap().into(),
            "default".into(),
            "--".into(),
        ];
        args.extend(targets.iter().map(|t| (*t).to_string()));
        let run = Command::new(&self.lean)
            .args(&args)
            .current_dir(work_dir)
            .env_clear()
            .env("LEAN_SYSROOT", &self.root)
            .env("LEAN_ABORT_ON_PANIC", "1")
            .stdin(Stdio::null())
            .output()
            .unwrap_or_else(|e| panic!("failed to run span extractor: {e}"));
        assert!(
            run.status.success(),
            "span extraction failed on {module} ({}): stdout={:?} stderr={:?}",
            run.status,
            String::from_utf8_lossy(&run.stdout),
            String::from_utf8_lossy(&run.stderr),
        );
        let report_str = fs::read_to_string(&out_json).expect("read span json");
        let JsonValue::Object(root) = parse_json(&report_str, 8).expect("parse span json") else {
            panic!("span report is not an object");
        };
        let Some(JsonValue::Array(items)) = root.get("theorems") else {
            panic!("span report missing theorems array");
        };
        let mut spans = Vec::with_capacity(items.len());
        for item in items {
            let JsonValue::Object(obj) = item else {
                panic!("theorem entry is not an object");
            };
            let Some(JsonValue::Number(s)) = obj.get("start") else {
                panic!("missing start");
            };
            let Some(JsonValue::Number(e)) = obj.get("end") else {
                panic!("missing end");
            };
            spans.push(RewriteSpan {
                start: s.parse::<u64>().expect("u64 start"),
                end: e.parse::<u64>().expect("u64 end"),
            });
        }
        let rewritten = rewrite_proof_spans_to_sorry(source.as_bytes(), &spans)
            .expect("rewrite_proof_spans_to_sorry");
        String::from_utf8(rewritten).expect("rewritten utf-8")
    }

    fn collect_axioms(
        &self,
        work_dir: &Path,
        script_path: &Path,
        module: &str,
        target: &str,
    ) -> BTreeSet<String> {
        let out = Command::new(&self.lean)
            .args(["--run", script_path.to_str().unwrap(), module, target])
            .current_dir(work_dir)
            .env_clear()
            .env("LEAN_SYSROOT", &self.root)
            .env("LEAN_PATH", work_dir)
            .env("LEAN_ABORT_ON_PANIC", "1")
            .env("TMPDIR", work_dir)
            .stdin(Stdio::null())
            .output()
            .unwrap_or_else(|e| panic!("failed to run collectAxioms: {e}"));
        assert!(
            out.status.success(),
            "collectAxioms failed on {module}/{target} ({}): stdout={:?} stderr={:?}",
            out.status,
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr),
        );
        let text = String::from_utf8(out.stdout).expect("utf-8 collectAxioms output");
        text.trim()
            .split(", ")
            .filter(|s| !s.is_empty())
            .map(ToString::to_string)
            .collect()
    }

    fn run_con_ron(&self, proof_path: &Path) -> ConRonRun {
        let t0 = Instant::now();
        let out = Command::new(&self.con_ron)
            .args(["--verified", "--jobs=1"])
            .arg(proof_path)
            .env_clear()
            .stdin(Stdio::null())
            .output()
            .unwrap_or_else(|e| panic!("failed to run con-ron: {e}"));
        finish_con_ron(out, t0.elapsed().as_millis())
    }

    fn run_con_ron_compare(&self, stmt_path: &Path, proof_path: &Path) -> ConRonRun {
        // `con-ron --compare` takes CHALLENGE (statement) first, SOLUTION (proof) second.
        let t0 = Instant::now();
        let out = Command::new(&self.con_ron)
            .args(["--verified", "--jobs=1", "--compare"])
            .arg(stmt_path)
            .arg(proof_path)
            .env_clear()
            .stdin(Stdio::null())
            .output()
            .unwrap_or_else(|e| panic!("failed to run con-ron --compare: {e}"));
        finish_con_ron(out, t0.elapsed().as_millis())
    }
}

fn finish_con_ron(out: std::process::Output, elapsed_ms: u128) -> ConRonRun {
    let stdout = String::from_utf8_lossy(&out.stdout).into_owned();
    let stderr = String::from_utf8_lossy(&out.stderr).into_owned();
    let reported_t = extract_reported_t(&stderr).or_else(|| extract_reported_t(&stdout));
    ConRonRun {
        exit_code: out.status.code().unwrap_or(-1),
        elapsed_ms,
        reported_t,
        stdout,
        stderr,
    }
}

fn extract_reported_t(text: &str) -> Option<String> {
    for tok in
        text.split(|c: char| c.is_whitespace() || matches!(c, '(' | ')' | ',' | ';' | '[' | ']'))
    {
        if let Some(rest) = tok.strip_prefix("t=").filter(|r| r.ends_with('s')) {
            return Some(rest.to_string());
        }
    }
    None
}

fn summarize_con_ron_reason(run: &ConRonRun) -> String {
    let raw = if run.exit_code == 0 {
        run.stdout.trim()
    } else if !run.stderr.trim().is_empty() {
        run.stderr.trim()
    } else {
        run.stdout.trim()
    };
    let mut out = String::new();
    for ch in raw.chars().take(180) {
        if ch == '\n' || ch == '\r' || ch == '\t' {
            out.push(' ');
        } else if ch.is_ascii() && !ch.is_ascii_control() {
            out.push(ch);
        } else {
            out.push_str(&format!("\\u{{{:04X}}}", ch as u32));
        }
    }
    out
}

fn dotted_name(export: &ParsedExport, id: krino_check::export::NameId) -> String {
    export
        .name_components(id)
        .into_iter()
        .map(|c| match c {
            NameComponent::Str(s) => s.to_string(),
            NameComponent::Num(n) => n.to_string(),
        })
        .collect::<Vec<_>>()
        .join(".")
}

fn corpus_source(name: &str) -> String {
    let p = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../corpus/core")
        .join(name);
    fs::read_to_string(&p).unwrap_or_else(|e| panic!("failed to read {}: {e}", p.display()))
}

fn write_collect_axioms_script(dir: &Path) -> PathBuf {
    let script = concat!(
        "import Lean\n",
        "open Lean\n",
        "def main (args : List String) : IO Unit := do\n",
        "  let [modStr, constStr] := args | throw (IO.userError \"args\")\n",
        "  let sysroot <- Lean.findSysroot\n",
        "  Lean.initSearchPath sysroot\n",
        "  let env <- importModules #[{ module := modStr.toName }] {}\n",
        "  if !env.contains constStr.toName then throw (IO.userError s!\"missing constant {constStr}\")\n",
        "  let (axs, _) <- ((Lean.collectAxioms constStr.toName : CoreM (Array Name)).toIO { fileName := \"<check>\", fileMap := default } { env })\n",
        "  let sorted := axs.qsort Name.lt\n",
        "  IO.println (String.intercalate \", \" (sorted.toList.map toString))\n",
    );
    let p = dir.join("collect_axioms_oracle.lean");
    fs::write(&p, script).expect("write collectAxioms script");
    p
}

fn read_linux_vm_hwm_kib() -> Option<u64> {
    let text = fs::read_to_string("/proc/self/status").ok()?;
    for line in text.lines() {
        if let Some(rest) = line.strip_prefix("VmHWM:") {
            let num = rest.split_whitespace().next()?;
            return num.parse::<u64>().ok();
        }
    }
    None
}

fn format_axiom_summary(export: &ParsedExport, rec: &TargetAxiomAnalysis) -> String {
    if rec.is_axiom_free() {
        return "Empty".into();
    }
    let mut parts = Vec::new();
    if !rec.standard().is_empty() {
        let s = rec
            .standard()
            .iter()
            .map(ToString::to_string)
            .collect::<Vec<_>>()
            .join(",");
        parts.push(format!("Standard[{s}]"));
    }
    if let Some(sr) = rec.sorry_ax() {
        let users = sr
            .direct_users()
            .iter()
            .map(|&id| render_name_bounded(export, id).as_str().to_string())
            .collect::<Vec<_>>()
            .join(",");
        parts.push(format!("SorryAx[direct:{users}]"));
    }
    if !rec.native().is_empty() {
        let n = rec
            .native()
            .iter()
            .map(|&id| dotted_name(export, id))
            .collect::<Vec<_>>()
            .join(",");
        parts.push(format!("Native[{n}]"));
    }
    for o in rec.other() {
        let mut tags = vec![dotted_name(export, o.name())];
        if o.impersonated_standard() {
            tags.push("impersonated_standard".into());
        }
        if o.legacy_native() {
            tags.push("legacy_native".into());
        }
        parts.push(format!("Other[{}]", tags.join(",")));
    }
    parts.join("+")
}

fn parse_bytes(bytes: &[u8], targets: &[&str]) -> ParsedExport {
    parse_export_stream(&mut Cursor::new(bytes), targets, ExportLimits::default())
        .expect("export should parse")
}

fn assert_axioms_match_collect(
    export: &ParsedExport,
    rec: &TargetAxiomAnalysis,
    lean_set: &BTreeSet<String>,
    label: &str,
) {
    let krino_set: BTreeSet<String> = rec
        .axioms()
        .iter()
        .map(|a| dotted_name(export, a.name()))
        .collect();
    assert_eq!(
        &krino_set, lean_set,
        "krino axiom closure disagreed with Lean.collectAxioms on {label}"
    );
}

#[test]
#[ignore = "requires pinned Lean toolchain"]
fn cross_check_all_29_samples_against_con_ron_and_measure_dual_memory() {
    let tc = Toolchain::from_env();
    let tmp = TempDir::new("krino-conron-xcheck");
    let script_path = write_collect_axioms_script(tmp.path());
    let mut rows_checked = 0usize;

    // -------------------------------------------------------------------------
    // Rows 1..=8: Core corpus (7 theorems + unfinished/later), including both
    // single-target and dual-target axiom analysis & statement comparison on
    // `quotient.lean` and `numbers.lean`.
    // -------------------------------------------------------------------------
    let core_work = tmp.path().join("core");
    fs::create_dir(&core_work).unwrap();
    let mut compiled_core: BTreeSet<String> = BTreeSet::new();

    let mut export_core_pair = |stem: &str,
                                module: &str,
                                targets: &[&str],
                                tag: &str|
     -> (PathBuf, Vec<u8>, PathBuf, Vec<u8>) {
        let src = corpus_source(&format!("{stem}.lean"));
        if compiled_core.insert(module.to_string()) {
            tc.compile_module(&core_work, module, &src);
        }
        let proof_bytes = tc.export_module(&core_work, module, targets);
        let stmt_dir = tmp.path().join(format!("stmt-{tag}"));
        fs::create_dir(&stmt_dir).unwrap();
        let stmt_src = tc.rewrite_to_statement_source(&stmt_dir, module, &src, targets);
        let stmt_bytes = tc.compile_and_export(&stmt_dir, module, &stmt_src, targets);
        let p_path = stmt_dir.join("proof.ndjson");
        let s_path = stmt_dir.join("statement.ndjson");
        fs::write(&p_path, &proof_bytes).unwrap();
        fs::write(&s_path, &stmt_bytes).unwrap();
        (p_path, proof_bytes, s_path, stmt_bytes)
    };

    struct CoreSingleCase<'a> {
        sample: &'a str,
        stem: &'a str,
        module: &'a str,
        target: &'a str,
        want_std: &'a [StandardAxiomKind],
        is_sorry: bool,
    }

    let core_single: &[CoreSingleCase<'_>] = &[
        CoreSingleCase {
            sample: "core_induction",
            stem: "induction",
            module: "XCInd",
            target: "total_append",
            want_std: &[
                StandardAxiomKind::ClassicalChoice,
                StandardAxiomKind::QuotSound,
                StandardAxiomKind::Propext,
            ],
            is_sorry: false,
        },
        CoreSingleCase {
            sample: "core_indexed",
            stem: "indexed",
            module: "XCIdx",
            target: "Vec.length_toList",
            want_std: &[],
            is_sorry: false,
        },
        CoreSingleCase {
            sample: "core_quotient_equiv",
            stem: "quotient",
            module: "XCQuot",
            target: "Same.equivalence",
            want_std: &[
                StandardAxiomKind::ClassicalChoice,
                StandardAxiomKind::QuotSound,
                StandardAxiomKind::Propext,
            ],
            is_sorry: false,
        },
        CoreSingleCase {
            sample: "core_quotient_shift",
            stem: "quotient",
            module: "XCQuot",
            target: "Difference.shift",
            want_std: &[
                StandardAxiomKind::ClassicalChoice,
                StandardAxiomKind::QuotSound,
                StandardAxiomKind::Propext,
            ],
            is_sorry: false,
        },
        CoreSingleCase {
            sample: "core_numbers_mersenne",
            stem: "numbers",
            module: "XCNum",
            target: "factors_of_mersenne_67",
            want_std: &[],
            is_sorry: false,
        },
        CoreSingleCase {
            sample: "core_numbers_remainder",
            stem: "numbers",
            module: "XCNum",
            target: "remainder",
            want_std: &[],
            is_sorry: false,
        },
        CoreSingleCase {
            sample: "core_recursion",
            stem: "recursion",
            module: "XCRec",
            target: "euclid_zero",
            want_std: &[StandardAxiomKind::QuotSound, StandardAxiomKind::Propext],
            is_sorry: false,
        },
        CoreSingleCase {
            sample: "unfinished_later",
            stem: "unfinished",
            module: "XCUnf",
            target: "later",
            want_std: &[],
            is_sorry: true,
        },
    ];

    for (i, case) in core_single.iter().enumerate() {
        let &CoreSingleCase {
            sample,
            stem,
            module,
            target,
            want_std,
            is_sorry,
        } = case;
        let tag = format!("core-{}", i + 1);
        let (p_path, p_bytes, s_path, s_bytes) = export_core_pair(stem, module, &[target], &tag);
        let p_exp = parse_bytes(&p_bytes, &[target]);
        let s_exp = parse_bytes(&s_bytes, &[target]);
        let an = analyze_export(&p_exp).expect("analyze core proof");
        let rec = &an.targets()[0];
        let lean_set = tc.collect_axioms(&core_work, &script_path, module, target);
        assert_axioms_match_collect(&p_exp, rec, &lean_set, target);
        assert_eq!(rec.standard(), want_std);
        assert!(rec.native().is_empty() && rec.other().is_empty());
        if is_sorry {
            let sr = rec.sorry_ax().expect("sorryAx expected");
            assert_eq!(sr.direct_users(), &[p_exp.resolve_target(target).unwrap()]);
        } else {
            assert!(rec.sorry_ax().is_none());
        }
        let cmp = compare_exports(&p_exp, &s_exp).expect("core compare must match");
        assert_eq!(cmp.targets()[0].outcome(), CompareOutcome::Match);

        let cr = tc.run_con_ron(&p_path);
        let crc = tc.run_con_ron_compare(&s_path, &p_path);
        if is_sorry {
            assert_eq!(cr.exit_code, 2, "con-ron on {target}: {}", cr.stderr);
            assert!(
                cr.stderr.contains("sorryAx"),
                "con-ron stderr: {}",
                cr.stderr
            );
            assert_eq!(
                crc.exit_code, 2,
                "con-ron --compare on {target}: {}",
                crc.stderr
            );
            assert!(
                crc.stderr.contains("sorryAx"),
                "con-ron --compare stderr: {}",
                crc.stderr
            );
        } else {
            assert_eq!(cr.exit_code, 0, "con-ron on {target}: {}", cr.stderr);
            assert!(
                cr.stdout.contains("accepted"),
                "con-ron stdout on {target}: {}",
                cr.stdout
            );
            assert_eq!(
                crc.exit_code, 0,
                "con-ron --compare on {target}: {}",
                crc.stderr
            );
            let want_just = format!("theorem {target} justified by the solution");
            assert!(
                crc.stdout.contains(&want_just),
                "con-ron --compare stdout missing {want_just:?} on {target}: {}",
                crc.stdout
            );
        }
        println!(
            "XCHECK_ROW row={} sample={sample} target={target} axioms={} cmp=Match con_ron=exit{}(ms={},t={}) con_ron_cmp=exit{}(ms={},t={}) con_ron_msg={:?} con_ron_cmp_msg={:?}",
            rows_checked + 1,
            format_axiom_summary(&p_exp, rec),
            cr.exit_code,
            cr.elapsed_ms,
            cr.reported_t.as_deref().unwrap_or("-"),
            crc.exit_code,
            crc.elapsed_ms,
            crc.reported_t.as_deref().unwrap_or("-"),
            summarize_con_ron_reason(&cr),
            summarize_con_ron_reason(&crc),
        );
        rows_checked += 1;
    }

    // Dual-target axiom analysis + statement comparison + `con-ron` cross-check
    // + hosted CI peak memory measurement on `quotient.lean` and `numbers.lean`.
    {
        let (p_path, p_bytes, s_path, s_bytes) = export_core_pair(
            "quotient",
            "XCQuot",
            &["Same.equivalence", "Difference.shift"],
            "quot-dual",
        );
        let p_exp = parse_bytes(&p_bytes, &["Same.equivalence", "Difference.shift"]);
        let s_exp = parse_bytes(&s_bytes, &["Same.equivalence", "Difference.shift"]);
        let an = analyze_export(&p_exp).expect("quotient dual axiom analysis");
        let want_std = &[
            StandardAxiomKind::ClassicalChoice,
            StandardAxiomKind::QuotSound,
            StandardAxiomKind::Propext,
        ];
        for t in ["Same.equivalence", "Difference.shift"] {
            let rec = an.target(p_exp.resolve_target(t).unwrap()).unwrap();
            assert_eq!(rec.standard(), want_std);
            assert!(rec.sorry_ax().is_none() && rec.native().is_empty() && rec.other().is_empty());
        }
        let cmp = compare_exports(&p_exp, &s_exp).expect("quotient dual compare");
        assert_eq!(cmp.targets().len(), 2);
        assert!(
            cmp.targets()
                .iter()
                .all(|t| t.outcome() == CompareOutcome::Match)
        );
        let cr = tc.run_con_ron(&p_path);
        let crc = tc.run_con_ron_compare(&s_path, &p_path);
        assert_eq!(cr.exit_code, 0, "quotient dual con-ron: {}", cr.stderr);
        assert!(
            cr.stdout.contains("accepted"),
            "quotient dual stdout: {}",
            cr.stdout
        );
        assert_eq!(
            crc.exit_code, 0,
            "quotient dual con-ron --compare: {}",
            crc.stderr
        );
        assert!(
            crc.stdout
                .contains("theorem Same.equivalence justified by the solution")
                && crc
                    .stdout
                    .contains("theorem Difference.shift justified by the solution"),
            "quotient dual compare stdout: {}",
            crc.stdout
        );
        println!(
            "XCHECK_DUAL sample=core_quotient_dual targets=Same.equivalence,Difference.shift cmp=Match con_ron=exit{}(ms={}) con_ron_cmp=exit{}(ms={}) con_ron_cmp_msg={:?}",
            cr.exit_code,
            cr.elapsed_ms,
            crc.exit_code,
            crc.elapsed_ms,
            summarize_con_ron_reason(&crc),
        );

        // Largest core corpus bundle (~3.96 MiB proof): verify compact heap retention.
        assert!(
            p_bytes.len() > 3_500_000,
            "quotient dual proof bytes={}",
            p_bytes.len()
        );
        let p_heap = p_exp.estimated_heap_bytes();
        let s_heap = s_exp.estimated_heap_bytes();
        assert!(p_heap < p_bytes.len() * 4, "quotient proof heap={p_heap}");
        assert!(s_heap < s_bytes.len() * 6, "quotient stmt heap={s_heap}");
        let hwm = read_linux_vm_hwm_kib();
        if let Some(hwm) = hwm {
            assert!(hwm > 0 && hwm < 512 * 1024, "unexpected VmHWM={hwm} KiB");
        }
        println!(
            "XCHECK_MEM case=quotient_dual proof_raw={} proof_n={} proof_l={} proof_e={} proof_d={} proof_heap={} stmt_raw={} stmt_n={} stmt_l={} stmt_e={} stmt_d={} stmt_heap={} vm_hwm_kib={:?}",
            p_bytes.len(),
            p_exp.unique_name_count(),
            p_exp.level_count(),
            p_exp.expr_count(),
            p_exp.decls().len(),
            p_heap,
            s_bytes.len(),
            s_exp.unique_name_count(),
            s_exp.level_count(),
            s_exp.expr_count(),
            s_exp.decls().len(),
            s_heap,
            hwm,
        );
    }
    {
        let (p_path, p_bytes, s_path, s_bytes) = export_core_pair(
            "numbers",
            "XCNum",
            &["factors_of_mersenne_67", "remainder"],
            "num-dual",
        );
        let p_exp = parse_bytes(&p_bytes, &["factors_of_mersenne_67", "remainder"]);
        let s_exp = parse_bytes(&s_bytes, &["factors_of_mersenne_67", "remainder"]);
        let an = analyze_export(&p_exp).expect("numbers dual axiom analysis");
        for t in ["factors_of_mersenne_67", "remainder"] {
            let rec = an.target(p_exp.resolve_target(t).unwrap()).unwrap();
            assert!(rec.is_axiom_free(), "expected axiom-free {t}");
        }
        let cmp = compare_exports(&p_exp, &s_exp).expect("numbers dual compare");
        assert_eq!(cmp.targets().len(), 2);
        let cr = tc.run_con_ron(&p_path);
        let crc = tc.run_con_ron_compare(&s_path, &p_path);
        assert_eq!(cr.exit_code, 0, "numbers dual con-ron: {}", cr.stderr);
        assert!(
            cr.stdout.contains("accepted"),
            "numbers dual stdout: {}",
            cr.stdout
        );
        assert_eq!(
            crc.exit_code, 0,
            "numbers dual con-ron --compare: {}",
            crc.stderr
        );
        assert!(
            crc.stdout
                .contains("theorem factors_of_mersenne_67 justified by the solution")
                && crc
                    .stdout
                    .contains("theorem remainder justified by the solution"),
            "numbers dual compare stdout: {}",
            crc.stdout
        );
        println!(
            "XCHECK_DUAL sample=core_numbers_dual targets=factors_of_mersenne_67,remainder cmp=Match con_ron=exit{}(ms={}) con_ron_cmp=exit{}(ms={}) con_ron_cmp_msg={:?}",
            cr.exit_code,
            cr.elapsed_ms,
            crc.exit_code,
            crc.elapsed_ms,
            summarize_con_ron_reason(&crc),
        );
    }

    // -------------------------------------------------------------------------
    // Rows 9..=16: Inline proof-side axiom cases (`native_decide`,
    // `decide +native`, fake `_native`, custom axiom, unused custom axiom, and
    // the three legacy-native axioms).
    // -------------------------------------------------------------------------
    struct InlineAxiomCase<'a> {
        label: &'a str,
        module: &'a str,
        src: &'a str,
        targets: &'a [&'a str],
        want_summary: &'a str,
        want_exit: i32,
        want_substr: &'a str,
    }

    let inline_axiom_cases: &[InlineAxiomCase<'_>] = &[
        InlineAxiomCase {
            label: "native_decide",
            module: "XCNative",
            src: "theorem uses_native : 2 + 2 = 4 := by native_decide\n",
            targets: &["uses_native"],
            want_summary: "Native[uses_native._native.native_decide.ax_1_1]",
            want_exit: 2,
            want_substr: "apparently added by the `native_decide` tactic",
        },
        InlineAxiomCase {
            label: "decide_plus_native",
            module: "XCDecideNat",
            src: "theorem uses_decide_native : 2 + 2 = 4 := by decide +native\n",
            targets: &["uses_decide_native"],
            want_summary: "Native[uses_decide_native._native.decide.ax_1_1]",
            want_exit: 2,
            want_substr: "apparently added by the `decide +native` tactic",
        },
        InlineAxiomCase {
            label: "fake_native",
            module: "XCFakeNat",
            src: "axiom fake_decl._native.native_decide.ax_1_1 : False\ntheorem uses_fake : False := fake_decl._native.native_decide.ax_1_1\n",
            targets: &["uses_fake"],
            want_summary: "Native[fake_decl._native.native_decide.ax_1_1]",
            want_exit: 2,
            want_substr: "apparently added by the `native_decide` tactic",
        },
        InlineAxiomCase {
            label: "custom_axiom",
            module: "XCCustom",
            src: "axiom my_custom_ax : False\ntheorem uses_custom : False := my_custom_ax\n",
            targets: &["uses_custom"],
            want_summary: "Other[my_custom_ax]",
            want_exit: 2,
            want_substr: "non-standard axiom (my_custom_ax)",
        },
        InlineAxiomCase {
            label: "unused_custom_axiom",
            module: "XCUnused",
            src: "axiom unused_ax : False\ntheorem ok_thm : True := trivial\n",
            targets: &["ok_thm", "unused_ax"],
            want_summary: "Empty",
            want_exit: 2,
            want_substr: "non-standard axiom (unused_ax)",
        },
        InlineAxiomCase {
            label: "legacy_trust_compiler",
            module: "XCLegTrust",
            src: "axiom Lean.trustCompiler : True\ntheorem uses_trust : True := Lean.trustCompiler\n",
            targets: &["uses_trust"],
            want_summary: "Other[Lean.trustCompiler,legacy_native]",
            want_exit: 0,
            want_substr: "accepted",
        },
        InlineAxiomCase {
            label: "legacy_of_reduce_nat",
            module: "XCLegNat",
            src: concat!(
                "opaque Lean.reduceNat : Nat -> Nat := fun x => x\n",
                "axiom Lean.ofReduceNat : forall a b : Nat, Lean.reduceNat a = b -> a = b\n",
                "theorem uses_red_nat (a b : Nat) (h : Lean.reduceNat a = b) : a = b := Lean.ofReduceNat a b h\n",
            ),
            targets: &["uses_red_nat"],
            want_summary: "Other[Lean.ofReduceNat,legacy_native]",
            want_exit: 0,
            want_substr: "accepted",
        },
        InlineAxiomCase {
            label: "legacy_of_reduce_bool",
            module: "XCLegBool",
            src: concat!(
                "opaque Lean.reduceBool : Bool -> Bool := fun x => x\n",
                "axiom Lean.ofReduceBool : forall a b : Bool, Lean.reduceBool a = b -> a = b\n",
                "theorem uses_red_bool (a b : Bool) (h : Lean.reduceBool a = b) : a = b := Lean.ofReduceBool a b h\n",
            ),
            targets: &["uses_red_bool"],
            want_summary: "Other[Lean.ofReduceBool,legacy_native]",
            want_exit: 0,
            want_substr: "accepted",
        },
    ];

    for case in inline_axiom_cases {
        let &InlineAxiomCase {
            label,
            module,
            src,
            targets,
            want_summary,
            want_exit,
            want_substr,
        } = case;
        let d = tmp.path().join(format!("ax-{label}"));
        fs::create_dir(&d).unwrap();
        let bytes = tc.compile_and_export(&d, module, src, targets);
        let p_path = d.join("proof.ndjson");
        fs::write(&p_path, &bytes).unwrap();
        let parsed = parse_bytes(&bytes, targets);
        let an = analyze_export(&parsed).expect("analyze inline axiom case");
        let rec = an
            .target(parsed.resolve_target(targets[0]).unwrap())
            .unwrap();
        assert_eq!(format_axiom_summary(&parsed, rec), want_summary, "{label}");
        let cr = tc.run_con_ron(&p_path);
        assert_eq!(
            cr.exit_code, want_exit,
            "con-ron exit mismatch on {label}: stdout={:?} stderr={:?}",
            cr.stdout, cr.stderr
        );
        let combined = format!("{}{}", cr.stdout, cr.stderr);
        assert!(
            combined.contains(want_substr),
            "con-ron output missing {want_substr:?} on {label}: {combined:?}"
        );
        println!(
            "XCHECK_ROW row={} sample={label} target={} axioms={want_summary} cmp=- con_ron=exit{}(ms={},t={}) con_ron_cmp=- con_ron_msg={:?}",
            rows_checked + 1,
            targets[0],
            cr.exit_code,
            cr.elapsed_ms,
            cr.reported_t.as_deref().unwrap_or("-"),
            summarize_con_ron_reason(&cr),
        );
        rows_checked += 1;
    }

    // -------------------------------------------------------------------------
    // Rows 17..=19: Generated proof-side axiom cases (`spoof_propext_type`,
    // `spoof_propext_dep`, and `rec_rule_only_axiom`).
    // -------------------------------------------------------------------------
    // Row 17: spoofed `propext : False`.
    {
        let d = tmp.path().join("gen-spoof1");
        fs::create_dir(&d).unwrap();
        let spoof1 = concat!(
            r#"{"meta":{"exporter":{"name":"lean4export","version":"3.1.0"},"format":{"version":"3.1.0"},"lean":{"version":"4.37.1","githash":"6be762c4573d467cf3159beda61a8e74cc269a36"}}}"#,
            "\n",
            r#"{"in":1,"str":{"pre":0,"str":"False"}}"#,
            "\n",
            r#"{"in":2,"str":{"pre":1,"str":"rec"}}"#,
            "\n",
            r#"{"in":3,"str":{"pre":0,"str":"u"}}"#,
            "\n",
            r#"{"in":4,"str":{"pre":0,"str":"motive"}}"#,
            "\n",
            r#"{"in":5,"str":{"pre":0,"str":"t"}}"#,
            "\n",
            r#"{"in":6,"str":{"pre":0,"str":"propext"}}"#,
            "\n",
            r#"{"in":7,"str":{"pre":0,"str":"bad"}}"#,
            "\n",
            r#"{"il":1,"param":3}"#,
            "\n",
            r#"{"ie":0,"sort":0}"#,
            "\n",
            r#"{"ie":1,"sort":1}"#,
            "\n",
            r#"{"ie":2,"const":{"name":1,"us":[]}}"#,
            "\n",
            r#"{"ie":3,"bvar":0}"#,
            "\n",
            r#"{"ie":4,"bvar":1}"#,
            "\n",
            r#"{"ie":5,"app":{"fn":4,"arg":3}}"#,
            "\n",
            r#"{"ie":6,"forallE":{"name":5,"type":2,"body":5,"binderInfo":"default"}}"#,
            "\n",
            r#"{"ie":7,"forallE":{"name":5,"type":2,"body":1,"binderInfo":"default"}}"#,
            "\n",
            r#"{"ie":8,"forallE":{"name":4,"type":7,"body":6,"binderInfo":"default"}}"#,
            "\n",
            r#"{"inductive":{"types":[{"name":1,"levelParams":[],"type":0,"numParams":0,"numIndices":0,"all":[1],"ctors":[],"numNested":0,"isRec":false,"isReflexive":false,"isUnsafe":false}],"ctors":[],"recs":[{"name":2,"levelParams":[3],"type":8,"all":[1],"numParams":0,"numIndices":0,"numMotives":1,"numMinors":0,"rules":[],"k":false,"isUnsafe":false}]}}"#,
            "\n",
            r#"{"axiom":{"name":6,"levelParams":[],"type":2,"isUnsafe":false}}"#,
            "\n",
            r#"{"ie":9,"const":{"name":6,"us":[]}}"#,
            "\n",
            r#"{"thm":{"name":7,"levelParams":[],"type":2,"value":9,"all":[7]}}"#,
            "\n",
        );
        let p_path = d.join("spoof1.ndjson");
        fs::write(&p_path, spoof1).unwrap();
        let parsed = parse_bytes(spoof1.as_bytes(), &["bad"]);
        let an = analyze_export(&parsed).unwrap();
        assert_eq!(
            format_axiom_summary(&parsed, &an.targets()[0]),
            "Other[propext,impersonated_standard]"
        );
        let cr = tc.run_con_ron(&p_path);
        assert_eq!(cr.exit_code, 2, "spoof1 con-ron: {}", cr.stderr);
        assert!(
            cr.stderr.contains("standard axiom shape mismatch"),
            "spoof1 con-ron stderr missing shape mismatch: {}",
            cr.stderr
        );
        println!(
            "XCHECK_ROW row={} sample=spoof_propext_type target=bad axioms=Other[propext,impersonated_standard] cmp=- con_ron=exit{}(ms={},t={}) con_ron_cmp=- con_ron_msg={:?}",
            rows_checked + 1,
            cr.exit_code,
            cr.elapsed_ms,
            cr.reported_t.as_deref().unwrap_or("-"),
            summarize_con_ron_reason(&cr),
        );
        rows_checked += 1;
    }

    // Row 18: spoofed `propext` via bogus zero-field `Iff`.
    {
        let d = tmp.path().join("gen-spoof2");
        fs::create_dir(&d).unwrap();
        let bogus_src = concat!(
            "inductive BogusIff (a b : Prop) : Prop where\n",
            "  | intro : BogusIff a b\n",
            "axiom fake_propext {a b : Prop} : BogusIff a b -> a = b\n",
            "theorem uses_bogus_propext : True = False := fake_propext BogusIff.intro\n",
        );
        let raw = tc.compile_and_export(&d, "XCBogusIff", bogus_src, &["uses_bogus_propext"]);
        let mutated = String::from_utf8(raw)
            .unwrap()
            .replace("\"BogusIff\"", "\"Iff\"")
            .replace("\"fake_propext\"", "\"propext\"");
        let p_path = d.join("spoof2.ndjson");
        fs::write(&p_path, mutated.as_bytes()).unwrap();
        let parsed = parse_bytes(mutated.as_bytes(), &["uses_bogus_propext"]);
        let an = analyze_export(&parsed).unwrap();
        assert_eq!(
            format_axiom_summary(&parsed, &an.targets()[0]),
            "Other[propext,impersonated_standard]"
        );
        let cr = tc.run_con_ron(&p_path);
        assert_eq!(cr.exit_code, 2, "spoof2 con-ron: {}", cr.stderr);
        assert!(
            cr.stderr.contains("standard axiom shape mismatch"),
            "spoof2 con-ron stderr missing shape mismatch: {}",
            cr.stderr
        );
        println!(
            "XCHECK_ROW row={} sample=spoof_propext_dep target=uses_bogus_propext axioms=Other[propext,impersonated_standard] cmp=- con_ron=exit{}(ms={},t={}) con_ron_cmp=- con_ron_msg={:?}",
            rows_checked + 1,
            cr.exit_code,
            cr.elapsed_ms,
            cr.reported_t.as_deref().unwrap_or("-"),
            summarize_con_ron_reason(&cr),
        );
        rows_checked += 1;
    }

    // Row 19: valid format 3.1.0 export whose recursor-rule `rhs` is
    // type-correct (not kernel-generated) and where `hidden_rec_ax` appears
    // ONLY inside `UnitR.rec.rules[0].rhs`.
    {
        let d = tmp.path().join("gen-rec-rule");
        fs::create_dir(&d).unwrap();
        let rec_rule_export = concat!(
            r#"{"meta":{"exporter":{"name":"lean4export","version":"3.1.0"},"format":{"version":"3.1.0"},"lean":{"version":"4.37.1","githash":"6be762c4573d467cf3159beda61a8e74cc269a36"}}}"#,
            "\n",
            r#"{"in":1,"str":{"pre":0,"str":"u"}}"#,
            "\n",
            r#"{"in":2,"str":{"pre":0,"str":"A"}}"#,
            "\n",
            r#"{"in":3,"str":{"pre":0,"str":"x"}}"#,
            "\n",
            r#"{"in":4,"str":{"pre":0,"str":"hidden_rec_ax"}}"#,
            "\n",
            r#"{"in":5,"str":{"pre":0,"str":"UnitR"}}"#,
            "\n",
            r#"{"in":6,"str":{"pre":5,"str":"mk"}}"#,
            "\n",
            r#"{"in":7,"str":{"pre":5,"str":"rec"}}"#,
            "\n",
            r#"{"in":8,"str":{"pre":0,"str":"motive"}}"#,
            "\n",
            r#"{"in":9,"str":{"pre":0,"str":"mk"}}"#,
            "\n",
            r#"{"in":10,"str":{"pre":0,"str":"t"}}"#,
            "\n",
            r#"{"in":11,"str":{"pre":0,"str":"uses_rec_rule"}}"#,
            "\n",
            r#"{"il":1,"param":1}"#,
            "\n",
            r#"{"ie":0,"sort":0}"#,
            "\n",
            r#"{"ie":1,"sort":1}"#,
            "\n",
            r#"{"ie":2,"bvar":0}"#,
            "\n",
            r#"{"ie":3,"bvar":1}"#,
            "\n",
            r#"{"ie":4,"bvar":2}"#,
            "\n",
            r#"{"ie":5,"forallE":{"name":3,"type":2,"body":3,"binderInfo":"default"}}"#,
            "\n",
            r#"{"ie":6,"forallE":{"name":2,"type":1,"body":5,"binderInfo":"default"}}"#,
            "\n",
            r#"{"ie":7,"const":{"name":5,"us":[]}}"#,
            "\n",
            r#"{"ie":8,"const":{"name":6,"us":[]}}"#,
            "\n",
            r#"{"ie":9,"forallE":{"name":10,"type":7,"body":1,"binderInfo":"default"}}"#,
            "\n",
            r#"{"ie":10,"app":{"fn":2,"arg":8}}"#,
            "\n",
            r#"{"ie":11,"app":{"fn":4,"arg":2}}"#,
            "\n",
            r#"{"ie":12,"forallE":{"name":10,"type":7,"body":11,"binderInfo":"default"}}"#,
            "\n",
            r#"{"ie":13,"forallE":{"name":9,"type":10,"body":12,"binderInfo":"default"}}"#,
            "\n",
            r#"{"ie":14,"forallE":{"name":8,"type":9,"body":13,"binderInfo":"default"}}"#,
            "\n",
            r#"{"ie":15,"const":{"name":4,"us":[1]}}"#,
            "\n",
            r#"{"ie":16,"app":{"fn":3,"arg":8}}"#,
            "\n",
            r#"{"ie":17,"app":{"fn":15,"arg":16}}"#,
            "\n",
            r#"{"ie":18,"app":{"fn":17,"arg":2}}"#,
            "\n",
            r#"{"ie":19,"lam":{"name":9,"type":10,"body":18,"binderInfo":"default"}}"#,
            "\n",
            r#"{"ie":20,"lam":{"name":8,"type":9,"body":19,"binderInfo":"default"}}"#,
            "\n",
            r#"{"axiom":{"name":4,"levelParams":[1],"type":6,"isUnsafe":false}}"#,
            "\n",
            r#"{"inductive":{"types":[{"name":5,"levelParams":[],"type":0,"numParams":0,"numIndices":0,"all":[5],"ctors":[6],"numNested":0,"isRec":false,"isReflexive":false,"isUnsafe":false}],"ctors":[{"name":6,"levelParams":[],"type":7,"induct":5,"cidx":0,"numParams":0,"numFields":0,"isUnsafe":false}],"recs":[{"name":7,"levelParams":[1],"type":14,"all":[5],"numParams":0,"numIndices":0,"numMotives":1,"numMinors":1,"rules":[{"ctor":6,"nfields":0,"rhs":20}],"k":true,"isUnsafe":false}]}}"#,
            "\n",
            r#"{"thm":{"name":11,"levelParams":[],"type":7,"value":8,"all":[11]}}"#,
            "\n",
        );
        let p_path = d.join("rec_rule.ndjson");
        fs::write(&p_path, rec_rule_export).unwrap();
        let parsed = parse_bytes(rec_rule_export.as_bytes(), &["uses_rec_rule"]);
        let an = analyze_export(&parsed).unwrap();
        assert_eq!(
            format_axiom_summary(&parsed, &an.targets()[0]),
            "Other[hidden_rec_ax]"
        );
        let cr = tc.run_con_ron(&p_path);
        assert_eq!(cr.exit_code, 2, "rec_rule_only con-ron: {}", cr.stderr);
        assert!(
            cr.stderr.contains("non-standard axiom (hidden_rec_ax)"),
            "expected non-standard axiom (hidden_rec_ax) in con-ron stderr: {}",
            cr.stderr
        );
        println!(
            "XCHECK_ROW row={} sample=rec_rule_only_axiom target=uses_rec_rule axioms=Other[hidden_rec_ax] cmp=- con_ron=exit{}(ms={},t={}) con_ron_cmp=- con_ron_msg={:?}",
            rows_checked + 1,
            cr.exit_code,
            cr.elapsed_ms,
            cr.reported_t.as_deref().unwrap_or("-"),
            summarize_con_ron_reason(&cr),
        );
        rows_checked += 1;
    }

    // -------------------------------------------------------------------------
    // Rows 20..=29: Statement comparison positive & negative inline samples
    // (`sig_with_proof`, `sig_proof_heavy`, `multi_dep`, `multi_match`,
    // `swapped_stmt`, `def_sorry`, `def_val_diff`, `opaque_diff`,
    // `both_def_sorry`, `stmt_not_hole`), each checked against:
    //   (a) `krino-check` axiom analysis AND `Lean.collectAxioms`,
    //   (b) `krino-check` statement comparison,
    //   (c) `con-ron --verified --jobs=1`,
    //   (d) `con-ron --verified --jobs=1 --compare`.
    // -------------------------------------------------------------------------
    enum WantCompare {
        Match,
        Reject(CompareErrorKind, &'static str),
    }

    struct CompareRow<'a> {
        label: &'a str,
        module: &'a str,
        proof_src: &'a str,
        stmt_src: Option<&'a str>, // None => rewrite proof_src via extract_proof_spans
        targets: &'a [&'a str],
        focus_target: &'a str,
        want_axioms: &'a str,
        want_cmp: WantCompare,
        want_con_ron: i32,
        want_con_ron_substrs: &'a [&'a str],
        want_con_ron_cmp: i32,
        want_con_ron_cmp_substrs: &'a [&'a str],
    }

    let compare_rows = [
        CompareRow {
            label: "compare_sig_with_proof",
            module: "XCSigProof",
            proof_src: concat!(
                "def boundedVal (n : Nat) (h : n < 10) : Nat := n + 1\n",
                "theorem sig_with_proof (a : Nat) (h : a < 5) :\n",
                "    boundedVal a (by omega) = a + 1 ∧ (⟨a, by omega⟩ : Fin 10).val = a := by\n",
                "  have p1 : a + 0 = a := by omega\n",
                "  have p2 : a + 1 < 10 := by omega\n",
                "  have p3 : (⟨a + 1, by omega⟩ : Fin 10).val = a + 1 := rfl\n",
                "  exact ⟨by unfold boundedVal; omega, rfl⟩\n",
            ),
            stmt_src: None,
            targets: &["sig_with_proof"],
            focus_target: "sig_with_proof",
            want_axioms: "Standard[Classical.choice,Quot.sound,propext]",
            want_cmp: WantCompare::Match,
            want_con_ron: 0,
            want_con_ron_substrs: &["accepted"],
            want_con_ron_cmp: 0,
            want_con_ron_cmp_substrs: &["theorem sig_with_proof justified by the solution"],
        },
        CompareRow {
            label: "compare_sig_proof_heavy",
            module: "XCSigHeavy",
            proof_src: concat!(
                "theorem sig_proof_heavy (xs : List Nat) (h : xs.length > 0) :\n",
                "    xs[0]'(by omega) = xs.head (by intro he; subst he; simp at h) := by\n",
                "  cases xs with\n",
                "  | nil => cases h\n",
                "  | cons x rest =>\n",
                "    have q1 : (x :: rest)[0]'(by simp) = x := rfl\n",
                "    have q2 : (x :: rest).length > 0 := by simp\n",
                "    exact q1\n",
            ),
            stmt_src: None,
            targets: &["sig_proof_heavy"],
            focus_target: "sig_proof_heavy",
            want_axioms: "Standard[propext]",
            want_cmp: WantCompare::Match,
            want_con_ron: 0,
            want_con_ron_substrs: &["accepted"],
            want_con_ron_cmp: 0,
            want_con_ron_cmp_substrs: &["theorem sig_proof_heavy justified by the solution"],
        },
        CompareRow {
            label: "compare_multi_dep",
            module: "XCMultiDep",
            proof_src: concat!(
                "theorem base_thm (n : Nat) : n + 0 = n := Nat.add_zero n\n",
                "theorem dep_thm (n : Nat) : (fun (_ : n + 0 = n) => n + 0) (base_thm n) = n := by\n",
                "  exact base_thm n\n",
            ),
            stmt_src: None,
            targets: &["base_thm", "dep_thm"],
            focus_target: "dep_thm",
            want_axioms: "Empty",
            want_cmp: WantCompare::Match,
            want_con_ron: 0,
            want_con_ron_substrs: &["accepted"],
            want_con_ron_cmp: 0,
            want_con_ron_cmp_substrs: &[
                "theorem base_thm justified by the solution",
                "theorem dep_thm justified by the solution",
            ],
        },
        CompareRow {
            label: "compare_multi_match",
            module: "XCMultiMatch",
            proof_src: concat!(
                "theorem aaa (o : Option Nat) : o = o := by\n",
                "  have h : (match o with | none => 0 | some n => n) = (match o with | none => 0 | some n => n) := rfl\n",
                "  cases o with\n",
                "  | none => rfl\n",
                "  | some _ => rfl\n",
                "def pick (o : Option Nat) : Nat :=\n",
                "  match o with\n",
                "  | none => 0\n",
                "  | some n => n\n",
                "theorem bbb (o : Option Nat) : (match o with | none => 0 | some n => n) = pick o := by\n",
                "  cases o with\n",
                "  | none => rfl\n",
                "  | some _ => rfl\n",
            ),
            stmt_src: None,
            targets: &["aaa", "bbb"],
            focus_target: "bbb",
            want_axioms: "Empty",
            want_cmp: WantCompare::Match,
            want_con_ron: 0,
            want_con_ron_substrs: &["accepted"],
            want_con_ron_cmp: 0,
            want_con_ron_cmp_substrs: &[
                "theorem aaa justified by the solution",
                "theorem bbb justified by the solution",
            ],
        },
        CompareRow {
            label: "compare_swapped_stmt",
            module: "XCSwap",
            proof_src: "theorem target_thm : True := trivial\n",
            stmt_src: Some("theorem target_thm : False := sorry\n"),
            targets: &["target_thm"],
            focus_target: "target_thm",
            want_axioms: "Empty",
            want_cmp: WantCompare::Reject(CompareErrorKind::TargetTypeMismatch, "target_thm"),
            want_con_ron: 0,
            want_con_ron_substrs: &["accepted"],
            want_con_ron_cmp: 1,
            want_con_ron_cmp_substrs: &["axiom target_thm is not justified by the solution"],
        },
        CompareRow {
            label: "compare_def_sorry",
            module: "XCDefSorry",
            proof_src: concat!(
                "def helper_val (n : Nat) : Nat := n + 1\n",
                "theorem uses_helper (n : Nat) : helper_val n = n + 1 := rfl\n",
            ),
            stmt_src: Some(concat!(
                "def helper_val (n : Nat) : Nat := sorry\n",
                "theorem uses_helper (n : Nat) : helper_val n = n + 1 := sorry\n",
            )),
            targets: &["uses_helper"],
            focus_target: "uses_helper",
            want_axioms: "Empty",
            want_cmp: WantCompare::Reject(CompareErrorKind::DefValueMismatch, "helper_val"),
            want_con_ron: 0,
            want_con_ron_substrs: &["accepted"],
            want_con_ron_cmp: 0,
            want_con_ron_cmp_substrs: &[
                "def helper_val justified by the solution",
                "theorem uses_helper justified by the solution",
            ],
        },
        CompareRow {
            label: "compare_def_val_diff",
            module: "XCDefDiff",
            proof_src: "def k : Nat := 1\ntheorem tk : k = k := rfl\n",
            stmt_src: Some("def k : Nat := 2\ntheorem tk : k = k := sorry\n"),
            targets: &["tk"],
            focus_target: "tk",
            want_axioms: "Empty",
            want_cmp: WantCompare::Reject(CompareErrorKind::DefValueMismatch, "k"),
            want_con_ron: 0,
            want_con_ron_substrs: &["accepted"],
            want_con_ron_cmp: 1,
            want_con_ron_cmp_substrs: &[
                "axiom tk is not justified by the solution",
                "its type reads k",
            ],
        },
        CompareRow {
            label: "compare_opaque_diff",
            module: "XCOpaqueDiff",
            proof_src: concat!(
                "opaque secret_num : Nat := 42\n",
                "theorem about_secret : secret_num = secret_num := rfl\n",
            ),
            stmt_src: Some(concat!(
                "opaque secret_num : Nat := 99\n",
                "theorem about_secret : secret_num = secret_num := sorry\n",
            )),
            targets: &["about_secret"],
            focus_target: "about_secret",
            want_axioms: "Empty",
            want_cmp: WantCompare::Reject(CompareErrorKind::OpaqueValueMismatch, "secret_num"),
            want_con_ron: 0,
            want_con_ron_substrs: &["accepted"],
            want_con_ron_cmp: 0,
            want_con_ron_cmp_substrs: &["theorem about_secret justified by the solution"],
        },
        CompareRow {
            label: "compare_both_def_sorry",
            module: "XCBothDefSorry",
            proof_src: "def broken : Nat := sorry\ntheorem uses_broken : broken = broken := rfl\n",
            stmt_src: None,
            targets: &["uses_broken"],
            focus_target: "uses_broken",
            want_axioms: "SorryAx[direct:broken]",
            want_cmp: WantCompare::Match,
            want_con_ron: 2,
            want_con_ron_substrs: &["sorryAx"],
            want_con_ron_cmp: 2,
            want_con_ron_cmp_substrs: &["sorryAx"],
        },
        CompareRow {
            label: "compare_stmt_not_hole",
            module: "XCNotHole",
            proof_src: "theorem exact_thm : 1 = 1 := rfl\n",
            stmt_src: Some("theorem exact_thm : 1 = 1 := rfl\n"),
            targets: &["exact_thm"],
            focus_target: "exact_thm",
            want_axioms: "Empty",
            want_cmp: WantCompare::Reject(CompareErrorKind::StatementNotAHole, "exact_thm"),
            want_con_ron: 0,
            want_con_ron_substrs: &["accepted"],
            want_con_ron_cmp: 0,
            want_con_ron_cmp_substrs: &["0 axioms justified by the solution"],
        },
    ];

    let mut inferred_mismatches: Vec<String> = Vec::new();
    let mut record_inferred = |msg: String| {
        eprintln!("INFERRED_MISMATCH: {msg}");
        inferred_mismatches.push(msg);
    };
    for row in &compare_rows {
        let p_dir = tmp.path().join(format!("cmp-p-{}", row.label));
        let s_dir = tmp.path().join(format!("cmp-s-{}", row.label));
        fs::create_dir(&p_dir).unwrap();
        fs::create_dir(&s_dir).unwrap();

        let p_bytes = tc.compile_and_export(&p_dir, row.module, row.proof_src, row.targets);
        let stmt_source = match row.stmt_src {
            Some(explicit) => explicit.to_string(),
            None => tc.rewrite_to_statement_source(&s_dir, row.module, row.proof_src, row.targets),
        };
        let s_bytes = tc.compile_and_export(&s_dir, row.module, &stmt_source, row.targets);
        let p_path = p_dir.join("proof.ndjson");
        let s_path = s_dir.join("statement.ndjson");
        fs::write(&p_path, &p_bytes).unwrap();
        fs::write(&s_path, &s_bytes).unwrap();

        let p_exp = parse_bytes(&p_bytes, row.targets);
        let s_exp = parse_bytes(&s_bytes, row.targets);

        // (a) Proof-side axiom analysis verified against Lean.collectAxioms.
        let an = analyze_export(&p_exp).expect("analyze comparison proof");
        let focus_id = p_exp.resolve_target(row.focus_target).unwrap();
        let rec = an.target(focus_id).unwrap();
        let lean_set = tc.collect_axioms(&p_dir, &script_path, row.module, row.focus_target);
        assert_axioms_match_collect(&p_exp, rec, &lean_set, row.label);
        let got_axioms = format_axiom_summary(&p_exp, rec);
        if got_axioms != row.want_axioms {
            record_inferred(format!(
                "{}: axioms got={got_axioms} want={} (Lean.collectAxioms={lean_set:?})",
                row.label, row.want_axioms
            ));
        }
        if row.want_axioms.starts_with("SorryAx") {
            assert!(
                rec.axioms()
                    .iter()
                    .any(|a| a.class() == AxiomClass::SorryAx)
            );
        }

        // (b) Statement-side comparison.
        let cmp_summary = match row.want_cmp {
            WantCompare::Match => {
                let cmp = compare_exports(&p_exp, &s_exp)
                    .unwrap_or_else(|e| panic!("expected Match on {}, got {e}", row.label));
                assert!(
                    cmp.targets()
                        .iter()
                        .all(|t| t.outcome() == CompareOutcome::Match)
                );
                "Match".to_string()
            }
            WantCompare::Reject(want_kind, want_subj) => {
                let err = match compare_exports(&p_exp, &s_exp) {
                    Ok(_) => panic!("expected Reject on {}", row.label),
                    Err(e) => e,
                };
                assert_eq!(err.kind(), want_kind, "compare kind on {}", row.label);
                assert_eq!(
                    err.subject().unwrap().as_str(),
                    want_subj,
                    "compare subject on {}",
                    row.label
                );
                format!("Reject({:?}({want_subj}))", err.kind())
            }
        };

        // (c) `con-ron` on proof export & (d) `con-ron --compare` on (stmt, proof).
        let cr = tc.run_con_ron(&p_path);
        let cr_combined = format!("{}{}", cr.stdout, cr.stderr);
        if cr.exit_code != row.want_con_ron {
            record_inferred(format!(
                "{}: con-ron exit got={} want={} stdout={:?} stderr={:?}",
                row.label, cr.exit_code, row.want_con_ron, cr.stdout, cr.stderr
            ));
        }
        for &sub in row.want_con_ron_substrs {
            if !cr_combined.contains(sub) {
                record_inferred(format!(
                    "{}: con-ron output missing {sub:?} stdout={:?} stderr={:?}",
                    row.label, cr.stdout, cr.stderr
                ));
            }
        }
        let crc = tc.run_con_ron_compare(&s_path, &p_path);
        let crc_combined = format!("{}{}", crc.stdout, crc.stderr);
        if crc.exit_code != row.want_con_ron_cmp {
            record_inferred(format!(
                "{}: con-ron --compare exit got={} want={} stdout={:?} stderr={:?}",
                row.label, crc.exit_code, row.want_con_ron_cmp, crc.stdout, crc.stderr
            ));
        }
        for &sub in row.want_con_ron_cmp_substrs {
            if !crc_combined.contains(sub) {
                record_inferred(format!(
                    "{}: con-ron --compare output missing {sub:?} stdout={:?} stderr={:?}",
                    row.label, crc.stdout, crc.stderr
                ));
            }
        }

        // Large statement-side export memory check (`sig_with_proof`: ~3.76 MiB stmt).
        if row.label == "compare_sig_with_proof" {
            assert!(
                s_bytes.len() > 3_500_000,
                "expected large sig_with_proof statement export, got {} B",
                s_bytes.len()
            );
            let p_heap = p_exp.estimated_heap_bytes();
            let s_heap = s_exp.estimated_heap_bytes();
            assert!(
                s_heap < s_bytes.len() * 4,
                "sig_with_proof stmt heap={s_heap}"
            );
            let hwm = read_linux_vm_hwm_kib();
            if let Some(hwm) = hwm {
                assert!(hwm > 0 && hwm < 512 * 1024, "unexpected VmHWM={hwm} KiB");
            }
            println!(
                "XCHECK_MEM case=sig_with_proof proof_raw={} proof_n={} proof_l={} proof_e={} proof_d={} proof_heap={} stmt_raw={} stmt_n={} stmt_l={} stmt_e={} stmt_d={} stmt_heap={} vm_hwm_kib={:?}",
                p_bytes.len(),
                p_exp.unique_name_count(),
                p_exp.level_count(),
                p_exp.expr_count(),
                p_exp.decls().len(),
                p_heap,
                s_bytes.len(),
                s_exp.unique_name_count(),
                s_exp.level_count(),
                s_exp.expr_count(),
                s_exp.decls().len(),
                s_heap,
                hwm,
            );
        }
        println!(
            "XCHECK_ROW row={} sample={} target={} axioms={} cmp={cmp_summary} con_ron=exit{}(ms={},t={}) con_ron_cmp=exit{}(ms={},t={}) con_ron_msg={:?} con_ron_cmp_msg={:?}",
            rows_checked + 1,
            row.label,
            row.focus_target,
            format_axiom_summary(&p_exp, rec),
            cr.exit_code,
            cr.elapsed_ms,
            cr.reported_t.as_deref().unwrap_or("-"),
            crc.exit_code,
            crc.elapsed_ms,
            crc.reported_t.as_deref().unwrap_or("-"),
            summarize_con_ron_reason(&cr),
            summarize_con_ron_reason(&crc),
        );
        rows_checked += 1;
    }

    assert!(
        inferred_mismatches.is_empty(),
        "inferred cross-check mismatches:\n{}",
        inferred_mismatches.join("\n")
    );
    assert_eq!(rows_checked, 29, "all 29 frozen cross-check rows must run");
}

#[test]
#[ignore = "requires pinned Lean toolchain"]
fn measure_quotient_dual_memory() {
    let tc = Toolchain::from_env();
    let tmp = TempDir::new("krino-mem-quot-dual");
    let src = corpus_source("quotient.lean");
    let targets = &["Same.equivalence", "Difference.shift"];
    let p_dir = tmp.path().join("proof");
    let s_dir = tmp.path().join("stmt");
    fs::create_dir(&p_dir).unwrap();
    fs::create_dir(&s_dir).unwrap();
    let p_bytes = tc.compile_and_export(&p_dir, "MemQuotDual", &src, targets);
    let stmt_src = tc.rewrite_to_statement_source(&s_dir, "MemQuotDual", &src, targets);
    let s_bytes = tc.compile_and_export(&s_dir, "MemQuotDual", &stmt_src, targets);

    let p_exp = parse_bytes(&p_bytes, targets);
    let s_exp = parse_bytes(&s_bytes, targets);
    let an = analyze_export(&p_exp).expect("analyze quotient dual");
    assert_eq!(an.targets().len(), 2);
    let cmp = compare_exports(&p_exp, &s_exp).expect("compare quotient dual");
    assert_eq!(cmp.targets().len(), 2);

    assert!(
        p_bytes.len() > 3_500_000,
        "quotient proof={}",
        p_bytes.len()
    );
    let p_heap = p_exp.estimated_heap_bytes();
    let s_heap = s_exp.estimated_heap_bytes();
    assert!(p_heap < p_bytes.len() * 4, "quotient proof heap={p_heap}");
    assert!(s_heap < s_bytes.len() * 6, "quotient stmt heap={s_heap}");
    let hwm = read_linux_vm_hwm_kib();
    if let Some(hwm) = hwm {
        assert!(hwm > 0 && hwm < 512 * 1024, "unexpected VmHWM={hwm} KiB");
    }
    println!(
        "ISOLATED_MEM case=quotient_dual proof_raw={} proof_n={} proof_l={} proof_e={} proof_d={} proof_heap={} stmt_raw={} stmt_n={} stmt_l={} stmt_e={} stmt_d={} stmt_heap={} vm_hwm_kib={:?}",
        p_bytes.len(),
        p_exp.unique_name_count(),
        p_exp.level_count(),
        p_exp.expr_count(),
        p_exp.decls().len(),
        p_heap,
        s_bytes.len(),
        s_exp.unique_name_count(),
        s_exp.level_count(),
        s_exp.expr_count(),
        s_exp.decls().len(),
        s_heap,
        hwm,
    );
}

#[test]
#[ignore = "requires pinned Lean toolchain"]
fn measure_sig_with_proof_memory() {
    let tc = Toolchain::from_env();
    let tmp = TempDir::new("krino-mem-sig-proof");
    let src = concat!(
        "def boundedVal (n : Nat) (h : n < 10) : Nat := n + 1\n",
        "theorem sig_with_proof (a : Nat) (h : a < 5) :\n",
        "    boundedVal a (by omega) = a + 1 ∧ (⟨a, by omega⟩ : Fin 10).val = a := by\n",
        "  have p1 : a + 0 = a := by omega\n",
        "  have p2 : a + 1 < 10 := by omega\n",
        "  have p3 : (⟨a + 1, by omega⟩ : Fin 10).val = a + 1 := rfl\n",
        "  exact ⟨by unfold boundedVal; omega, rfl⟩\n",
    );
    let targets = &["sig_with_proof"];
    let p_dir = tmp.path().join("proof");
    let s_dir = tmp.path().join("stmt");
    fs::create_dir(&p_dir).unwrap();
    fs::create_dir(&s_dir).unwrap();
    let p_bytes = tc.compile_and_export(&p_dir, "MemSigProof", src, targets);
    let stmt_src = tc.rewrite_to_statement_source(&s_dir, "MemSigProof", src, targets);
    let s_bytes = tc.compile_and_export(&s_dir, "MemSigProof", &stmt_src, targets);

    let p_exp = parse_bytes(&p_bytes, targets);
    let s_exp = parse_bytes(&s_bytes, targets);
    let an = analyze_export(&p_exp).expect("analyze sig_with_proof");
    assert_eq!(an.targets().len(), 1);
    let cmp = compare_exports(&p_exp, &s_exp).expect("compare sig_with_proof");
    assert_eq!(cmp.targets().len(), 1);

    assert!(
        s_bytes.len() > 3_500_000,
        "sig_with_proof stmt={}",
        s_bytes.len()
    );
    let p_heap = p_exp.estimated_heap_bytes();
    let s_heap = s_exp.estimated_heap_bytes();
    assert!(
        p_heap < p_bytes.len() * 6,
        "sig_with_proof proof heap={p_heap}"
    );
    assert!(
        s_heap < s_bytes.len() * 4,
        "sig_with_proof stmt heap={s_heap}"
    );
    let hwm = read_linux_vm_hwm_kib();
    if let Some(hwm) = hwm {
        assert!(hwm > 0 && hwm < 512 * 1024, "unexpected VmHWM={hwm} KiB");
    }
    println!(
        "ISOLATED_MEM case=sig_with_proof proof_raw={} proof_n={} proof_l={} proof_e={} proof_d={} proof_heap={} stmt_raw={} stmt_n={} stmt_l={} stmt_e={} stmt_d={} stmt_heap={} vm_hwm_kib={:?}",
        p_bytes.len(),
        p_exp.unique_name_count(),
        p_exp.level_count(),
        p_exp.expr_count(),
        p_exp.decls().len(),
        p_heap,
        s_bytes.len(),
        s_exp.unique_name_count(),
        s_exp.level_count(),
        s_exp.expr_count(),
        s_exp.decls().len(),
        s_heap,
        hwm,
    );
}
