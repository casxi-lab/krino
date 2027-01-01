#![forbid(unsafe_code)]

//! Pinned-toolchain end-to-end tests for `krino-check-runner` over frozen core
//! corpus samples and deterministic export mutations, running the real pinned
//! `con-ron` and `leanchecker-paranoid` binaries under Linux cgroup v2
//! (`CgroupPolicy::RequireSystemdUserScope`).

#[cfg(target_os = "linux")]
use std::collections::{HashMap, HashSet};
#[cfg(target_os = "linux")]
use std::fs;
#[cfg(target_os = "linux")]
use std::path::{Path, PathBuf};
#[cfg(target_os = "linux")]
use std::process::{Command, Stdio};
#[cfg(target_os = "linux")]
use std::sync::atomic::AtomicBool;
#[cfg(target_os = "linux")]
use std::sync::{Mutex, MutexGuard, OnceLock, PoisonError};
#[cfg(target_os = "linux")]
use std::time::Instant;

#[cfg(target_os = "linux")]
use krino_check::checker::{
    CheckerKind, CombinedVerdict, ConRonOutcome, ParanoidOutcome, con_ron_args,
    leanchecker_paranoid_args,
};
#[cfg(target_os = "linux")]
use krino_check::export::ExportLimits;
#[cfg(target_os = "linux")]
use krino_check::jcs::canonicalize_value;
#[cfg(target_os = "linux")]
use krino_check::json::{JsonValue, parse_json_line};
#[cfg(target_os = "linux")]
use krino_check::seal::{SealBundleRequest, open_for_check, seal_export_bundle};
#[cfg(target_os = "linux")]
use krino_check::sha256::{Digest, sha256};
#[cfg(target_os = "linux")]
use krino_check_runner::{
    CheckDispatch, CheckRunOptions, CheckRunOutcome, CheckRunRequest, CheckerBinaries,
    CheckerBudget, CheckerRunRecord, DualCheckBudgets, DualCheckReport,
    PARANOID_DEFAULT_MEMORY_HARD_BYTES, PARANOID_DEFAULT_MEMORY_SOFT_BYTES, make_check_resolver,
    run_dual_check,
};
#[cfg(target_os = "linux")]
use krino_job::{
    BudgetKind, CgroupPolicy, HandoffDir, HostBackend, HostBackendConfig, JobClock, JobLayer,
    MemoryEnforcement, SessionId, TerminalState, Versions,
};

// Serialize pinned-toolchain checker runs to avoid concurrent
// `systemd-run --user --scope` contention across test threads.
#[cfg(target_os = "linux")]
static E2E_TEST_LOCK: Mutex<()> = Mutex::new(());

#[cfg(target_os = "linux")]
fn lock_e2e_tests() -> MutexGuard<'static, ()> {
    E2E_TEST_LOCK.lock().unwrap_or_else(PoisonError::into_inner)
}

#[cfg(target_os = "linux")]
#[derive(Clone)]
struct MonotonicClock(Instant);

#[cfg(target_os = "linux")]
impl MonotonicClock {
    fn new() -> Self {
        Self(Instant::now())
    }
}

#[cfg(target_os = "linux")]
impl JobClock for MonotonicClock {
    fn now_ns(&mut self) -> u64 {
        u64::try_from(self.0.elapsed().as_nanos()).unwrap_or(u64::MAX)
    }

    fn fork(&self) -> Box<dyn JobClock> {
        Box::new(self.clone())
    }
}

#[cfg(target_os = "linux")]
struct PinnedToolchain {
    root: PathBuf,
    lean: PathBuf,
    leanexport: PathBuf,
    binaries: CheckerBinaries,
    exporter_sha256: Digest,
}

#[cfg(target_os = "linux")]
impl PinnedToolchain {
    fn get() -> &'static Self {
        static TOOLCHAIN: OnceLock<PinnedToolchain> = OnceLock::new();
        TOOLCHAIN.get_or_init(|| {
            let root = match std::env::var_os("KRINO_LEAN_TOOLCHAIN_DIR") {
                Some(v) if !v.is_empty() => PathBuf::from(v),
                _ => panic!(
                    "KRINO_LEAN_TOOLCHAIN_DIR must be set to the unpacked pinned Lean toolchain directory"
                ),
            };
            let bin = root.join("bin");
            let lean = bin.join("lean");
            let leanexport = bin.join("leanexport");
            let con_ron = bin.join(CheckerKind::ConRon.binary_name());
            let paranoid = bin.join(CheckerKind::LeanCheckerParanoid.binary_name());
            for (name, path) in [
                ("lean", &lean),
                ("leanexport", &leanexport),
                ("con-ron", &con_ron),
                ("leanchecker-paranoid", &paranoid),
            ] {
                assert!(
                    path.is_file(),
                    "pinned {name} binary not found at {}",
                    path.display()
                );
            }
            let exporter_sha256 = sha256(
                &fs::read(&leanexport)
                    .unwrap_or_else(|e| panic!("read {}: {e}", leanexport.display())),
            );
            let binaries = CheckerBinaries::from_toolchain_dir(&root);
            Self {
                root,
                lean,
                leanexport,
                binaries,
                exporter_sha256,
            }
        })
    }
}

#[cfg(target_os = "linux")]
fn real_worker_bin() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_krino-check-worker"))
}

#[cfg(target_os = "linux")]
fn test_handoff_dir(label: &str) -> HandoffDir {
    let root = PathBuf::from(env!("CARGO_TARGET_TMPDIR"));
    fs::create_dir_all(&root).expect("create target tmpdir");
    HandoffDir::new_in(&root, label).expect("create handoff dir")
}

#[cfg(target_os = "linux")]
fn corpus_source(stem: &str) -> String {
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../corpus/core")
        .join(format!("{stem}.lean"));
    fs::read_to_string(&path).unwrap_or_else(|e| panic!("read {}: {e}", path.display()))
}

#[cfg(target_os = "linux")]
fn compile_and_export(
    tc: &PinnedToolchain,
    label: &str,
    module: &str,
    source: &str,
    targets: &[&str],
) -> Vec<u8> {
    let mut dir = test_handoff_dir(label);
    let work_dir = dir.path();
    let lean_file = format!("{module}.lean");
    let olean_file = format!("{module}.olean");
    fs::write(work_dir.join(&lean_file), source.as_bytes()).expect("write lean source");

    let compile = Command::new(&tc.lean)
        .args(["-j", "1", "-o", &olean_file, &lean_file])
        .current_dir(work_dir)
        .env_clear()
        .env("LEAN_SYSROOT", &tc.root)
        .env("LEAN_PATH", work_dir)
        .env("LEAN_ABORT_ON_PANIC", "1")
        .env("TMPDIR", work_dir)
        .stdin(Stdio::null())
        .output()
        .unwrap_or_else(|e| panic!("failed to run {}: {e}", tc.lean.display()));
    assert!(
        compile.status.success(),
        "lean failed on {module} ({}): stdout={:?} stderr={:?}",
        compile.status,
        String::from_utf8_lossy(&compile.stdout),
        String::from_utf8_lossy(&compile.stderr),
    );

    let mut args = vec![module, "--"];
    args.extend_from_slice(targets);
    let export = Command::new(&tc.leanexport)
        .args(args)
        .current_dir(work_dir)
        .env_clear()
        .env("LEAN_SYSROOT", &tc.root)
        .env("LEAN_PATH", work_dir)
        .env("LEAN_ABORT_ON_PANIC", "1")
        .env("LEAN_NUM_THREADS", "1")
        .env("TMPDIR", work_dir)
        .stdin(Stdio::null())
        .output()
        .unwrap_or_else(|e| panic!("failed to run {}: {e}", tc.leanexport.display()));
    assert!(
        export.status.success(),
        "leanexport failed on {module} ({}): stdout={:?} stderr={:?}",
        export.status,
        String::from_utf8_lossy(&export.stdout),
        String::from_utf8_lossy(&export.stderr),
    );

    let bytes = export.stdout;
    dir.cleanup().expect("cleanup export scratch dir");
    bytes
}

#[cfg(target_os = "linux")]
fn cached_induction_total_append(tc: &PinnedToolchain) -> &'static (Vec<u8>, Vec<u8>) {
    static CACHE: OnceLock<(Vec<u8>, Vec<u8>)> = OnceLock::new();
    CACHE.get_or_init(|| {
        let source = corpus_source("induction");
        let export = compile_and_export(
            tc,
            "export-induction",
            "InductionPinned",
            &source,
            &["total_append"],
        );
        (source.into_bytes(), export)
    })
}

#[cfg(target_os = "linux")]
fn cached_quotient_difference_shift(tc: &PinnedToolchain) -> &'static (Vec<u8>, Vec<u8>) {
    static CACHE: OnceLock<(Vec<u8>, Vec<u8>)> = OnceLock::new();
    CACHE.get_or_init(|| {
        let source = corpus_source("quotient");
        let export = compile_and_export(
            tc,
            "export-quotient-shift",
            "QuotientShiftPinned",
            &source,
            &["Difference.shift"],
        );
        (source.into_bytes(), export)
    })
}

#[cfg(target_os = "linux")]
fn matches_name_path(id: u64, parents: &HashMap<u64, (u64, String)>, target_path: &[&str]) -> bool {
    let mut rev = Vec::new();
    let mut cur = id;
    while cur != 0 {
        let Some((pre, seg)) = parents.get(&cur) else {
            return false;
        };
        rev.push(seg.as_str());
        cur = *pre;
    }
    rev.reverse();
    rev.as_slice() == target_path
}

/// Replaces `thm.value` for `target_path` with the first `sort 0` expression
/// index in a real format 3.1.0 export, keeping the export structurally valid
/// and closed while breaking the theorem's proof term.
#[cfg(target_os = "linux")]
fn mutate_thm_value_to_sort0(export_bytes: &[u8], target_path: &[&str]) -> Vec<u8> {
    let text = std::str::from_utf8(export_bytes).expect("export is UTF-8");
    let mut parents: HashMap<u64, (u64, String)> = HashMap::new();
    let mut target_ids: HashSet<u64> = HashSet::new();
    let mut sort0_ie: Option<String> = None;
    let mut out = String::with_capacity(export_bytes.len());
    let mut mutated = 0usize;

    for (idx, line) in text.lines().enumerate() {
        if idx == 0 {
            out.push_str(line);
            out.push('\n');
            continue;
        }
        let JsonValue::Object(mut obj) = parse_json_line(line, 32).expect("valid export JSON line")
        else {
            panic!("export line must be JSON object");
        };
        if let Some(JsonValue::Number(id_str)) = obj.get("in") {
            let id: u64 = id_str.parse().expect("valid name id");
            if let Some(JsonValue::Object(s_obj)) = obj.get("str") {
                let JsonValue::Number(pre) = &s_obj["pre"] else {
                    panic!("expected numeric str.pre");
                };
                let JsonValue::String(seg) = &s_obj["str"] else {
                    panic!("expected string str.str");
                };
                parents.insert(id, (pre.parse().expect("valid pre id"), seg.clone()));
                if matches_name_path(id, &parents, target_path) {
                    target_ids.insert(id);
                }
            }
        } else if sort0_ie.is_none()
            && let Some(JsonValue::Number(ie_str)) = obj.get("ie")
            && matches!(obj.get("sort"), Some(JsonValue::Number(lv)) if lv == "0")
        {
            sort0_ie = Some(ie_str.clone());
        } else if let Some(JsonValue::Object(thm)) = obj.get_mut("thm")
            && let Some(JsonValue::Number(name_str)) = thm.get("name")
            && name_str
                .parse::<u64>()
                .ok()
                .is_some_and(|id| target_ids.contains(&id))
        {
            let sort0 = sort0_ie
                .as_ref()
                .expect("sort 0 ie record must precede target thm");
            assert!(thm.contains_key("value"), "thm record must contain value");
            thm.insert("value".to_owned(), JsonValue::Number(sort0.clone()));
            let rewritten =
                canonicalize_value(&JsonValue::Object(obj)).expect("canonicalize mutated thm");
            out.push_str(&rewritten);
            out.push('\n');
            mutated += 1;
            continue;
        }
        out.push_str(line);
        out.push('\n');
    }

    assert_eq!(
        mutated, 1,
        "expected exactly 1 thm mutation for {target_path:?}, got {mutated}"
    );
    out.into_bytes()
}

/// Replaces `quot.levelParams` with `[]` and `quot.type` with the first
/// `sort 0` expression index on the `Quot.mk` declaration, keeping the export
/// structurally valid and closed while tripping quotient validation.
#[cfg(target_os = "linux")]
fn mutate_quot_mk_to_sort0(export_bytes: &[u8]) -> Vec<u8> {
    let text = std::str::from_utf8(export_bytes).expect("export is UTF-8");
    let mut parents: HashMap<u64, (u64, String)> = HashMap::new();
    let mut quot_mk_ids: HashSet<u64> = HashSet::new();
    let mut sort0_ie: Option<String> = None;
    let mut out = String::with_capacity(export_bytes.len());
    let mut mutated = 0usize;

    for (idx, line) in text.lines().enumerate() {
        if idx == 0 {
            out.push_str(line);
            out.push('\n');
            continue;
        }
        let JsonValue::Object(mut obj) = parse_json_line(line, 32).expect("valid export JSON line")
        else {
            panic!("export line must be JSON object");
        };
        if let Some(JsonValue::Number(id_str)) = obj.get("in") {
            let id: u64 = id_str.parse().expect("valid name id");
            if let Some(JsonValue::Object(s_obj)) = obj.get("str") {
                let JsonValue::Number(pre) = &s_obj["pre"] else {
                    panic!("expected numeric str.pre");
                };
                let JsonValue::String(seg) = &s_obj["str"] else {
                    panic!("expected string str.str");
                };
                parents.insert(id, (pre.parse().expect("valid pre id"), seg.clone()));
                if matches_name_path(id, &parents, &["Quot", "mk"]) {
                    quot_mk_ids.insert(id);
                }
            }
        } else if sort0_ie.is_none()
            && let Some(JsonValue::Number(ie_str)) = obj.get("ie")
            && matches!(obj.get("sort"), Some(JsonValue::Number(lv)) if lv == "0")
        {
            sort0_ie = Some(ie_str.clone());
        } else if let Some(JsonValue::Object(quot)) = obj.get_mut("quot")
            && let Some(JsonValue::Number(name_str)) = quot.get("name")
            && name_str
                .parse::<u64>()
                .ok()
                .is_some_and(|id| quot_mk_ids.contains(&id))
        {
            let sort0 = sort0_ie
                .as_ref()
                .expect("sort 0 ie record must precede Quot.mk");
            assert!(
                quot.contains_key("levelParams") && quot.contains_key("type"),
                "quot record must contain levelParams and type"
            );
            quot.insert("levelParams".to_owned(), JsonValue::Array(Vec::new()));
            quot.insert("type".to_owned(), JsonValue::Number(sort0.clone()));
            let rewritten =
                canonicalize_value(&JsonValue::Object(obj)).expect("canonicalize mutated quot");
            out.push_str(&rewritten);
            out.push('\n');
            mutated += 1;
            continue;
        }
        out.push_str(line);
        out.push('\n');
    }

    assert_eq!(
        mutated, 1,
        "expected exactly 1 Quot.mk mutation, got {mutated}"
    );
    out.into_bytes()
}

#[cfg(target_os = "linux")]
fn make_cgroup_layer() -> (
    JobLayer<HostBackend, MonotonicClock>,
    CheckDispatch,
    SessionId,
) {
    let dispatch = CheckDispatch::new();
    let clock = MonotonicClock::new();
    let cfg = HostBackendConfig {
        cgroup_policy: CgroupPolicy::RequireSystemdUserScope,
        ..HostBackendConfig::default()
    };
    let backend = HostBackend::new(clock.fork(), cfg, make_check_resolver(&dispatch)).expect(
        "CgroupPolicy::RequireSystemdUserScope requires unprivileged systemd-run --user memory delegation",
    );
    let mut layer = JobLayer::new(backend, clock);
    let session = layer.open_session().expect("open session");
    (layer, dispatch, session)
}

#[cfg(target_os = "linux")]
#[derive(Clone, Copy)]
enum ExpectedExec {
    Exited(i32),
    MemoryOom,
}

#[cfg(target_os = "linux")]
struct ExpectedCase {
    con_ron: ConRonOutcome,
    con_ron_exec: ExpectedExec,
    paranoid: ParanoidOutcome,
    paranoid_exec: ExpectedExec,
    verdict: CombinedVerdict,
    disagreement: bool,
    retryable: bool,
    committed: bool,
}

#[cfg(target_os = "linux")]
fn assert_checker_record(
    rec: &CheckerRunRecord,
    checker: CheckerKind,
    expected_argv: &[String],
    budget: CheckerBudget,
    exec: ExpectedExec,
) {
    assert_eq!(rec.checker, checker);
    assert!(rec.job_id.is_some(), "{checker}: expected submitted job_id");
    assert!(
        rec.checker_launched,
        "{checker}: expected checker_launched == true (notes={:?})",
        rec.diagnostic_notes
    );
    assert_eq!(rec.pinned_revision, Some(checker.pinned_revision()));
    assert_eq!(rec.argv, expected_argv);
    assert!(
        rec.cleanup_errors.is_empty(),
        "{checker}: unexpected cleanup_errors: {:?}",
        rec.cleanup_errors
    );
    let expected_hard = budget
        .memory_hard_bytes
        .expect("cgroup v2 test budget must configure hard memory limit");
    assert_eq!(
        rec.host_record.as_ref().map(|r| &r.memory_enforcement),
        Some(&MemoryEnforcement::CgroupV2 {
            soft_bytes: budget.memory_soft_bytes,
            hard_bytes: expected_hard,
        }),
        "{checker}: expected CgroupV2 enforcement with configured limits"
    );

    match exec {
        ExpectedExec::Exited(code) => {
            assert!(
                rec.resource_usage.worker_elapsed_ms.is_some(),
                "{checker}: expected worker_elapsed_ms to be recorded, notes={:?}",
                rec.diagnostic_notes
            );
            assert!(
                rec.resource_usage.peak_memory_bytes.is_some_and(|n| n > 0),
                "{checker}: expected positive cgroup v2 memory.peak, got {:?}, notes={:?}",
                rec.resource_usage.peak_memory_bytes,
                rec.diagnostic_notes
            );
            assert_eq!(
                rec.verified_binary_sha256,
                Some(checker.expected_digest()),
                "{checker}: expected pinned verified_binary_sha256"
            );
            assert_eq!(
                rec.exit_code,
                Some(code),
                "{checker}: unexpected exit_code (stdout={:?}, stderr={:?}, notes={:?})",
                rec.stdout,
                rec.stderr,
                rec.diagnostic_notes
            );
            assert!(
                rec.signal.is_none(),
                "{checker}: expected signal=None on normal exit, got {:?}",
                rec.signal
            );
        }
        ExpectedExec::MemoryOom => {
            assert!(
                matches!(
                    rec.terminal_state,
                    Some(TerminalState::ResourceExhausted(d)) if d.kind == BudgetKind::Memory
                ),
                "{checker}: expected ResourceExhausted(Memory), got {:?}",
                rec.terminal_state
            );
            assert!(
                rec.exit_code.is_none(),
                "{checker}: exit_code must be None under ResourceExhausted, got {:?}",
                rec.exit_code
            );
            assert!(
                rec.signal.is_none(),
                "{checker}: signal must be None under ResourceExhausted, got {:?}",
                rec.signal
            );
            assert!(
                rec.verified_binary_sha256.is_none(),
                "{checker}: verified_binary_sha256 must be None under ResourceExhausted"
            );
            if let Some(peak) = rec.resource_usage.peak_memory_bytes {
                assert!(
                    peak > 0 && peak <= expected_hard,
                    "{checker}: expected 0 < peak_memory_bytes <= {expected_hard}, got {peak}"
                );
            }
            for note in &rec.diagnostic_notes {
                let lower = note.to_ascii_lowercase();
                assert!(
                    !lower.contains("pre-exec") && !lower.contains("spawn"),
                    "{checker}: OOM run must not fail pre-exec or spawn; unexpected note {note:?}"
                );
            }
        }
    }
}

#[cfg(target_os = "linux")]
fn log_oom_summary(label: &str, report: &DualCheckReport) {
    use std::io::Write as _;
    let cr = &report.con_ron;
    let par = &report.leanchecker_paranoid;
    let cr_sig = cr.host_record.as_ref().and_then(|r| r.termination_signal);
    let par_sig = par.host_record.as_ref().and_then(|r| r.termination_signal);
    let _ = writeln!(
        std::io::stderr(),
        "pinned-e2e {label}: con-ron(launched={}, peak={:?}, elapsed_ms={:?}, term_sig={:?}, notes={:?}) leanchecker-paranoid(launched={}, peak={:?}, elapsed_ms={:?}, term_sig={:?}, notes={:?})",
        cr.checker_launched,
        cr.resource_usage.peak_memory_bytes,
        cr.resource_usage.worker_elapsed_ms,
        cr_sig,
        cr.diagnostic_notes,
        par.checker_launched,
        par.resource_usage.peak_memory_bytes,
        par.resource_usage.worker_elapsed_ms,
        par_sig,
        par.diagnostic_notes,
    );
}

#[cfg(target_os = "linux")]
fn run_pinned_case(
    tc: &PinnedToolchain,
    label: &str,
    source_bytes: &[u8],
    export_bytes: &[u8],
    targets: &[&str],
    budgets: DualCheckBudgets,
    expected: ExpectedCase,
) -> DualCheckReport {
    let mut dir = test_handoff_dir(label);
    let bundle_dir = dir.path().join("sealed-bundle");
    let priv_parent = dir.path().join("priv-handoff");
    let staging = dir.path().join("staging");
    fs::create_dir_all(&priv_parent).expect("create priv parent");
    fs::create_dir_all(&staging).expect("create staging parent");

    let bundle = seal_export_bundle(&SealBundleRequest {
        output_dir: &bundle_dir,
        proof_filename: "proof.ndjson",
        proof_bytes: export_bytes,
        statement: None,
        targets,
        rewrite_spans: None,
        source_sha256: sha256(source_bytes),
        exporter_sha256: tc.exporter_sha256,
        compile_job_id: 1,
        limits: ExportLimits::default(),
    })
    .unwrap_or_else(|e| panic!("{label}: seal_export_bundle failed: {e}"));

    let handoff = open_for_check(
        &bundle.manifest_path,
        &bundle_dir,
        &priv_parent,
        bundle.seal_digest,
        ExportLimits::default(),
    )
    .unwrap_or_else(|e| panic!("{label}: open_for_check failed: {e}"));

    let proof_str = handoff
        .proof_path()
        .to_str()
        .expect("proof path is UTF-8")
        .to_owned();
    let expected_cr_argv =
        con_ron_args(budgets.con_ron.parallelism, &proof_str).expect("build con-ron argv");
    let expected_par_argv = leanchecker_paranoid_args(&proof_str).expect("build paranoid argv");

    let (mut layer, dispatch, session) = make_cgroup_layer();
    let options = CheckRunOptions {
        worker_bin: real_worker_bin(),
        budgets,
        staging_parent: Some(staging),
    };
    let req = CheckRunRequest {
        session,
        versions: Versions::new(1, 0, 0),
        handoff: &handoff,
        binaries: &tc.binaries,
        options: &options,
    };
    let cancel = AtomicBool::new(false);
    let outcome = run_dual_check(&mut layer, &dispatch, &req, &cancel)
        .unwrap_or_else(|e| panic!("{label}: run_dual_check failed: {e}"));
    let CheckRunOutcome::Synthesized(report) = outcome else {
        panic!("{label}: expected Synthesized, got {outcome:?}");
    };

    assert_eq!(
        report.synthesis.con_ron(),
        expected.con_ron,
        "{label}: con-ron verdict mismatch (stdout={:?}, stderr={:?}, notes={:?})",
        report.con_ron.stdout,
        report.con_ron.stderr,
        report.con_ron.diagnostic_notes
    );
    assert_eq!(
        report.synthesis.leanchecker_paranoid(),
        expected.paranoid,
        "{label}: leanchecker-paranoid verdict mismatch (stdout={:?}, stderr={:?}, notes={:?})",
        report.leanchecker_paranoid.stdout,
        report.leanchecker_paranoid.stderr,
        report.leanchecker_paranoid.diagnostic_notes
    );
    assert_eq!(report.synthesis.verdict(), expected.verdict);
    assert_eq!(
        report.synthesis.checker_disagreement(),
        expected.disagreement
    );
    assert_eq!(
        report.synthesis.retryable_with_larger_budget(),
        expected.retryable
    );
    assert_eq!(report.conclusion_committed, expected.committed);
    if expected.committed {
        assert_eq!(layer.committed_conclusions(), &[report.parent_job_id]);
    } else {
        assert!(layer.committed_conclusions().is_empty());
    }

    assert_checker_record(
        &report.con_ron,
        CheckerKind::ConRon,
        &expected_cr_argv,
        budgets.con_ron,
        expected.con_ron_exec,
    );
    assert_checker_record(
        &report.leanchecker_paranoid,
        CheckerKind::LeanCheckerParanoid,
        &expected_par_argv,
        budgets.leanchecker_paranoid,
        expected.paranoid_exec,
    );

    handoff.close().expect("close checked handoff");
    assert!(
        layer.shutdown().is_empty(),
        "{label}: layer shutdown reported errors"
    );
    dir.cleanup().expect("cleanup test handoff dir");
    *report
}

#[cfg(target_os = "linux")]
const ACCEPTED_CASE: ExpectedCase = ExpectedCase {
    con_ron: ConRonOutcome::Accepted,
    con_ron_exec: ExpectedExec::Exited(0),
    paranoid: ParanoidOutcome::Accepted,
    paranoid_exec: ExpectedExec::Exited(0),
    verdict: CombinedVerdict::Accepted,
    disagreement: false,
    retryable: false,
    committed: true,
};

#[cfg(target_os = "linux")]
const DECLINED_CASE: ExpectedCase = ExpectedCase {
    con_ron: ConRonOutcome::Declined,
    con_ron_exec: ExpectedExec::Exited(2),
    paranoid: ParanoidOutcome::Accepted,
    paranoid_exec: ExpectedExec::Exited(0),
    verdict: CombinedVerdict::Declined,
    disagreement: false,
    retryable: false,
    committed: false,
};

#[cfg(target_os = "linux")]
const REJECTED_CASE: ExpectedCase = ExpectedCase {
    con_ron: ConRonOutcome::Rejected,
    con_ron_exec: ExpectedExec::Exited(1),
    paranoid: ParanoidOutcome::NotAccepted,
    paranoid_exec: ExpectedExec::Exited(1),
    verdict: CombinedVerdict::Rejected,
    disagreement: false,
    retryable: false,
    committed: false,
};

#[test]
#[ignore = "requires pinned Lean toolchain"]
fn pinned_corpus_induction_total_append_accepted() {
    #[cfg(not(target_os = "linux"))]
    panic!("pinned Lean toolchain tests require 64-bit Arm Linux");

    #[cfg(target_os = "linux")]
    {
        let _guard = lock_e2e_tests();
        let tc = PinnedToolchain::get();
        let (source, export) = cached_induction_total_append(tc);
        let report = run_pinned_case(
            tc,
            "pinned-induction",
            source,
            export,
            &["total_append"],
            DualCheckBudgets::default(),
            ACCEPTED_CASE,
        );
        assert!(
            report.con_ron.stderr.contains("Nat.mul"),
            "expected benign con-ron stderr hoisting notice mentioning Nat.mul, got {:?}",
            report.con_ron.stderr
        );
    }
}

#[test]
#[ignore = "requires pinned Lean toolchain"]
fn pinned_corpus_indexed_vec_length_tolist_accepted() {
    #[cfg(not(target_os = "linux"))]
    panic!("pinned Lean toolchain tests require 64-bit Arm Linux");

    #[cfg(target_os = "linux")]
    {
        let _guard = lock_e2e_tests();
        let tc = PinnedToolchain::get();
        let source = corpus_source("indexed");
        let export = compile_and_export(
            tc,
            "export-indexed",
            "IndexedPinned",
            &source,
            &["Vec.length_toList"],
        );
        run_pinned_case(
            tc,
            "pinned-indexed",
            source.as_bytes(),
            &export,
            &["Vec.length_toList"],
            DualCheckBudgets::default(),
            ACCEPTED_CASE,
        );
    }
}

#[test]
#[ignore = "requires pinned Lean toolchain"]
fn pinned_corpus_quotient_same_equivalence_accepted() {
    #[cfg(not(target_os = "linux"))]
    panic!("pinned Lean toolchain tests require 64-bit Arm Linux");

    #[cfg(target_os = "linux")]
    {
        let _guard = lock_e2e_tests();
        let tc = PinnedToolchain::get();
        let source = corpus_source("quotient");
        let export = compile_and_export(
            tc,
            "export-quotient-equiv",
            "QuotientEquivPinned",
            &source,
            &["Same.equivalence"],
        );
        run_pinned_case(
            tc,
            "pinned-quotient-equiv",
            source.as_bytes(),
            &export,
            &["Same.equivalence"],
            DualCheckBudgets::default(),
            ACCEPTED_CASE,
        );
    }
}

#[test]
#[ignore = "requires pinned Lean toolchain"]
fn pinned_corpus_quotient_difference_shift_accepted() {
    #[cfg(not(target_os = "linux"))]
    panic!("pinned Lean toolchain tests require 64-bit Arm Linux");

    #[cfg(target_os = "linux")]
    {
        let _guard = lock_e2e_tests();
        let tc = PinnedToolchain::get();
        let (source, export) = cached_quotient_difference_shift(tc);
        run_pinned_case(
            tc,
            "pinned-quotient-shift",
            source,
            export,
            &["Difference.shift"],
            DualCheckBudgets::default(),
            ACCEPTED_CASE,
        );
    }
}

#[test]
#[ignore = "requires pinned Lean toolchain"]
fn pinned_corpus_numbers_factors_of_mersenne_67_accepted() {
    #[cfg(not(target_os = "linux"))]
    panic!("pinned Lean toolchain tests require 64-bit Arm Linux");

    #[cfg(target_os = "linux")]
    {
        let _guard = lock_e2e_tests();
        let tc = PinnedToolchain::get();
        let source = corpus_source("numbers");
        let export = compile_and_export(
            tc,
            "export-numbers-m67",
            "NumbersM67Pinned",
            &source,
            &["factors_of_mersenne_67"],
        );
        run_pinned_case(
            tc,
            "pinned-numbers-m67",
            source.as_bytes(),
            &export,
            &["factors_of_mersenne_67"],
            DualCheckBudgets::default(),
            ACCEPTED_CASE,
        );
    }
}

#[test]
#[ignore = "requires pinned Lean toolchain"]
fn pinned_corpus_numbers_remainder_accepted() {
    #[cfg(not(target_os = "linux"))]
    panic!("pinned Lean toolchain tests require 64-bit Arm Linux");

    #[cfg(target_os = "linux")]
    {
        let _guard = lock_e2e_tests();
        let tc = PinnedToolchain::get();
        let source = corpus_source("numbers");
        let export = compile_and_export(
            tc,
            "export-numbers-rem",
            "NumbersRemPinned",
            &source,
            &["remainder"],
        );
        run_pinned_case(
            tc,
            "pinned-numbers-rem",
            source.as_bytes(),
            &export,
            &["remainder"],
            DualCheckBudgets::default(),
            ACCEPTED_CASE,
        );
    }
}

#[test]
#[ignore = "requires pinned Lean toolchain"]
fn pinned_corpus_recursion_euclid_zero_accepted() {
    #[cfg(not(target_os = "linux"))]
    panic!("pinned Lean toolchain tests require 64-bit Arm Linux");

    #[cfg(target_os = "linux")]
    {
        let _guard = lock_e2e_tests();
        let tc = PinnedToolchain::get();
        let source = corpus_source("recursion");
        let export = compile_and_export(
            tc,
            "export-recursion",
            "RecursionPinned",
            &source,
            &["euclid_zero"],
        );
        run_pinned_case(
            tc,
            "pinned-recursion",
            source.as_bytes(),
            &export,
            &["euclid_zero"],
            DualCheckBudgets::default(),
            ACCEPTED_CASE,
        );
    }
}

#[test]
#[ignore = "requires pinned Lean toolchain"]
fn pinned_corpus_native_decide_declined() {
    #[cfg(not(target_os = "linux"))]
    panic!("pinned Lean toolchain tests require 64-bit Arm Linux");

    #[cfg(target_os = "linux")]
    {
        let _guard = lock_e2e_tests();
        let tc = PinnedToolchain::get();
        let source = "theorem uses_native : 2 + 2 = 4 := by native_decide\n";
        let export = compile_and_export(
            tc,
            "export-native-decide",
            "NativeDecidePinned",
            source,
            &["uses_native"],
        );
        let report = run_pinned_case(
            tc,
            "pinned-native-decide",
            source.as_bytes(),
            &export,
            &["uses_native"],
            DualCheckBudgets::default(),
            DECLINED_CASE,
        );
        assert!(
            report.con_ron.stderr.contains("native_decide"),
            "expected con-ron stderr to mention native_decide, got {:?}",
            report.con_ron.stderr
        );
    }
}

#[test]
#[ignore = "requires pinned Lean toolchain"]
fn pinned_corpus_custom_axiom_declined() {
    #[cfg(not(target_os = "linux"))]
    panic!("pinned Lean toolchain tests require 64-bit Arm Linux");

    #[cfg(target_os = "linux")]
    {
        let _guard = lock_e2e_tests();
        let tc = PinnedToolchain::get();
        let source = "axiom my_custom_ax : False\ntheorem uses_custom : False := my_custom_ax\n";
        let export = compile_and_export(
            tc,
            "export-custom-axiom",
            "CustomAxiomPinned",
            source,
            &["uses_custom"],
        );
        let report = run_pinned_case(
            tc,
            "pinned-custom-axiom",
            source.as_bytes(),
            &export,
            &["uses_custom"],
            DualCheckBudgets::default(),
            DECLINED_CASE,
        );
        assert!(
            report.con_ron.stderr.contains("my_custom_ax"),
            "expected con-ron stderr to mention my_custom_ax, got {:?}",
            report.con_ron.stderr
        );
    }
}

#[test]
#[ignore = "requires pinned Lean toolchain"]
fn pinned_corpus_unfinished_sorry_declined() {
    #[cfg(not(target_os = "linux"))]
    panic!("pinned Lean toolchain tests require 64-bit Arm Linux");

    #[cfg(target_os = "linux")]
    {
        let _guard = lock_e2e_tests();
        let tc = PinnedToolchain::get();
        let source = corpus_source("unfinished");
        let export = compile_and_export(
            tc,
            "export-unfinished",
            "UnfinishedPinned",
            &source,
            &["later"],
        );
        let report = run_pinned_case(
            tc,
            "pinned-unfinished",
            source.as_bytes(),
            &export,
            &["later"],
            DualCheckBudgets::default(),
            DECLINED_CASE,
        );
        assert!(
            report.con_ron.stderr.contains("sorryAx"),
            "expected con-ron stderr to mention sorryAx, got {:?}",
            report.con_ron.stderr
        );
    }
}

#[test]
#[ignore = "requires pinned Lean toolchain"]
fn pinned_corpus_bad_proof_term_rejected() {
    #[cfg(not(target_os = "linux"))]
    panic!("pinned Lean toolchain tests require 64-bit Arm Linux");

    #[cfg(target_os = "linux")]
    {
        let _guard = lock_e2e_tests();
        let tc = PinnedToolchain::get();
        let source = "theorem bad_proof : 1 = 1 := rfl\n";
        let export = compile_and_export(
            tc,
            "export-bad-proof",
            "BadProofPinned",
            source,
            &["bad_proof"],
        );
        let mutated = mutate_thm_value_to_sort0(&export, &["bad_proof"]);
        let report = run_pinned_case(
            tc,
            "pinned-bad-proof",
            source.as_bytes(),
            &mutated,
            &["bad_proof"],
            DualCheckBudgets::default(),
            REJECTED_CASE,
        );
        assert!(
            report.con_ron.stderr.contains("type mismatch in theorem")
                && report.con_ron.stderr.contains("bad_proof"),
            "expected con-ron stderr to report theorem type mismatch for bad_proof, got {:?}",
            report.con_ron.stderr
        );
        assert!(
            report
                .leanchecker_paranoid
                .stdout
                .contains("declaration type mismatch"),
            "expected leanchecker-paranoid stdout to report declaration type mismatch, got stdout={:?} stderr={:?}",
            report.leanchecker_paranoid.stdout,
            report.leanchecker_paranoid.stderr
        );
    }
}

#[test]
#[ignore = "requires pinned Lean toolchain"]
fn pinned_corpus_tampered_quot_mk_postcheck_rejected() {
    #[cfg(not(target_os = "linux"))]
    panic!("pinned Lean toolchain tests require 64-bit Arm Linux");

    #[cfg(target_os = "linux")]
    {
        let _guard = lock_e2e_tests();
        let tc = PinnedToolchain::get();
        let (source, export) = cached_quotient_difference_shift(tc);
        let mutated = mutate_quot_mk_to_sort0(export);
        let report = run_pinned_case(
            tc,
            "pinned-tampered-quot",
            source,
            &mutated,
            &["Difference.shift"],
            DualCheckBudgets::default(),
            REJECTED_CASE,
        );
        assert!(
            report
                .con_ron
                .stderr
                .contains("quotient declaration mismatch"),
            "expected con-ron stderr to report quotient declaration mismatch, got {:?}",
            report.con_ron.stderr
        );
        assert!(
            report.leanchecker_paranoid.stdout.contains("accepts")
                && report
                    .leanchecker_paranoid
                    .stdout
                    .contains("Quotient post-check rejects"),
            "expected leanchecker-paranoid stdout to include default-kernel accepts and quotient post-check rejection before exit 1, got stdout={:?} stderr={:?}",
            report.leanchecker_paranoid.stdout,
            report.leanchecker_paranoid.stderr
        );
    }
}

#[test]
#[ignore = "requires pinned Lean toolchain"]
fn pinned_corpus_both_low_memory_oom_resource_exhausted() {
    #[cfg(not(target_os = "linux"))]
    panic!("pinned Lean toolchain tests require 64-bit Arm Linux");

    #[cfg(target_os = "linux")]
    {
        let _guard = lock_e2e_tests();
        let tc = PinnedToolchain::get();
        let (source, export) = cached_induction_total_append(tc);
        let hard_bytes = 12 * 1024 * 1024;
        let budgets = DualCheckBudgets {
            con_ron: CheckerBudget::con_ron_default().with_memory_limits(None, Some(hard_bytes)),
            leanchecker_paranoid: CheckerBudget::leanchecker_paranoid_default()
                .with_memory_limits(None, Some(hard_bytes)),
        };
        let report = run_pinned_case(
            tc,
            "pinned-both-oom",
            source,
            export,
            &["total_append"],
            budgets,
            ExpectedCase {
                con_ron: ConRonOutcome::ResourceExhausted,
                con_ron_exec: ExpectedExec::MemoryOom,
                paranoid: ParanoidOutcome::ResourceExhausted,
                paranoid_exec: ExpectedExec::MemoryOom,
                verdict: CombinedVerdict::ResourceExhausted,
                disagreement: false,
                retryable: true,
                committed: false,
            },
        );
        log_oom_summary("both-low-memory-12MiB", &report);
    }
}

#[test]
#[ignore = "requires pinned Lean toolchain"]
fn pinned_corpus_asymmetric_memory_oom_runs_second_checker() {
    #[cfg(not(target_os = "linux"))]
    panic!("pinned Lean toolchain tests require 64-bit Arm Linux");

    #[cfg(target_os = "linux")]
    {
        let _guard = lock_e2e_tests();
        let tc = PinnedToolchain::get();
        let (source, export) = cached_induction_total_append(tc);
        let cr_hard_bytes = 16 * 1024 * 1024;
        let par_default = CheckerBudget::leanchecker_paranoid_default();
        assert_eq!(
            par_default.memory_soft_bytes,
            Some(PARANOID_DEFAULT_MEMORY_SOFT_BYTES)
        );
        assert_eq!(
            par_default.memory_hard_bytes,
            Some(PARANOID_DEFAULT_MEMORY_HARD_BYTES)
        );
        let budgets = DualCheckBudgets {
            con_ron: CheckerBudget::con_ron_default().with_memory_limits(None, Some(cr_hard_bytes)),
            leanchecker_paranoid: par_default,
        };
        let report = run_pinned_case(
            tc,
            "pinned-asym-oom",
            source,
            export,
            &["total_append"],
            budgets,
            ExpectedCase {
                con_ron: ConRonOutcome::ResourceExhausted,
                con_ron_exec: ExpectedExec::MemoryOom,
                paranoid: ParanoidOutcome::Accepted,
                paranoid_exec: ExpectedExec::Exited(0),
                verdict: CombinedVerdict::ResourceExhausted,
                disagreement: false,
                retryable: true,
                committed: false,
            },
        );
        log_oom_summary("asymmetric-16MiB-default", &report);
    }
}
