#![cfg(target_os = "linux")]
#![forbid(unsafe_code)]

//! Linux host integration tests for `krino-check-runner` over `krino-job`'s
//! `HostBackend` and `JobLayer`, using deterministic fake checker binaries and
//! injected `ManualClock` deadlines.

use std::fs::{self, File};
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Mutex, MutexGuard, PoisonError};
use std::time::{Duration, Instant};

use krino_check::checker::{
    CheckerKind, CombinedVerdict, ConRonOutcome, MAX_CHECKER_BINARY_BYTES, ParanoidOutcome,
};
use krino_check::export::ExportLimits;
use krino_check::seal::{CheckedHandoff, SealBundleRequest, open_for_check, seal_export_bundle};
use krino_check::sha256::{Digest, sha256};
use krino_check_runner::{
    CheckDispatch, CheckRunOptions, CheckRunOutcome, CheckRunRequest, CheckRunnerError,
    CheckerBinaries, CheckerBinarySpec, CheckerBudget, DEFAULT_STREAM_CAP_BYTES, DualCheckBudgets,
    MAX_WORKER_RESULT_BYTES, SingleCheckOptions, SingleCheckOutcome, SingleCheckRequest,
    SingleCheckerVerdict, make_check_resolver, run_dual_check, run_dual_check_with_hook,
    run_single_checker, run_single_checker_with_hook,
};
use krino_job::{
    CancelReason, CgroupPolicy, HandoffDir, HostBackend, HostBackendConfig, HostCommandSpec,
    JobClock, JobLayer, JobPhase, ManualClock, MemoryEnforcement, REPORT_FILE_ENV, SessionPort,
    TerminalState, Versions,
};

// Serialize subprocess tests in this binary: concurrent fork()/exec() across
// threads can inherit another job's teardown pipe write end (fallback mode) or
// an open writable fd to a freshly written mock script (ETXTBSY).
static SUBPROCESS_TEST_LOCK: Mutex<()> = Mutex::new(());

fn lock_subprocess_tests() -> MutexGuard<'static, ()> {
    SUBPROCESS_TEST_LOCK
        .lock()
        .unwrap_or_else(PoisonError::into_inner)
}

const VALID_PROOF_EXPORT: &str = concat!(
    r#"{"meta":{"exporter":{"name":"lean4export","version":"3.1.0"},"#,
    r#""format":{"version":"3.1.0"},"#,
    r#""lean":{"version":"4.37.1","githash":"6be762c4573d467cf3159beda61a8e74cc269a36"}}}"#,
    "\n",
    r#"{"in":1,"str":{"pre":0,"str":"Demo"}}"#,
    "\n",
    r#"{"ie":0,"sort":0}"#,
    "\n",
    r#"{"axiom":{"name":1,"levelParams":[],"type":0,"isUnsafe":false}}"#,
    "\n",
);

fn real_worker_bin() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_krino-check-worker"))
}

fn test_handoff_dir(label: &str) -> HandoffDir {
    let root = PathBuf::from(env!("CARGO_TARGET_TMPDIR"));
    fs::create_dir_all(&root).expect("create target tmpdir");
    HandoffDir::new_in(&root, label).expect("create handoff dir")
}

fn make_sealed_handoff(root: &Path) -> CheckedHandoff {
    let bundle_dir = root.join("sealed-bundle");
    let priv_parent = root.join("priv-handoff");
    fs::create_dir_all(&priv_parent).expect("create priv parent");
    let bundle = seal_export_bundle(&SealBundleRequest {
        output_dir: &bundle_dir,
        proof_filename: "proof.ndjson",
        proof_bytes: VALID_PROOF_EXPORT.as_bytes(),
        statement: None,
        targets: &["Demo"],
        rewrite_spans: None,
        source_sha256: sha256(b"axiom Demo : Sort 0\n"),
        exporter_sha256: sha256(b"fake-exporter"),
        compile_job_id: 1,
        limits: ExportLimits::default(),
    })
    .expect("seal bundle");
    open_for_check(
        &bundle.manifest_path,
        &bundle_dir,
        &priv_parent,
        bundle.seal_digest,
        ExportLimits::default(),
    )
    .expect("open_for_check")
}

fn write_fake_checker(path: &Path, body: &str) -> CheckerBinarySpec {
    fs::write(path, body.as_bytes()).expect("write fake checker");
    fs::set_permissions(path, fs::Permissions::from_mode(0o700)).expect("chmod fake checker");
    CheckerBinarySpec::with_digest(path, sha256(body.as_bytes()))
}

fn write_wrapper_script(path: &Path, body: &str) -> PathBuf {
    fs::write(path, body.as_bytes()).expect("write wrapper");
    fs::set_permissions(path, fs::Permissions::from_mode(0o700)).expect("chmod wrapper");
    path.to_path_buf()
}

fn make_layer(
    clock: ManualClock,
) -> (
    JobLayer<HostBackend, ManualClock>,
    CheckDispatch,
    krino_job::SessionId,
) {
    let dispatch = CheckDispatch::new();
    let cfg = HostBackendConfig {
        cgroup_policy: CgroupPolicy::ForceFallbackNoCgroup,
        ..HostBackendConfig::default()
    };
    let backend = HostBackend::new(clock.fork(), cfg, make_check_resolver(&dispatch))
        .expect("create HostBackend");
    let mut layer = JobLayer::new(backend, clock);
    let session = layer.open_session().expect("open session");
    (layer, dispatch, session)
}

fn make_cgroup_layer(
    clock: ManualClock,
) -> (
    JobLayer<HostBackend, ManualClock>,
    CheckDispatch,
    krino_job::SessionId,
) {
    let dispatch = CheckDispatch::new();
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

fn make_options(root: &Path, worker_bin: PathBuf) -> CheckRunOptions {
    let staging = root.join("staging");
    fs::create_dir_all(&staging).expect("create staging parent");
    CheckRunOptions {
        worker_bin,
        budgets: DualCheckBudgets::default(),
        staging_parent: Some(staging),
    }
}

fn is_pid_alive(pid: u32) -> bool {
    let stat_path = format!("/proc/{pid}/stat");
    let Ok(text) = fs::read_to_string(stat_path) else {
        return false;
    };
    let Some(rparen) = text.rfind(')') else {
        return false;
    };
    let state = text[rparen + 1..].trim_start().chars().next();
    !matches!(state, Some('Z' | 'X'))
}

#[test]
fn fake_binaries_receive_exact_frozen_argv_and_clean_env() {
    let _guard = lock_subprocess_tests();
    let mut dir = test_handoff_dir("frozen-argv");
    let handoff = make_sealed_handoff(dir.path());
    let cr_argv_file = dir.path().join("cr.argv");
    let cr_env_file = dir.path().join("cr.env");
    let par_argv_file = dir.path().join("par.argv");
    let par_env_file = dir.path().join("par.env");

    let cr_bin = write_fake_checker(
        &dir.path().join("con-ron"),
        &format!(
            "#!/bin/sh\nfor a in \"$@\"; do printf '%s\\n' \"$a\"; done > '{}'\n/usr/bin/env > '{}'\nexit 0\n",
            cr_argv_file.display(),
            cr_env_file.display()
        ),
    );
    let par_bin = write_fake_checker(
        &dir.path().join("leanchecker-paranoid"),
        &format!(
            "#!/bin/sh\nfor a in \"$@\"; do printf '%s\\n' \"$a\"; done > '{}'\n/usr/bin/env > '{}'\nexit 0\n",
            par_argv_file.display(),
            par_env_file.display()
        ),
    );

    let (mut layer, dispatch, session) = make_layer(ManualClock::new(0));
    let mut options = make_options(dir.path(), real_worker_bin());
    options.budgets.con_ron = options.budgets.con_ron.with_parallelism(2);
    let binaries = CheckerBinaries {
        con_ron: cr_bin,
        leanchecker_paranoid: par_bin,
    };
    let req = CheckRunRequest {
        session,
        versions: Versions::new(1, 0, 0),
        handoff: &handoff,
        binaries: &binaries,
        options: &options,
    };
    let cancel = AtomicBool::new(false);
    let out = run_dual_check(&mut layer, &dispatch, &req, &cancel).expect("run_dual_check");
    let krino_check_runner::CheckRunOutcome::Synthesized(report) = out else {
        panic!("expected Synthesized, got {out:?}");
    };
    assert_eq!(report.synthesis.verdict(), CombinedVerdict::Accepted);

    let proof_str = handoff.proof_path().to_string_lossy().into_owned();
    let cr_lines: Vec<String> = fs::read_to_string(cr_argv_file)
        .expect("cr argv")
        .lines()
        .map(str::to_owned)
        .collect();
    assert_eq!(cr_lines, ["--verified", "--jobs=2", "--", &proof_str]);

    let par_lines: Vec<String> = fs::read_to_string(par_argv_file)
        .expect("par argv")
        .lines()
        .map(str::to_owned)
        .collect();
    assert_eq!(par_lines, ["--from-export", &proof_str]);

    let cr_env = fs::read_to_string(cr_env_file).expect("cr env");
    assert!(!cr_env.contains("LEAN_NUM_THREADS"));
    assert!(!cr_env.contains("LD_"));
    assert!(!cr_env.contains(REPORT_FILE_ENV));
    assert!(!cr_env.contains("PATH="));

    let par_env = fs::read_to_string(par_env_file).expect("par env");
    assert!(par_env.lines().any(|l| l == "LEAN_NUM_THREADS=1"));
    assert!(!par_env.contains("LD_"));
    assert!(!par_env.contains(REPORT_FILE_ENV));
    assert!(!par_env.contains("PATH="));

    assert!(layer.shutdown().is_empty());
    handoff.close().expect("close handoff");
    dir.cleanup().expect("cleanup");
}

#[test]
fn pre_stage_bad_binary_refused_with_zero_launches() {
    let _guard = lock_subprocess_tests();
    let mut dir = test_handoff_dir("pre-stage-bad");
    let handoff = make_sealed_handoff(dir.path());
    let marker = dir.path().join("bad.launched");
    let valid_bin = write_fake_checker(
        &dir.path().join("valid-checker"),
        &format!("#!/bin/sh\necho hit > '{}'\nexit 0\n", marker.display()),
    );
    let par_ok = write_fake_checker(&dir.path().join("par-ok"), "#!/bin/sh\nexit 0\n");

    // 1. Symlink pointing to valid binary.
    let symlink_path = dir.path().join("sym-con-ron");
    std::os::unix::fs::symlink(&valid_bin.path, &symlink_path).expect("symlink");
    // 2. Wrong digest (swapped binary).
    let wrong_digest = Digest::from_hex(&"00".repeat(32)).expect("digest");
    // 3. Missing file.
    let missing_path = dir.path().join("does-not-exist");
    // 4. Oversized sparse file (> 128 MiB).
    let oversized_path = dir.path().join("huge-bin");
    let f = File::create(&oversized_path).expect("create huge");
    f.set_len(MAX_CHECKER_BINARY_BYTES + 1).expect("set_len");
    drop(f);

    let cases = [
        (
            CheckerBinarySpec::with_digest(&symlink_path, valid_bin.expected_sha256),
            None,
            None,
        ),
        (
            CheckerBinarySpec::with_digest(&valid_bin.path, wrong_digest),
            None,
            Some("digest_mismatch"),
        ),
        (
            CheckerBinarySpec::with_digest(&missing_path, valid_bin.expected_sha256),
            None,
            None,
        ),
        (
            CheckerBinarySpec::with_digest(&oversized_path, valid_bin.expected_sha256),
            None,
            None,
        ),
        (
            CheckerBinarySpec::pinned(CheckerKind::ConRon, &missing_path),
            Some(CheckerKind::ConRon.pinned_revision()),
            None,
        ),
        (
            CheckerBinarySpec::pinned(CheckerKind::ConRon, &valid_bin.path),
            Some(CheckerKind::ConRon.pinned_revision()),
            Some("digest_mismatch"),
        ),
    ];

    for (bad_cr, expected_pinned_rev, expected_note) in cases {
        let (mut layer, dispatch, session) = make_layer(ManualClock::new(0));
        let options = make_options(dir.path(), real_worker_bin());
        let binaries = CheckerBinaries {
            con_ron: bad_cr,
            leanchecker_paranoid: par_ok.clone(),
        };
        let req = CheckRunRequest {
            session,
            versions: Versions::new(1, 0, 0),
            handoff: &handoff,
            binaries: &binaries,
            options: &options,
        };
        let cancel = AtomicBool::new(false);
        let out = run_dual_check(&mut layer, &dispatch, &req, &cancel).expect("run");
        let CheckRunOutcome::Synthesized(report) = out else {
            panic!("expected Synthesized, got {out:?}");
        };
        assert_eq!(report.synthesis.con_ron(), ConRonOutcome::Error);
        assert_eq!(
            report.synthesis.leanchecker_paranoid(),
            ParanoidOutcome::Accepted
        );
        assert_eq!(report.synthesis.verdict(), CombinedVerdict::Error);
        assert!(!report.conclusion_committed);
        assert!(report.con_ron.job_id.is_none());
        assert!(!report.con_ron.checker_launched);
        assert!(report.leanchecker_paranoid.checker_launched);
        assert_eq!(report.con_ron.pinned_revision, expected_pinned_rev);
        assert!(report.con_ron.verified_binary_sha256.is_none());
        if let Some(substr) = expected_note {
            assert!(
                report
                    .con_ron
                    .diagnostic_notes
                    .iter()
                    .any(|n| n.contains(substr)),
                "expected diagnostic note containing {substr:?}, got {:?}",
                report.con_ron.diagnostic_notes
            );
        }
        assert!(layer.committed_conclusions().is_empty());
        assert!(layer.shutdown().is_empty());
    }

    // Pinned `leanchecker-paranoid` pointing at an existing executable with a
    // non-matching digest must also refuse pre-stage with zero launches.
    {
        let (mut layer, dispatch, session) = make_layer(ManualClock::new(0));
        let options = make_options(dir.path(), real_worker_bin());
        let binaries = CheckerBinaries {
            con_ron: par_ok,
            leanchecker_paranoid: CheckerBinarySpec::pinned(
                CheckerKind::LeanCheckerParanoid,
                &valid_bin.path,
            ),
        };
        let req = CheckRunRequest {
            session,
            versions: Versions::new(1, 0, 0),
            handoff: &handoff,
            binaries: &binaries,
            options: &options,
        };
        let out = run_dual_check(&mut layer, &dispatch, &req, &AtomicBool::new(false))
            .expect("pinned paranoid mismatch run");
        let CheckRunOutcome::Synthesized(report) = out else {
            panic!("expected Synthesized, got {out:?}");
        };
        assert_eq!(report.synthesis.con_ron(), ConRonOutcome::Accepted);
        assert_eq!(
            report.synthesis.leanchecker_paranoid(),
            ParanoidOutcome::Error
        );
        assert_eq!(report.synthesis.verdict(), CombinedVerdict::Error);
        assert!(!report.conclusion_committed);
        assert!(report.leanchecker_paranoid.job_id.is_none());
        assert!(report.con_ron.checker_launched);
        assert!(!report.leanchecker_paranoid.checker_launched);
        assert_eq!(
            report.leanchecker_paranoid.pinned_revision,
            Some(CheckerKind::LeanCheckerParanoid.pinned_revision())
        );
        assert!(report.leanchecker_paranoid.verified_binary_sha256.is_none());
        assert!(
            report
                .leanchecker_paranoid
                .diagnostic_notes
                .iter()
                .any(|n| n.contains("digest_mismatch")),
            "expected digest_mismatch diagnostic note, got {:?}",
            report.leanchecker_paranoid.diagnostic_notes
        );
        assert!(layer.committed_conclusions().is_empty());
        assert!(layer.shutdown().is_empty());
    }
    assert!(!marker.exists(), "bad binary must never be launched");

    handoff.close().expect("close handoff");
    dir.cleanup().expect("cleanup");
}

#[test]
fn post_stage_pre_exec_swap_aborts_with_zero_launches_and_classifies_error() {
    let _guard = lock_subprocess_tests();
    let mut dir = test_handoff_dir("post-stage-swap");
    let handoff = make_sealed_handoff(dir.path());
    let marker = dir.path().join("trojan.launched");
    let cr_orig = write_fake_checker(&dir.path().join("cr-orig"), "#!/bin/sh\nexit 0\n");
    let par_orig = write_fake_checker(&dir.path().join("par-orig"), "#!/bin/sh\nexit 0\n");
    let trojan = write_fake_checker(
        &dir.path().join("trojan"),
        &format!("#!/bin/sh\necho boom > '{}'\nexit 0\n", marker.display()),
    );

    // Wrapper swaps --staged-binary for con-ron after outside-cgroup staging
    // and right before exec'ing the real krino-check-worker.
    let wrapper = write_wrapper_script(
        &dir.path().join("swap-worker.sh"),
        &format!(
            "#!/bin/sh\n\
             checker=''\nstaged=''\nprev=''\n\
             for a in \"$@\"; do\n\
               if [ \"$prev\" = '--checker' ]; then checker=\"$a\"; fi\n\
               if [ \"$prev\" = '--staged-binary' ]; then staged=\"$a\"; fi\n\
               prev=\"$a\"\n\
             done\n\
             if [ \"$checker\" = 'con-ron' ] && [ -n \"$staged\" ]; then\n\
               /bin/rm -f \"$staged\" && /bin/cp '{}' \"$staged\" && /bin/chmod 0500 \"$staged\"\n\
             fi\n\
             exec '{}' \"$@\"\n",
            trojan.path.display(),
            real_worker_bin().display()
        ),
    );

    let (mut layer, dispatch, session) = make_layer(ManualClock::new(0));
    let options = make_options(dir.path(), wrapper);
    let binaries = CheckerBinaries {
        con_ron: cr_orig,
        leanchecker_paranoid: par_orig,
    };
    let req = CheckRunRequest {
        session,
        versions: Versions::new(1, 0, 0),
        handoff: &handoff,
        binaries: &binaries,
        options: &options,
    };
    let out = run_dual_check(&mut layer, &dispatch, &req, &AtomicBool::new(false)).expect("run");
    let krino_check_runner::CheckRunOutcome::Synthesized(report) = out else {
        panic!("expected Synthesized, got {out:?}");
    };
    assert!(!marker.exists(), "swapped staged binary must never launch");
    assert!(!report.con_ron.checker_launched);
    assert!(report.leanchecker_paranoid.checker_launched);
    assert_eq!(report.synthesis.con_ron(), ConRonOutcome::Error);
    assert_eq!(
        report.synthesis.leanchecker_paranoid(),
        ParanoidOutcome::Accepted
    );
    assert_eq!(report.synthesis.verdict(), CombinedVerdict::Error);
    assert!(!report.conclusion_committed);
    assert!(report.con_ron.pinned_revision.is_none());
    assert!(
        report.con_ron.verified_binary_sha256.is_none(),
        "pre-exec swap failure must not claim verified_binary_sha256"
    );
    assert_eq!(
        report.leanchecker_paranoid.verified_binary_sha256,
        Some(binaries.leanchecker_paranoid.expected_sha256)
    );
    assert!(layer.committed_conclusions().is_empty());
    assert!(
        report
            .con_ron
            .diagnostic_notes
            .iter()
            .any(|n| n.contains("pre-exec binary verification failed"))
    );

    assert!(layer.shutdown().is_empty());
    handoff.close().expect("close handoff");
    dir.cleanup().expect("cleanup");
}

#[test]
fn con_ron_exit_zero_with_zero_declarations_rejected_as_error() {
    let _guard = lock_subprocess_tests();
    let mut dir = test_handoff_dir("zero-decl");
    let handoff = make_sealed_handoff(dir.path());
    let cr_zero = write_fake_checker(
        &dir.path().join("cr-zero"),
        "#!/bin/sh\necho 'con-ron: accepted 0 declarations in 0.01ms'\nexit 0\n",
    );
    let par_ok = write_fake_checker(&dir.path().join("par-ok"), "#!/bin/sh\nexit 0\n");

    let (mut layer, dispatch, session) = make_layer(ManualClock::new(0));
    let options = make_options(dir.path(), real_worker_bin());
    let binaries = CheckerBinaries {
        con_ron: cr_zero,
        leanchecker_paranoid: par_ok,
    };
    let req = CheckRunRequest {
        session,
        versions: Versions::new(1, 0, 0),
        handoff: &handoff,
        binaries: &binaries,
        options: &options,
    };
    let out = run_dual_check(&mut layer, &dispatch, &req, &AtomicBool::new(false)).expect("run");
    let krino_check_runner::CheckRunOutcome::Synthesized(report) = out else {
        panic!("expected Synthesized, got {out:?}");
    };
    assert_eq!(report.synthesis.con_ron(), ConRonOutcome::Error);
    assert!(report.con_ron.zero_declarations);
    assert_eq!(
        report.synthesis.leanchecker_paranoid(),
        ParanoidOutcome::Accepted
    );
    assert_eq!(report.synthesis.verdict(), CombinedVerdict::Error);
    assert!(!report.conclusion_committed);
    assert!(layer.committed_conclusions().is_empty());

    assert!(layer.shutdown().is_empty());
    handoff.close().expect("close handoff");
    dir.cleanup().expect("cleanup");
}

#[test]
fn paranoid_exit_one_with_accepts_stdout_classified_as_not_accepted() {
    let _guard = lock_subprocess_tests();
    let mut dir = test_handoff_dir("paranoid-exit1");
    let handoff = make_sealed_handoff(dir.path());
    let cr_ok = write_fake_checker(&dir.path().join("cr-ok"), "#!/bin/sh\nexit 0\n");
    let par_rej = write_fake_checker(
        &dir.path().join("par-rej"),
        "#!/bin/sh\necho 'Lean default kernel accepts the solution'\necho 'Quotient post-check rejects' >&2\nexit 1\n",
    );

    let (mut layer, dispatch, session) = make_layer(ManualClock::new(0));
    let options = make_options(dir.path(), real_worker_bin());
    let binaries = CheckerBinaries {
        con_ron: cr_ok,
        leanchecker_paranoid: par_rej,
    };
    let req = CheckRunRequest {
        session,
        versions: Versions::new(1, 0, 0),
        handoff: &handoff,
        binaries: &binaries,
        options: &options,
    };
    let out = run_dual_check(&mut layer, &dispatch, &req, &AtomicBool::new(false)).expect("run");
    let krino_check_runner::CheckRunOutcome::Synthesized(report) = out else {
        panic!("expected Synthesized, got {out:?}");
    };
    assert_eq!(report.synthesis.con_ron(), ConRonOutcome::Accepted);
    assert_eq!(
        report.synthesis.leanchecker_paranoid(),
        ParanoidOutcome::NotAccepted
    );
    assert_eq!(report.synthesis.verdict(), CombinedVerdict::NotAccepted);
    assert!(report.synthesis.checker_disagreement());
    assert!(!report.conclusion_committed);
    assert!(layer.committed_conclusions().is_empty());

    assert!(layer.shutdown().is_empty());
    handoff.close().expect("close handoff");
    dir.cleanup().expect("cleanup");
}

#[test]
fn oversized_stdout_and_stderr_drain_to_eof_without_deadlock_and_flag_truncation() {
    let _guard = lock_subprocess_tests();
    let mut dir = test_handoff_dir("oversized-streams");
    let handoff = make_sealed_handoff(dir.path());
    let flood_both = "#!/bin/sh\n\
         line='0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcde'\n\
         i=0\nwhile [ \"$i\" -lt 1200 ]; do\n\
           printf '%s\\n' \"$line\"\n\
           printf '%s\\n' \"$line\" >&2\n\
           i=$((i + 1))\n\
         done\nexit 0\n";
    let flood_stderr_only = "#!/bin/sh\n\
         line='0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcde'\n\
         printf 'con-ron: accepted 1 declarations in 1ms\\n'\n\
         i=0\nwhile [ \"$i\" -lt 1200 ]; do\n\
           printf '%s\\n' \"$line\" >&2\n\
           i=$((i + 1))\n\
         done\nexit 0\n";
    let cr_flood = write_fake_checker(&dir.path().join("cr-flood"), flood_both);
    let par_flood = write_fake_checker(&dir.path().join("par-flood"), flood_both);
    let cr_stderr_only = write_fake_checker(&dir.path().join("cr-stderr-only"), flood_stderr_only);

    // 1. Oversized stdout + stderr on both checkers drains to EOF without deadlock;
    //    con-ron fails closed as Error because truncated stdout cannot confirm absence
    //    of zero-declaration output, while leanchecker-paranoid remains Accepted.
    {
        let (mut layer, dispatch, session) = make_layer(ManualClock::new(0));
        let options = make_options(dir.path(), real_worker_bin());
        let binaries = CheckerBinaries {
            con_ron: cr_flood,
            leanchecker_paranoid: par_flood.clone(),
        };
        let req = CheckRunRequest {
            session,
            versions: Versions::new(1, 0, 0),
            handoff: &handoff,
            binaries: &binaries,
            options: &options,
        };
        let out =
            run_dual_check(&mut layer, &dispatch, &req, &AtomicBool::new(false)).expect("run");
        let CheckRunOutcome::Synthesized(report) = out else {
            panic!("expected Synthesized, got {out:?}");
        };
        assert_eq!(report.synthesis.con_ron(), ConRonOutcome::Error);
        assert_eq!(
            report.synthesis.leanchecker_paranoid(),
            ParanoidOutcome::Accepted
        );
        assert_eq!(report.synthesis.verdict(), CombinedVerdict::Error);
        assert!(!report.conclusion_committed);
        assert!(layer.committed_conclusions().is_empty());
        assert!(
            report
                .con_ron
                .diagnostic_notes
                .iter()
                .any(|n| n.contains("truncated"))
        );
        for rec in [&report.con_ron, &report.leanchecker_paranoid] {
            assert!(rec.stdout_truncated);
            assert!(rec.stderr_truncated);
            assert_eq!(rec.stdout.len(), DEFAULT_STREAM_CAP_BYTES);
            assert_eq!(rec.stderr.len(), DEFAULT_STREAM_CAP_BYTES);
        }
        assert!(layer.shutdown().is_empty());
    }

    // 2. Oversized stderr alone on con-ron with non-truncated stdout still accepts cleanly.
    {
        let (mut layer, dispatch, session) = make_layer(ManualClock::new(0));
        let options = make_options(dir.path(), real_worker_bin());
        let binaries = CheckerBinaries {
            con_ron: cr_stderr_only,
            leanchecker_paranoid: par_flood,
        };
        let req = CheckRunRequest {
            session,
            versions: Versions::new(1, 0, 0),
            handoff: &handoff,
            binaries: &binaries,
            options: &options,
        };
        let out = run_dual_check(&mut layer, &dispatch, &req, &AtomicBool::new(false))
            .expect("stderr-only run");
        let CheckRunOutcome::Synthesized(report) = out else {
            panic!("expected Synthesized, got {out:?}");
        };
        assert_eq!(report.synthesis.con_ron(), ConRonOutcome::Accepted);
        assert_eq!(
            report.synthesis.leanchecker_paranoid(),
            ParanoidOutcome::Accepted
        );
        assert_eq!(report.synthesis.verdict(), CombinedVerdict::Accepted);
        assert!(report.conclusion_committed);
        assert!(!report.con_ron.stdout_truncated);
        assert!(report.con_ron.stderr_truncated);
        assert_eq!(report.con_ron.stderr.len(), DEFAULT_STREAM_CAP_BYTES);
        assert!(layer.shutdown().is_empty());
    }

    handoff.close().expect("close handoff");
    dir.cleanup().expect("cleanup");
}

#[test]
fn con_ron_exit_zero_with_truncated_stdout_fails_closed_as_error() {
    let _guard = lock_subprocess_tests();
    let mut dir = test_handoff_dir("con-ron-trunc-stdout");
    let handoff = make_sealed_handoff(dir.path());
    let cr_zero = write_fake_checker(
        &dir.path().join("cr-zero"),
        "#!/bin/sh\necho 'con-ron: accepted 0 declarations in 1ms'\nexit 0\n",
    );
    let par_ok = write_fake_checker(&dir.path().join("par-ok"), "#!/bin/sh\nexit 0\n");

    for stdout_cap in [0usize, 8] {
        let (mut layer, dispatch, session) = make_layer(ManualClock::new(0));
        let mut options = make_options(dir.path(), real_worker_bin());
        options.budgets.con_ron = options.budgets.con_ron.with_stream_caps(stdout_cap, 64);
        let binaries = CheckerBinaries {
            con_ron: cr_zero.clone(),
            leanchecker_paranoid: par_ok.clone(),
        };
        let req = CheckRunRequest {
            session,
            versions: Versions::new(1, 0, 0),
            handoff: &handoff,
            binaries: &binaries,
            options: &options,
        };
        let out =
            run_dual_check(&mut layer, &dispatch, &req, &AtomicBool::new(false)).expect("run");
        let CheckRunOutcome::Synthesized(report) = out else {
            panic!("cap={stdout_cap}: expected Synthesized, got {out:?}");
        };
        assert!(report.con_ron.stdout_truncated);
        assert_eq!(report.synthesis.con_ron(), ConRonOutcome::Error);
        assert_eq!(
            report.synthesis.leanchecker_paranoid(),
            ParanoidOutcome::Accepted
        );
        assert_eq!(report.synthesis.verdict(), CombinedVerdict::Error);
        assert!(!report.conclusion_committed);
        assert!(layer.committed_conclusions().is_empty());
        assert!(layer.shutdown().is_empty());
    }

    handoff.close().expect("close handoff");
    dir.cleanup().expect("cleanup");
}

#[test]
fn serial_non_overlap_across_accept_reject_decline_error_oom_and_bad_result() {
    let _guard = lock_subprocess_tests();
    let mut dir = test_handoff_dir("serial-non-overlap");
    let handoff = make_sealed_handoff(dir.path());

    // Helper generating a fake checker that atomically acquires an exclusive
    // lock directory via `mkdir` (failing with exit 99 on any overlap) and
    // appends ordered start/end markers to a shared witness log.
    let make_witness = |name: &str, path: &Path, lock_dir: &Path, log: &Path, exit_code: i32| {
        let body = format!(
            "#!/bin/sh\n\
             if ! /bin/mkdir '{}' 2>/dev/null; then\n\
               echo 'OVERLAP_DETECTED' >> '{}'\n\
               exit 99\n\
             fi\n\
             echo 'START:{name}' >> '{}'\n\
             /bin/sleep 0.05\n\
             echo 'END:{name}' >> '{}'\n\
             /bin/rmdir '{}'\n\
             exit {exit_code}\n",
            lock_dir.display(),
            log.display(),
            log.display(),
            log.display(),
            lock_dir.display(),
        );
        write_fake_checker(path, &body)
    };

    // Branches: Accept(0), Reject(1), Decline(2), Error(3).
    for (tag, cr_exit, expected_cr, expected_verdict) in [
        (
            "accept",
            0,
            ConRonOutcome::Accepted,
            CombinedVerdict::Accepted,
        ),
        (
            "reject",
            1,
            ConRonOutcome::Rejected,
            CombinedVerdict::Rejected,
        ),
        (
            "decline",
            2,
            ConRonOutcome::Declined,
            CombinedVerdict::Declined,
        ),
        ("error", 3, ConRonOutcome::Error, CombinedVerdict::Error),
    ] {
        let lock_dir = dir.path().join(format!("lock-{tag}"));
        let log = dir.path().join(format!("log-{tag}.txt"));
        let cr = make_witness(
            "con-ron",
            &dir.path().join(format!("cr-{tag}")),
            &lock_dir,
            &log,
            cr_exit,
        );
        let par = make_witness(
            "paranoid",
            &dir.path().join(format!("par-{tag}")),
            &lock_dir,
            &log,
            0,
        );
        let (mut layer, dispatch, session) = make_layer(ManualClock::new(0));
        let options = make_options(dir.path(), real_worker_bin());
        let binaries = CheckerBinaries {
            con_ron: cr,
            leanchecker_paranoid: par,
        };
        let req = CheckRunRequest {
            session,
            versions: Versions::new(1, 0, 0),
            handoff: &handoff,
            binaries: &binaries,
            options: &options,
        };
        let out =
            run_dual_check(&mut layer, &dispatch, &req, &AtomicBool::new(false)).expect("run");
        let krino_check_runner::CheckRunOutcome::Synthesized(report) = out else {
            panic!("{tag}: expected Synthesized, got {out:?}");
        };
        assert_eq!(report.synthesis.con_ron(), expected_cr);
        assert_eq!(
            report.synthesis.leanchecker_paranoid(),
            ParanoidOutcome::Accepted
        );
        assert_eq!(report.synthesis.verdict(), expected_verdict);
        let lines: Vec<String> = fs::read_to_string(log)
            .expect("read log")
            .lines()
            .map(str::to_owned)
            .collect();
        assert_eq!(
            lines,
            [
                "START:con-ron",
                "END:con-ron",
                "START:paranoid",
                "END:paranoid"
            ],
            "branch {tag} violated serial non-overlap"
        );
        assert!(layer.shutdown().is_empty());
    }

    // Branch: ResourceExhausted (timeout via ManualClock on con-ron) still runs paranoid serially.
    {
        let lock_dir = dir.path().join("lock-re");
        let log = dir.path().join("log-re.txt");
        let pid_file = dir.path().join("cr-re.pid");
        let cr_re = write_fake_checker(
            &dir.path().join("cr-re"),
            &format!(
                "#!/bin/sh\n\
                 /bin/mkdir '{}' || exit 99\n\
                 echo 'START:con-ron' >> '{}'\n\
                 echo $$ > '{}.tmp' && /bin/mv '{}.tmp' '{}'\n\
                 /bin/sleep 60\n",
                lock_dir.display(),
                log.display(),
                pid_file.display(),
                pid_file.display(),
                pid_file.display()
            ),
        );
        let par_re = write_fake_checker(
            &dir.path().join("par-re"),
            &format!(
                "#!/bin/sh\n\
                 if [ -f '{}' ]; then\n\
                   pid=$(/bin/cat '{}')\n\
                   if [ -n \"$pid\" ] && kill -0 \"$pid\" 2>/dev/null && [ -r \"/proc/$pid/stat\" ]; then\n\
                     stat_line=$(/bin/cat \"/proc/$pid/stat\" 2>/dev/null || true)\n\
                     rest=\"${{stat_line##*) }}\"\n\
                     state=\"${{rest%% *}}\"\n\
                     if [ -n \"$state\" ] && [ \"$state\" != 'Z' ] && [ \"$state\" != 'X' ]; then\n\
                       echo 'OVERLAP_DETECTED' >> '{}'\n\
                       exit 99\n\
                     fi\n\
                   fi\n\
                 fi\n\
                 echo 'START:paranoid' >> '{}'\n\
                 /bin/sleep 0.05\n\
                 echo 'END:paranoid' >> '{}'\n\
                 exit 0\n",
                pid_file.display(),
                pid_file.display(),
                log.display(),
                log.display(),
                log.display()
            ),
        );
        let clock = ManualClock::new(0);
        let (mut layer, dispatch, session) = make_layer(clock.clone());
        let mut options = make_options(dir.path(), real_worker_bin());
        options.budgets.con_ron = options
            .budgets
            .con_ron
            .with_time_limit_ns(Some(1_000))
            .with_grace_period_ns(500);
        let binaries = CheckerBinaries {
            con_ron: cr_re,
            leanchecker_paranoid: par_re,
        };
        let req = CheckRunRequest {
            session,
            versions: Versions::new(1, 0, 0),
            handoff: &handoff,
            binaries: &binaries,
            options: &options,
        };
        let poll_started = Instant::now();
        let mut timed_out = false;
        let mut grace_fired = false;
        let out = run_dual_check_with_hook(
            &mut layer,
            &dispatch,
            &req,
            &AtomicBool::new(false),
            |l, checker, job_id| {
                assert!(
                    poll_started.elapsed() < Duration::from_secs(30),
                    "timeout serial_non_overlap poll exceeded 30s"
                );
                if checker != CheckerKind::ConRon {
                    return;
                }
                if !timed_out && pid_file.is_file() {
                    clock.advance_ns(1_000);
                    timed_out = true;
                } else if timed_out
                    && !grace_fired
                    && matches!(l.machine().phase(job_id), Some(JobPhase::Stopping { .. }))
                {
                    clock.advance_ns(500);
                    grace_fired = true;
                }
            },
        )
        .expect("run re");
        let krino_check_runner::CheckRunOutcome::Synthesized(report) = out else {
            panic!("expected Synthesized, got {out:?}");
        };
        assert_eq!(report.synthesis.con_ron(), ConRonOutcome::ResourceExhausted);
        assert_eq!(
            report.synthesis.leanchecker_paranoid(),
            ParanoidOutcome::Accepted
        );
        assert_eq!(
            report.synthesis.verdict(),
            CombinedVerdict::ResourceExhausted
        );
        assert!(report.synthesis.retryable_with_larger_budget());
        let lines: Vec<String> = fs::read_to_string(log)
            .expect("log re")
            .lines()
            .map(str::to_owned)
            .collect();
        assert_eq!(lines, ["START:con-ron", "START:paranoid", "END:paranoid"]);
        assert!(layer.shutdown().is_empty());
    }

    // Branch: first child succeeds with missing result file; cancels P and runs paranoid serially.
    {
        let lock_dir = dir.path().join("lock-bad-first");
        let log = dir.path().join("log-bad-first.txt");
        let cr_bad = make_witness(
            "con-ron",
            &dir.path().join("cr-bad-first"),
            &lock_dir,
            &log,
            0,
        );
        let par_bad = make_witness(
            "paranoid",
            &dir.path().join("par-bad-first"),
            &lock_dir,
            &log,
            0,
        );
        let wrapper = write_wrapper_script(
            &dir.path().join("bad-first-serial-worker.sh"),
            &format!(
                "#!/bin/sh\n\
                 checker=''\nproof_sha=''\nprev=''\n\
                 for a in \"$@\"; do\n\
                   if [ \"$prev\" = '--checker' ]; then checker=\"$a\"; fi\n\
                   if [ \"$prev\" = '--proof-sha256' ]; then proof_sha=\"$a\"; fi\n\
                   prev=\"$a\"\n\
                 done\n\
                 if [ \"$checker\" = 'con-ron' ]; then\n\
                   /bin/mkdir '{}' || exit 99\n\
                   echo 'START:con-ron' >> '{}'\n\
                   /bin/sleep 0.05\n\
                   echo 'END:con-ron' >> '{}'\n\
                   /bin/rmdir '{}'\n\
                   printf 'final check_accepted digest=%s\\n' \"$proof_sha\" > \"$KRINO_REPORT_FILE\"\n\
                   exit 0\n\
                 fi\n\
                 exec '{}' \"$@\"\n",
                lock_dir.display(),
                log.display(),
                log.display(),
                lock_dir.display(),
                real_worker_bin().display()
            ),
        );
        let (mut layer, dispatch, session) = make_layer(ManualClock::new(0));
        let options = make_options(dir.path(), wrapper);
        let binaries = CheckerBinaries {
            con_ron: cr_bad,
            leanchecker_paranoid: par_bad,
        };
        let req = CheckRunRequest {
            session,
            versions: Versions::new(1, 0, 0),
            handoff: &handoff,
            binaries: &binaries,
            options: &options,
        };
        let out = run_dual_check(&mut layer, &dispatch, &req, &AtomicBool::new(false))
            .expect("bad-first");
        let CheckRunOutcome::Synthesized(report) = out else {
            panic!("expected Synthesized, got {out:?}");
        };
        assert_eq!(report.synthesis.con_ron(), ConRonOutcome::Error);
        assert_eq!(
            report.synthesis.leanchecker_paranoid(),
            ParanoidOutcome::Accepted
        );
        assert_eq!(report.synthesis.verdict(), CombinedVerdict::Error);
        let lines: Vec<String> = fs::read_to_string(log)
            .expect("log bad-first")
            .lines()
            .map(str::to_owned)
            .collect();
        assert_eq!(
            lines,
            [
                "START:con-ron",
                "END:con-ron",
                "START:paranoid",
                "END:paranoid"
            ]
        );
        assert!(layer.shutdown().is_empty());
    }

    handoff.close().expect("close handoff");
    dir.cleanup().expect("cleanup");
}

#[test]
fn dual_accept_commits_parent_once_and_checks_commit_gate() {
    let _guard = lock_subprocess_tests();
    let mut dir = test_handoff_dir("dual-accept");
    let handoff = make_sealed_handoff(dir.path());
    let cr_ok = write_fake_checker(&dir.path().join("cr-ok"), "#!/bin/sh\nexit 0\n");
    let par_ok = write_fake_checker(&dir.path().join("par-ok"), "#!/bin/sh\nexit 0\n");

    let (mut layer, dispatch, session) = make_layer(ManualClock::new(0));
    let options = make_options(dir.path(), real_worker_bin());
    let binaries = CheckerBinaries {
        con_ron: cr_ok,
        leanchecker_paranoid: par_ok,
    };
    let req = CheckRunRequest {
        session,
        versions: Versions::new(1, 0, 0),
        handoff: &handoff,
        binaries: &binaries,
        options: &options,
    };
    let out = run_dual_check(&mut layer, &dispatch, &req, &AtomicBool::new(false)).expect("run");
    let krino_check_runner::CheckRunOutcome::Synthesized(report) = out else {
        panic!("expected Synthesized, got {out:?}");
    };
    assert_eq!(report.synthesis.verdict(), CombinedVerdict::Accepted);
    assert!(report.synthesis.is_accepted());
    assert!(report.conclusion_committed);
    assert!(report.parent_terminal.is_check_committed());
    assert_eq!(layer.committed_conclusions(), &[report.parent_job_id]);
    assert!(report.con_ron.pinned_revision.is_none());
    assert!(report.leanchecker_paranoid.pinned_revision.is_none());
    assert!(report.con_ron.checker_launched);
    assert!(report.leanchecker_paranoid.checker_launched);
    assert_eq!(
        report.con_ron.verified_binary_sha256,
        Some(binaries.con_ron.expected_sha256)
    );
    assert_eq!(
        report.leanchecker_paranoid.verified_binary_sha256,
        Some(binaries.leanchecker_paranoid.expected_sha256)
    );
    assert!(report.con_ron.cleanup_errors.is_empty());
    assert!(report.leanchecker_paranoid.cleanup_errors.is_empty());

    assert!(layer.shutdown().is_empty());
    handoff.close().expect("close handoff");
    dir.cleanup().expect("cleanup");
}

#[test]
fn first_child_succeeded_with_bad_result_cancels_parent_and_runs_paranoid_standalone() {
    let _guard = lock_subprocess_tests();
    let mut dir = test_handoff_dir("bad-first-result");
    let handoff = make_sealed_handoff(dir.path());
    let par_count = dir.path().join("par.count");
    let cr_ok = write_fake_checker(&dir.path().join("cr-ok"), "#!/bin/sh\nexit 0\n");
    let par_ok = write_fake_checker(
        &dir.path().join("par-ok"),
        &format!("#!/bin/sh\necho 1 >> '{}'\nexit 0\n", par_count.display()),
    );

    // Case 1: Child 1 reports check_accepted & exit 0, but omits or corrupts result.json.
    for (label, mode) in [("missing", "omit"), ("malformed", "corrupt")] {
        let _ = fs::remove_file(&par_count);
        let wrapper = write_wrapper_script(
            &dir.path().join(format!("bad-c1-{label}.sh")),
            &format!(
                "#!/bin/sh\n\
                 checker=''\nproof_sha=''\nres_file=''\nprev=''\n\
                 for a in \"$@\"; do\n\
                   if [ \"$prev\" = '--checker' ]; then checker=\"$a\"; fi\n\
                   if [ \"$prev\" = '--proof-sha256' ]; then proof_sha=\"$a\"; fi\n\
                   if [ \"$prev\" = '--result-file' ]; then res_file=\"$a\"; fi\n\
                   prev=\"$a\"\n\
                 done\n\
                 if [ \"$checker\" = 'con-ron' ]; then\n\
                   if [ '{mode}' = 'corrupt' ]; then echo '{{broken' > \"$res_file\"; fi\n\
                   printf 'final check_accepted digest=%s\\n' \"$proof_sha\" > \"$KRINO_REPORT_FILE\"\n\
                   exit 0\n\
                 fi\n\
                 exec '{}' \"$@\"\n",
                real_worker_bin().display()
            ),
        );
        let (mut layer, dispatch, session) = make_layer(ManualClock::new(0));
        let options = make_options(dir.path(), wrapper);
        let binaries = CheckerBinaries {
            con_ron: cr_ok.clone(),
            leanchecker_paranoid: par_ok.clone(),
        };
        let req = CheckRunRequest {
            session,
            versions: Versions::new(1, 0, 0),
            handoff: &handoff,
            binaries: &binaries,
            options: &options,
        };
        let mut parent_id = None;
        let mut paranoid_polls = 0usize;
        let out = run_dual_check_with_hook(
            &mut layer,
            &dispatch,
            &req,
            &AtomicBool::new(false),
            |l, checker, jid| match checker {
                CheckerKind::ConRon => {
                    parent_id = parent_id.or_else(|| l.machine().parent(jid));
                }
                CheckerKind::LeanCheckerParanoid => {
                    let pid = parent_id.expect("parent id captured during child 1");
                    assert!(
                        matches!(
                            l.terminal(pid),
                            Some(TerminalState::Cancelled(d))
                                if d.reason == CancelReason::SessionClosed
                        ),
                        "{label}: parent {pid} must be Cancelled(SessionClosed) while paranoid runs, got {:?}",
                        l.terminal(pid)
                    );
                    paranoid_polls += 1;
                }
            },
        )
        .expect("run");
        let CheckRunOutcome::Synthesized(report) = out else {
            panic!("{label}: expected Synthesized, got {out:?}");
        };
        assert!(paranoid_polls > 0, "{label}: paranoid must be polled");
        assert_eq!(parent_id, Some(report.parent_job_id));
        assert_eq!(report.synthesis.con_ron(), ConRonOutcome::Error);
        assert_eq!(
            report.synthesis.leanchecker_paranoid(),
            ParanoidOutcome::Accepted
        );
        assert_eq!(report.synthesis.verdict(), CombinedVerdict::Error);
        assert!(!report.conclusion_committed);
        assert!(layer.committed_conclusions().is_empty());
        assert!(matches!(
            report.parent_terminal,
            TerminalState::Cancelled(d) if d.reason == CancelReason::SessionClosed
        ));
        let launches = fs::read_to_string(&par_count).expect("par count");
        assert_eq!(launches.lines().count(), 1, "paranoid must launch once");
        assert!(layer.shutdown().is_empty());
    }

    // Case 2: Child 1 succeeds validly, child 2 reports check_accepted with corrupted result file -> P cancelled.
    let wrapper_c2 = write_wrapper_script(
        &dir.path().join("bad-c2.sh"),
        &format!(
            "#!/bin/sh\n\
             checker=''\nproof_sha=''\nres_file=''\nprev=''\n\
             for a in \"$@\"; do\n\
               if [ \"$prev\" = '--checker' ]; then checker=\"$a\"; fi\n\
               if [ \"$prev\" = '--proof-sha256' ]; then proof_sha=\"$a\"; fi\n\
               if [ \"$prev\" = '--result-file' ]; then res_file=\"$a\"; fi\n\
               prev=\"$a\"\n\
             done\n\
             if [ \"$checker\" = 'leanchecker-paranoid' ]; then\n\
               echo '{{broken' > \"$res_file\"\n\
               printf 'final check_accepted digest=%s\\n' \"$proof_sha\" > \"$KRINO_REPORT_FILE\"\n\
               exit 0\n\
             fi\n\
             exec '{}' \"$@\"\n",
            real_worker_bin().display()
        ),
    );
    let (mut layer, dispatch, session) = make_layer(ManualClock::new(0));
    let options = make_options(dir.path(), wrapper_c2);
    let binaries = CheckerBinaries {
        con_ron: cr_ok,
        leanchecker_paranoid: par_ok,
    };
    let req = CheckRunRequest {
        session,
        versions: Versions::new(1, 0, 0),
        handoff: &handoff,
        binaries: &binaries,
        options: &options,
    };
    let out = run_dual_check(&mut layer, &dispatch, &req, &AtomicBool::new(false)).expect("c2");
    let krino_check_runner::CheckRunOutcome::Synthesized(report) = out else {
        panic!("expected Synthesized, got {out:?}");
    };
    assert_eq!(report.synthesis.con_ron(), ConRonOutcome::Accepted);
    assert_eq!(
        report.synthesis.leanchecker_paranoid(),
        ParanoidOutcome::Error
    );
    assert_eq!(report.synthesis.verdict(), CombinedVerdict::Error);
    assert!(!report.conclusion_committed);
    assert!(layer.committed_conclusions().is_empty());
    assert!(matches!(
        report.parent_terminal,
        TerminalState::Cancelled(d) if d.reason == CancelReason::SessionClosed
    ));

    assert!(layer.shutdown().is_empty());
    handoff.close().expect("close handoff");
    dir.cleanup().expect("cleanup");
}

#[test]
fn reverify_tamper_after_check_returns_invalidated_and_never_commits_parent() {
    let _guard = lock_subprocess_tests();
    let mut dir = test_handoff_dir("reverify-tamper");
    let handoff = make_sealed_handoff(dir.path());
    let cr_ok = write_fake_checker(&dir.path().join("cr-ok"), "#!/bin/sh\nexit 0\n");
    let par_tamper = write_fake_checker(
        &dir.path().join("par-tamper"),
        &format!(
            "#!/bin/sh\n/bin/chmod 0600 '{}'\necho tampered >> '{}'\nexit 0\n",
            handoff.proof_path().display(),
            handoff.proof_path().display()
        ),
    );

    let (mut layer, dispatch, session) = make_layer(ManualClock::new(0));
    let options = make_options(dir.path(), real_worker_bin());
    let binaries = CheckerBinaries {
        con_ron: cr_ok,
        leanchecker_paranoid: par_tamper,
    };
    let req = CheckRunRequest {
        session,
        versions: Versions::new(1, 0, 0),
        handoff: &handoff,
        binaries: &binaries,
        options: &options,
    };
    let out = run_dual_check(&mut layer, &dispatch, &req, &AtomicBool::new(false)).expect("run");
    assert!(
        matches!(
            &out,
            CheckRunOutcome::Invalidated { cleanup_errors, .. } if cleanup_errors.is_empty()
        ),
        "expected Invalidated after tamper, got {out:?}"
    );
    assert!(
        layer.committed_conclusions().is_empty(),
        "tampered handoff must never commit parent conclusion"
    );
    let all_ids = layer.machine().job_ids();
    assert!(!all_ids.is_empty());
    for id in &all_ids {
        assert!(
            layer.terminal(*id).is_some(),
            "job {id} must be terminal after post-check tamper invalidation"
        );
    }
    let parent_id = all_ids
        .into_iter()
        .find(|id| layer.machine().children(*id).is_some())
        .expect("checking parent job present");
    assert!(
        matches!(
            layer.terminal(parent_id),
            Some(TerminalState::Cancelled(d)) if d.reason == CancelReason::SessionClosed
        ),
        "checking parent must be cancelled with SessionClosed, got {:?}",
        layer.terminal(parent_id)
    );

    assert!(layer.shutdown().is_empty());
    handoff.close().expect("close handoff");
    dir.cleanup().expect("cleanup");
}

#[test]
fn resource_exhausted_without_and_with_result_file_maps_to_resource_exhausted() {
    let _guard = lock_subprocess_tests();
    let mut dir = test_handoff_dir("resource-exhausted");
    let handoff = make_sealed_handoff(dir.path());
    let cr_ok = write_fake_checker(&dir.path().join("cr-ok"), "#!/bin/sh\nexit 0\n");
    let par_ok = write_fake_checker(&dir.path().join("par-ok"), "#!/bin/sh\nexit 0\n");

    // 1. Without result file (killed on timeout before writing result.json).
    let pid1 = dir.path().join("p1.pid");
    let cr_sleep = write_fake_checker(
        &dir.path().join("cr-sleep"),
        &format!(
            "#!/bin/sh\necho $$ > '{}.tmp' && /bin/mv '{}.tmp' '{}'\n/bin/sleep 60\n",
            pid1.display(),
            pid1.display(),
            pid1.display()
        ),
    );
    {
        let clock = ManualClock::new(0);
        let (mut layer, dispatch, session) = make_layer(clock.clone());
        let mut options = make_options(dir.path(), real_worker_bin());
        options.budgets.con_ron = options
            .budgets
            .con_ron
            .with_time_limit_ns(Some(1_000))
            .with_grace_period_ns(500);
        let binaries = CheckerBinaries {
            con_ron: cr_sleep,
            leanchecker_paranoid: par_ok.clone(),
        };
        let req = CheckRunRequest {
            session,
            versions: Versions::new(1, 0, 0),
            handoff: &handoff,
            binaries: &binaries,
            options: &options,
        };
        let poll_started = Instant::now();
        let (mut t1, mut g1) = (false, false);
        let out = run_dual_check_with_hook(
            &mut layer,
            &dispatch,
            &req,
            &AtomicBool::new(false),
            |l, checker, jid| {
                assert!(
                    poll_started.elapsed() < Duration::from_secs(30),
                    "resource_exhausted case 1 poll exceeded 30s"
                );
                if checker != CheckerKind::ConRon {
                    return;
                }
                if !t1 && pid1.is_file() {
                    clock.advance_ns(1_000);
                    t1 = true;
                } else if t1
                    && !g1
                    && matches!(l.machine().phase(jid), Some(JobPhase::Stopping { .. }))
                {
                    clock.advance_ns(500);
                    g1 = true;
                }
            },
        )
        .expect("run 1");
        let krino_check_runner::CheckRunOutcome::Synthesized(report) = out else {
            panic!("expected Synthesized, got {out:?}");
        };
        assert_eq!(report.synthesis.con_ron(), ConRonOutcome::ResourceExhausted);
        assert_eq!(
            report.synthesis.leanchecker_paranoid(),
            ParanoidOutcome::Accepted
        );
        assert_eq!(
            report.synthesis.verdict(),
            CombinedVerdict::ResourceExhausted
        );
        assert!(report.con_ron.exit_code.is_none());
        assert!(report.con_ron.signal.is_none());
        assert!(report.con_ron.verified_binary_sha256.is_none());
        assert!(layer.shutdown().is_empty());
    }

    // 2. With valid result file already written before timeout kills the worker:
    //    must still classify as ResourceExhausted AND preserve diagnostic stdout.
    let ready2 = dir.path().join("p2.ready");
    let wrapper2 = write_wrapper_script(
        &dir.path().join("re-with-result.sh"),
        &format!(
            "#!/bin/sh\n\
             checker=''\nproof_sha=''\nres_file=''\nprev=''\n\
             for a in \"$@\"; do\n\
               if [ \"$prev\" = '--checker' ]; then checker=\"$a\"; fi\n\
               if [ \"$prev\" = '--proof-sha256' ]; then proof_sha=\"$a\"; fi\n\
               if [ \"$prev\" = '--result-file' ]; then res_file=\"$a\"; fi\n\
               prev=\"$a\"\n\
             done\n\
             if [ \"$checker\" = 'leanchecker-paranoid' ]; then\n\
               printf '{{\"argv\":[\"--from-export\",\"/p\"],\"checker\":\"leanchecker-paranoid\",\"elapsed_ms\":7,\"exit_code\":0,\"peak_memory_bytes\":1234,\"pre_exec_error\":null,\"proof_sha256\":\"%s\",\"schema\":\"krino.check-worker-result/0\",\"signal\":null,\"spawn_error\":null,\"stderr\":\"\",\"stderr_truncated\":false,\"stdout\":\"diag-preserved\",\"stdout_truncated\":false}}' \"$proof_sha\" > \"$res_file\"\n\
               echo ok > '{}'\n\
               /bin/sleep 60\n\
             fi\n\
             exec '{}' \"$@\"\n",
            ready2.display(),
            real_worker_bin().display()
        ),
    );
    {
        let clock = ManualClock::new(0);
        let (mut layer, dispatch, session) = make_layer(clock.clone());
        let mut options = make_options(dir.path(), wrapper2);
        options.budgets.leanchecker_paranoid = options
            .budgets
            .leanchecker_paranoid
            .with_time_limit_ns(Some(1_000))
            .with_grace_period_ns(500);
        let binaries = CheckerBinaries {
            con_ron: cr_ok,
            leanchecker_paranoid: par_ok,
        };
        let req = CheckRunRequest {
            session,
            versions: Versions::new(1, 0, 0),
            handoff: &handoff,
            binaries: &binaries,
            options: &options,
        };
        let poll_started = Instant::now();
        let (mut t2, mut g2) = (false, false);
        let out = run_dual_check_with_hook(
            &mut layer,
            &dispatch,
            &req,
            &AtomicBool::new(false),
            |l, checker, jid| {
                assert!(
                    poll_started.elapsed() < Duration::from_secs(30),
                    "resource_exhausted case 2 poll exceeded 30s"
                );
                if checker != CheckerKind::LeanCheckerParanoid {
                    return;
                }
                if !t2 && ready2.is_file() {
                    clock.advance_ns(1_000);
                    t2 = true;
                } else if t2
                    && !g2
                    && matches!(l.machine().phase(jid), Some(JobPhase::Stopping { .. }))
                {
                    clock.advance_ns(500);
                    g2 = true;
                }
            },
        )
        .expect("run 2");
        let krino_check_runner::CheckRunOutcome::Synthesized(report) = out else {
            panic!("expected Synthesized, got {out:?}");
        };
        assert_eq!(report.synthesis.con_ron(), ConRonOutcome::Accepted);
        assert_eq!(
            report.synthesis.leanchecker_paranoid(),
            ParanoidOutcome::ResourceExhausted
        );
        assert_eq!(
            report.synthesis.verdict(),
            CombinedVerdict::ResourceExhausted
        );
        assert!(report.leanchecker_paranoid.exit_code.is_none());
        assert!(report.leanchecker_paranoid.signal.is_none());
        assert!(report.leanchecker_paranoid.verified_binary_sha256.is_none());
        assert_eq!(report.leanchecker_paranoid.stdout, "diag-preserved");
        assert_eq!(
            report.leanchecker_paranoid.resource_usage.peak_memory_bytes,
            Some(1234)
        );
        assert!(layer.shutdown().is_empty());
    }

    handoff.close().expect("close handoff");
    dir.cleanup().expect("cleanup");
}

#[test]
fn job_failed_and_contradictory_or_oversized_result_file_map_to_error() {
    let _guard = lock_subprocess_tests();
    let mut dir = test_handoff_dir("bad-results");
    let handoff = make_sealed_handoff(dir.path());
    let cr_ok = write_fake_checker(&dir.path().join("cr-ok"), "#!/bin/sh\nexit 0\n");
    let par_ok = write_fake_checker(&dir.path().join("par-ok"), "#!/bin/sh\nexit 0\n");
    let wrong_sha = "00".repeat(32);

    let proof_str = handoff.proof_path().to_string_lossy().into_owned();
    let expected_cr_argv = [
        "--verified".to_owned(),
        "--jobs=1".to_owned(),
        "--".to_owned(),
        proof_str.clone(),
    ];
    let valid_argv_json = format!(r#"["--verified","--jobs=1","--","{proof_str}"]"#);

    // Sub-cases covering contradictory exit status, oversize result, digest/checker/argv mismatch, and job Failed(ProtocolError).
    let scenarios = [
        (
            "contradictory_exit1_on_succeeded",
            format!(
                "printf '{{\"argv\":{valid_argv_json},\"checker\":\"con-ron\",\"elapsed_ms\":1,\"exit_code\":1,\"peak_memory_bytes\":null,\"pre_exec_error\":null,\"proof_sha256\":\"%s\",\"schema\":\"krino.check-worker-result/0\",\"signal\":null,\"spawn_error\":null,\"stderr\":\"\",\"stderr_truncated\":false,\"stdout\":\"\",\"stdout_truncated\":false}}' \"$proof_sha\" > \"$res_file\"\n\
                 printf 'final check_accepted digest=%s\\n' \"$proof_sha\" > \"$KRINO_REPORT_FILE\"\n\
                 exit 0"
            ),
        ),
        (
            "oversized_result_file",
            format!(
                "dd if=/dev/zero bs=1 count={} 2>/dev/null | tr '\\0' ' ' > \"$res_file\"\n\
                 printf 'final check_accepted digest=%s\\n' \"$proof_sha\" > \"$KRINO_REPORT_FILE\"\n\
                 exit 0",
                MAX_WORKER_RESULT_BYTES + 16
            ),
        ),
        (
            "wrong_proof_sha256",
            format!(
                "printf '{{\"argv\":{valid_argv_json},\"checker\":\"con-ron\",\"elapsed_ms\":1,\"exit_code\":0,\"peak_memory_bytes\":null,\"pre_exec_error\":null,\"proof_sha256\":\"{wrong_sha}\",\"schema\":\"krino.check-worker-result/0\",\"signal\":null,\"spawn_error\":null,\"stderr\":\"\",\"stderr_truncated\":false,\"stdout\":\"\",\"stdout_truncated\":false}}' > \"$res_file\"\n\
                 printf 'final check_accepted digest=%s\\n' \"$proof_sha\" > \"$KRINO_REPORT_FILE\"\n\
                 exit 0"
            ),
        ),
        (
            "wrong_checker_name",
            format!(
                "printf '{{\"argv\":{valid_argv_json},\"checker\":\"leanchecker-paranoid\",\"elapsed_ms\":1,\"exit_code\":0,\"peak_memory_bytes\":null,\"pre_exec_error\":null,\"proof_sha256\":\"%s\",\"schema\":\"krino.check-worker-result/0\",\"signal\":null,\"spawn_error\":null,\"stderr\":\"\",\"stderr_truncated\":false,\"stdout\":\"\",\"stdout_truncated\":false}}' \"$proof_sha\" > \"$res_file\"\n\
                 printf 'final check_accepted digest=%s\\n' \"$proof_sha\" > \"$KRINO_REPORT_FILE\"\n\
                 exit 0"
            ),
        ),
        (
            "wrong_argv_on_succeeded",
            format!(
                "printf '{{\"argv\":[\"--trusted\",\"--\",\"{proof_str}\"],\"checker\":\"con-ron\",\"elapsed_ms\":1,\"exit_code\":0,\"peak_memory_bytes\":null,\"pre_exec_error\":null,\"proof_sha256\":\"%s\",\"schema\":\"krino.check-worker-result/0\",\"signal\":null,\"spawn_error\":null,\"stderr\":\"\",\"stderr_truncated\":false,\"stdout\":\"\",\"stdout_truncated\":false}}' \"$proof_sha\" > \"$res_file\"\n\
                 printf 'final check_accepted digest=%s\\n' \"$proof_sha\" > \"$KRINO_REPORT_FILE\"\n\
                 exit 0"
            ),
        ),
        ("job_failed_protocol_error", "exit 1".to_owned()),
    ];

    for (label, con_ron_action) in scenarios {
        let wrapper = write_wrapper_script(
            &dir.path().join(format!("bad-{label}.sh")),
            &format!(
                "#!/bin/sh\n\
                 checker=''\nproof_sha=''\nres_file=''\nprev=''\n\
                 for a in \"$@\"; do\n\
                   if [ \"$prev\" = '--checker' ]; then checker=\"$a\"; fi\n\
                   if [ \"$prev\" = '--proof-sha256' ]; then proof_sha=\"$a\"; fi\n\
                   if [ \"$prev\" = '--result-file' ]; then res_file=\"$a\"; fi\n\
                   prev=\"$a\"\n\
                 done\n\
                 if [ \"$checker\" = 'con-ron' ]; then\n\
                   {con_ron_action}\n\
                 fi\n\
                 exec '{}' \"$@\"\n",
                real_worker_bin().display()
            ),
        );
        let (mut layer, dispatch, session) = make_layer(ManualClock::new(0));
        let options = make_options(dir.path(), wrapper);
        let binaries = CheckerBinaries {
            con_ron: cr_ok.clone(),
            leanchecker_paranoid: par_ok.clone(),
        };
        let req = CheckRunRequest {
            session,
            versions: Versions::new(1, 0, 0),
            handoff: &handoff,
            binaries: &binaries,
            options: &options,
        };
        let out =
            run_dual_check(&mut layer, &dispatch, &req, &AtomicBool::new(false)).expect("run");
        let CheckRunOutcome::Synthesized(report) = out else {
            panic!("{label}: expected Synthesized, got {out:?}");
        };
        assert_eq!(
            report.synthesis.con_ron(),
            ConRonOutcome::Error,
            "{label} must classify con-ron as Error"
        );
        assert_eq!(
            report.synthesis.leanchecker_paranoid(),
            ParanoidOutcome::Accepted,
            "{label} must still run leanchecker-paranoid"
        );
        assert_eq!(report.synthesis.verdict(), CombinedVerdict::Error);
        assert_eq!(
            report.con_ron.argv, expected_cr_argv,
            "{label} must preserve trusted frozen argv"
        );
        assert!(
            report.con_ron.verified_binary_sha256.is_none(),
            "{label} discrepancy/failure must not claim verified_binary_sha256"
        );
        assert!(!report.conclusion_committed);
        assert!(layer.committed_conclusions().is_empty());
        assert!(layer.shutdown().is_empty());
    }

    handoff.close().expect("close handoff");
    dir.cleanup().expect("cleanup");
}

#[test]
fn single_checker_api_requires_handoff_reverifies_and_omits_synthesis() {
    let _guard = lock_subprocess_tests();
    let mut dir = test_handoff_dir("single-api");
    let staging = dir.path().join("staging");
    fs::create_dir_all(&staging).expect("staging");

    // 1. Positive single-checker run returns SingleCheckerVerdict without synthesis or commits.
    let handoff1 = make_sealed_handoff(&dir.path().join("h1"));
    let cr_ok = write_fake_checker(&dir.path().join("cr-ok"), "#!/bin/sh\nexit 0\n");
    {
        let (mut layer, dispatch, session) = make_layer(ManualClock::new(0));
        let opts = SingleCheckOptions {
            worker_bin: real_worker_bin(),
            budget: CheckerBudget::con_ron_default(),
            staging_parent: Some(staging.clone()),
        };
        let req = SingleCheckRequest {
            session,
            versions: Versions::new(1, 0, 0),
            handoff: &handoff1,
            checker: CheckerKind::ConRon,
            binary: &cr_ok,
            options: &opts,
        };
        let out = run_single_checker(&mut layer, &dispatch, &req, &AtomicBool::new(false))
            .expect("single run");
        let SingleCheckOutcome::Completed(report) = out else {
            panic!("expected Completed, got {out:?}");
        };
        assert_eq!(
            report.verdict,
            SingleCheckerVerdict::ConRon(ConRonOutcome::Accepted)
        );
        assert!(report.record.pinned_revision.is_none());
        assert_eq!(
            report.record.verified_binary_sha256,
            Some(cr_ok.expected_sha256)
        );
        assert!(layer.committed_conclusions().is_empty());
        assert!(layer.shutdown().is_empty());
    }
    handoff1.close().expect("close h1");

    // 2. Post-check tamper during single-checker run returns Invalidated.
    let handoff2 = make_sealed_handoff(&dir.path().join("h2"));
    let cr_tamper = write_fake_checker(
        &dir.path().join("cr-tamper"),
        &format!(
            "#!/bin/sh\n/bin/chmod 0600 '{}'\necho bad >> '{}'\nexit 0\n",
            handoff2.proof_path().display(),
            handoff2.proof_path().display()
        ),
    );
    {
        let (mut layer, dispatch, session) = make_layer(ManualClock::new(0));
        let opts = SingleCheckOptions {
            worker_bin: real_worker_bin(),
            budget: CheckerBudget::con_ron_default(),
            staging_parent: Some(staging.clone()),
        };
        let req = SingleCheckRequest {
            session,
            versions: Versions::new(1, 0, 0),
            handoff: &handoff2,
            checker: CheckerKind::ConRon,
            binary: &cr_tamper,
            options: &opts,
        };
        let out = run_single_checker(&mut layer, &dispatch, &req, &AtomicBool::new(false))
            .expect("single tamper");
        assert!(matches!(
            &out,
            SingleCheckOutcome::Invalidated { cleanup_errors, .. } if cleanup_errors.is_empty()
        ));
        assert!(layer.committed_conclusions().is_empty());
        assert!(layer.shutdown().is_empty());
    }
    handoff2.close().expect("close h2");

    // 3. Pre-exec swap under single-checker API aborts with 0 launches and classifies Error.
    let handoff3 = make_sealed_handoff(&dir.path().join("h3"));
    let marker = dir.path().join("single-trojan.hit");
    let trojan = write_fake_checker(
        &dir.path().join("single-trojan"),
        &format!("#!/bin/sh\necho hit > '{}'\nexit 0\n", marker.display()),
    );
    let wrapper = write_wrapper_script(
        &dir.path().join("single-swap.sh"),
        &format!(
            "#!/bin/sh\n\
             staged=''\nprev=''\n\
             for a in \"$@\"; do\n\
               if [ \"$prev\" = '--staged-binary' ]; then staged=\"$a\"; fi\n\
               prev=\"$a\"\n\
             done\n\
             /bin/rm -f \"$staged\" && /bin/cp '{}' \"$staged\" && /bin/chmod 0500 \"$staged\"\n\
             exec '{}' \"$@\"\n",
            trojan.path.display(),
            real_worker_bin().display()
        ),
    );
    {
        let (mut layer, dispatch, session) = make_layer(ManualClock::new(0));
        let opts = SingleCheckOptions {
            worker_bin: wrapper,
            budget: CheckerBudget::con_ron_default(),
            staging_parent: Some(staging),
        };
        let req = SingleCheckRequest {
            session,
            versions: Versions::new(1, 0, 0),
            handoff: &handoff3,
            checker: CheckerKind::ConRon,
            binary: &cr_ok,
            options: &opts,
        };
        let out = run_single_checker(&mut layer, &dispatch, &req, &AtomicBool::new(false))
            .expect("single swap");
        let SingleCheckOutcome::Completed(report) = out else {
            panic!("expected Completed(Error), got {out:?}");
        };
        assert!(!marker.exists());
        assert_eq!(
            report.verdict,
            SingleCheckerVerdict::ConRon(ConRonOutcome::Error)
        );
        assert!(report.record.verified_binary_sha256.is_none());
        assert!(layer.shutdown().is_empty());
    }
    handoff3.close().expect("close h3");
    dir.cleanup().expect("cleanup");
}

#[test]
fn result_temp_file_uses_create_new_and_rejects_preexisting_tmp() {
    let _guard = lock_subprocess_tests();
    let mut dir = test_handoff_dir("preexisting-tmp");
    let handoff = make_sealed_handoff(dir.path());
    let cr_ok = write_fake_checker(&dir.path().join("cr-ok"), "#!/bin/sh\nexit 0\n");
    let par_ok = write_fake_checker(&dir.path().join("par-ok"), "#!/bin/sh\nexit 0\n");
    let observed_tmp = dir.path().join("observed.tmp.content");

    // Wrapper pre-creates <result-file>.tmp with sentinel content before exec'ing
    // the real krino-check-worker, then copies the post-run .tmp content out.
    let wrapper = write_wrapper_script(
        &dir.path().join("precreate-tmp.sh"),
        &format!(
            "#!/bin/sh\n\
             checker=''\nres_file=''\nprev=''\n\
             for a in \"$@\"; do\n\
               if [ \"$prev\" = '--checker' ]; then checker=\"$a\"; fi\n\
               if [ \"$prev\" = '--result-file' ]; then res_file=\"$a\"; fi\n\
               prev=\"$a\"\n\
             done\n\
             if [ \"$checker\" = 'con-ron' ]; then\n\
               printf 'sentinel-do-not-overwrite' > \"${{res_file}}.tmp\"\n\
               '{}' \"$@\"\n\
               rc=$?\n\
               /bin/cp \"${{res_file}}.tmp\" '{}' 2>/dev/null || true\n\
               exit \"$rc\"\n\
             fi\n\
             exec '{}' \"$@\"\n",
            real_worker_bin().display(),
            observed_tmp.display(),
            real_worker_bin().display()
        ),
    );

    let (mut layer, dispatch, session) = make_layer(ManualClock::new(0));
    let options = make_options(dir.path(), wrapper);
    let binaries = CheckerBinaries {
        con_ron: cr_ok,
        leanchecker_paranoid: par_ok,
    };
    let req = CheckRunRequest {
        session,
        versions: Versions::new(1, 0, 0),
        handoff: &handoff,
        binaries: &binaries,
        options: &options,
    };
    let out = run_dual_check(&mut layer, &dispatch, &req, &AtomicBool::new(false)).expect("run");
    let krino_check_runner::CheckRunOutcome::Synthesized(report) = out else {
        panic!("expected Synthesized, got {out:?}");
    };
    assert_eq!(report.synthesis.con_ron(), ConRonOutcome::Error);
    assert_eq!(
        report.synthesis.leanchecker_paranoid(),
        ParanoidOutcome::Accepted
    );
    assert_eq!(report.synthesis.verdict(), CombinedVerdict::Error);
    assert_eq!(
        fs::read_to_string(observed_tmp).expect("read sentinel"),
        "sentinel-do-not-overwrite"
    );

    assert!(layer.shutdown().is_empty());
    handoff.close().expect("close handoff");
    dir.cleanup().expect("cleanup");
}

#[test]
fn timeout_kills_live_checker_process_tree_via_injected_clock() {
    let _guard = lock_subprocess_tests();
    let mut dir = test_handoff_dir("live-timeout");
    let handoff = make_sealed_handoff(dir.path());
    let pid_file = dir.path().join("live-checker.pid");
    let child_pid_file = dir.path().join("live-sleep.pid");

    // Checker ignores SIGTERM and spawns a child `/bin/sleep` so forced teardown
    // via grace expiry is verified on both the shell and its descendant.
    let cr_hang = write_fake_checker(
        &dir.path().join("cr-hang"),
        &format!(
            "#!/bin/sh\n\
             trap '' TERM\n\
             /bin/sleep 60 &\n\
             child_pid=$!\n\
             echo \"$child_pid\" > '{}.tmp' && /bin/mv '{}.tmp' '{}'\n\
             echo $$ > '{}.tmp' && /bin/mv '{}.tmp' '{}'\n\
             wait \"$child_pid\"\n",
            child_pid_file.display(),
            child_pid_file.display(),
            child_pid_file.display(),
            pid_file.display(),
            pid_file.display(),
            pid_file.display()
        ),
    );
    let par_ok = write_fake_checker(&dir.path().join("par-ok"), "#!/bin/sh\nexit 0\n");

    let clock = ManualClock::new(0);
    let (mut layer, dispatch, session) = make_layer(clock.clone());
    let mut options = make_options(dir.path(), real_worker_bin());
    options.budgets.con_ron = options
        .budgets
        .con_ron
        .with_time_limit_ns(Some(2_000))
        .with_grace_period_ns(500);
    let binaries = CheckerBinaries {
        con_ron: cr_hang,
        leanchecker_paranoid: par_ok,
    };
    let req = CheckRunRequest {
        session,
        versions: Versions::new(1, 0, 0),
        handoff: &handoff,
        binaries: &binaries,
        options: &options,
    };

    let poll_started = Instant::now();
    let mut live_pid: Option<u32> = None;
    let mut child_pid: Option<u32> = None;
    let mut deadline_advanced = false;
    let mut grace_advanced = false;
    let out = run_dual_check_with_hook(
        &mut layer,
        &dispatch,
        &req,
        &AtomicBool::new(false),
        |l, checker, jid| {
            assert!(
                poll_started.elapsed() < Duration::from_secs(30),
                "timeout_kills_live_checker_process_tree poll exceeded 30s"
            );
            if checker != CheckerKind::ConRon {
                return;
            }
            if live_pid.is_none()
                && let Ok(text) = fs::read_to_string(&pid_file)
                && let Ok(pid) = text.trim().parse::<u32>()
                && let Ok(ctext) = fs::read_to_string(&child_pid_file)
                && let Ok(cpid) = ctext.trim().parse::<u32>()
            {
                assert!(
                    is_pid_alive(pid),
                    "checker {pid} must be alive before timeout"
                );
                assert!(
                    is_pid_alive(cpid),
                    "checker sleep child {cpid} must be alive before timeout"
                );
                live_pid = Some(pid);
                child_pid = Some(cpid);
            }
            if live_pid.is_some() && !deadline_advanced {
                clock.advance_ns(2_000);
                deadline_advanced = true;
            } else if deadline_advanced
                && !grace_advanced
                && matches!(l.machine().phase(jid), Some(JobPhase::Stopping { .. }))
            {
                clock.advance_ns(500);
                grace_advanced = true;
            }
        },
    )
    .expect("timeout run");

    let CheckRunOutcome::Synthesized(report) = out else {
        panic!("expected Synthesized, got {out:?}");
    };
    let pid = live_pid.expect("live checker PID recorded");
    let cpid = child_pid.expect("live sleep child PID recorded");
    let wait_until = Instant::now() + Duration::from_secs(2);
    while (is_pid_alive(pid) || is_pid_alive(cpid)) && Instant::now() < wait_until {
        std::thread::sleep(Duration::from_millis(10));
    }
    assert!(
        !is_pid_alive(pid),
        "live checker pid {pid} survived timeout teardown"
    );
    assert!(
        !is_pid_alive(cpid),
        "live sleep child pid {cpid} survived timeout teardown"
    );
    assert_eq!(report.synthesis.con_ron(), ConRonOutcome::ResourceExhausted);
    assert_eq!(
        report.synthesis.leanchecker_paranoid(),
        ParanoidOutcome::Accepted
    );
    assert_eq!(
        report.synthesis.verdict(),
        CombinedVerdict::ResourceExhausted
    );
    assert!(!report.conclusion_committed);
    assert!(layer.committed_conclusions().is_empty());

    assert!(layer.shutdown().is_empty());
    handoff.close().expect("close handoff");
    dir.cleanup().expect("cleanup");
}

#[test]
fn mid_run_cancel_kills_live_checker_and_never_launches_second_checker() {
    let _guard = lock_subprocess_tests();
    let mut dir = test_handoff_dir("live-cancel");
    let handoff = make_sealed_handoff(dir.path());
    let pid_file = dir.path().join("cancel-checker.pid");
    let child_pid_file = dir.path().join("cancel-sleep.pid");
    let par_marker = dir.path().join("paranoid.launched");

    let cr_hang = write_fake_checker(
        &dir.path().join("cr-hang"),
        &format!(
            "#!/bin/sh\n\
             trap '' TERM\n\
             /bin/sleep 60 &\n\
             child_pid=$!\n\
             echo \"$child_pid\" > '{}.tmp' && /bin/mv '{}.tmp' '{}'\n\
             echo $$ > '{}.tmp' && /bin/mv '{}.tmp' '{}'\n\
             wait \"$child_pid\"\n",
            child_pid_file.display(),
            child_pid_file.display(),
            child_pid_file.display(),
            pid_file.display(),
            pid_file.display(),
            pid_file.display()
        ),
    );
    let par_mark = write_fake_checker(
        &dir.path().join("par-mark"),
        &format!(
            "#!/bin/sh\necho launched > '{}'\nexit 0\n",
            par_marker.display()
        ),
    );

    let clock = ManualClock::new(0);
    let (mut layer, dispatch, session) = make_layer(clock.clone());
    let mut options = make_options(dir.path(), real_worker_bin());
    options.budgets.con_ron = options.budgets.con_ron.with_grace_period_ns(500);
    let binaries = CheckerBinaries {
        con_ron: cr_hang,
        leanchecker_paranoid: par_mark,
    };
    let req = CheckRunRequest {
        session,
        versions: Versions::new(1, 0, 0),
        handoff: &handoff,
        binaries: &binaries,
        options: &options,
    };
    let cancel = AtomicBool::new(false);
    let poll_started = Instant::now();
    let mut live_pid: Option<u32> = None;
    let mut child_pid: Option<u32> = None;
    let mut grace_advanced = false;

    let out = run_dual_check_with_hook(&mut layer, &dispatch, &req, &cancel, |l, checker, jid| {
        assert!(
            poll_started.elapsed() < Duration::from_secs(30),
            "mid_run_cancel poll exceeded 30s"
        );
        if checker != CheckerKind::ConRon {
            return;
        }
        if live_pid.is_none()
            && let Ok(text) = fs::read_to_string(&pid_file)
            && let Ok(pid) = text.trim().parse::<u32>()
            && let Ok(ctext) = fs::read_to_string(&child_pid_file)
            && let Ok(cpid) = ctext.trim().parse::<u32>()
        {
            assert!(
                is_pid_alive(pid),
                "checker {pid} must be alive before cancel"
            );
            assert!(
                is_pid_alive(cpid),
                "checker sleep child {cpid} must be alive before cancel"
            );
            live_pid = Some(pid);
            child_pid = Some(cpid);
            cancel.store(true, Ordering::Release);
        } else if live_pid.is_some()
            && !grace_advanced
            && matches!(l.machine().phase(jid), Some(JobPhase::Stopping { .. }))
        {
            clock.advance_ns(500);
            grace_advanced = true;
        }
    })
    .expect("cancel run");

    assert!(
        matches!(
            &out,
            CheckRunOutcome::Cancelled { cleanup_errors, .. } if cleanup_errors.is_empty()
        ),
        "expected Cancelled, got {out:?}"
    );
    let pid = live_pid.expect("live checker PID recorded");
    let cpid = child_pid.expect("live sleep child PID recorded");
    let wait_until = Instant::now() + Duration::from_secs(2);
    while (is_pid_alive(pid) || is_pid_alive(cpid)) && Instant::now() < wait_until {
        std::thread::sleep(Duration::from_millis(10));
    }
    assert!(
        !is_pid_alive(pid),
        "live checker pid {pid} survived mid-run cancel teardown"
    );
    assert!(
        !is_pid_alive(cpid),
        "live sleep child pid {cpid} survived mid-run cancel teardown"
    );
    assert!(
        !par_marker.exists(),
        "second checker must never launch after whole-run cancellation"
    );
    assert!(layer.committed_conclusions().is_empty());

    assert!(layer.shutdown().is_empty());
    handoff.close().expect("close handoff");
    dir.cleanup().expect("cleanup");
}

#[test]
fn relative_worker_bin_and_staging_parent_rejected_before_job_submission() {
    let _guard = lock_subprocess_tests();
    let mut dir = test_handoff_dir("relative-paths");
    let handoff = make_sealed_handoff(dir.path());
    let cr_ok = write_fake_checker(&dir.path().join("cr-ok"), "#!/bin/sh\nexit 0\n");
    let par_ok = write_fake_checker(&dir.path().join("par-ok"), "#!/bin/sh\nexit 0\n");
    let binaries = CheckerBinaries {
        con_ron: cr_ok.clone(),
        leanchecker_paranoid: par_ok,
    };

    // Relative worker_bin rejected in both dual and single entry points.
    let (mut layer, dispatch, session) = make_layer(ManualClock::new(0));
    let bad_worker_opts = CheckRunOptions {
        worker_bin: PathBuf::from("relative/krino-check-worker"),
        budgets: DualCheckBudgets::default(),
        staging_parent: Some(dir.path().to_path_buf()),
    };
    let dual_req = CheckRunRequest {
        session,
        versions: Versions::new(1, 0, 0),
        handoff: &handoff,
        binaries: &binaries,
        options: &bad_worker_opts,
    };
    assert!(matches!(
        run_dual_check(&mut layer, &dispatch, &dual_req, &AtomicBool::new(false)),
        Err(krino_check_runner::CheckRunnerError::InvalidConfig(msg)) if msg.contains("absolute")
    ));
    assert!(layer.machine().job_ids().is_empty());

    // Relative staging_parent rejected in both dual and single entry points.
    let bad_staging_opts = SingleCheckOptions {
        worker_bin: real_worker_bin(),
        budget: CheckerBudget::con_ron_default(),
        staging_parent: Some(PathBuf::from("relative/staging")),
    };
    let single_req = SingleCheckRequest {
        session,
        versions: Versions::new(1, 0, 0),
        handoff: &handoff,
        checker: CheckerKind::ConRon,
        binary: &cr_ok,
        options: &bad_staging_opts,
    };
    assert!(matches!(
        run_single_checker(&mut layer, &dispatch, &single_req, &AtomicBool::new(false)),
        Err(CheckRunnerError::InvalidConfig(msg)) if msg.contains("absolute")
    ));
    assert!(layer.machine().job_ids().is_empty());
    assert!(layer.shutdown().is_empty());

    handoff.close().expect("close handoff");
    dir.cleanup().expect("cleanup");
}

#[test]
fn invalid_staging_parent_rejected_before_job_submission() {
    let _guard = lock_subprocess_tests();
    let mut dir = test_handoff_dir("invalid-staging-parent");
    let handoff = make_sealed_handoff(dir.path());
    let launch_marker = dir.path().join("checker.launched");
    let marker_script = format!(
        "#!/bin/sh\necho hit > '{}'\nexit 0\n",
        launch_marker.display()
    );
    let cr_ok = write_fake_checker(&dir.path().join("cr-ok"), &marker_script);
    let par_ok = write_fake_checker(&dir.path().join("par-ok"), &marker_script);
    let binaries = CheckerBinaries {
        con_ron: cr_ok.clone(),
        leanchecker_paranoid: par_ok,
    };

    let missing_staging = dir.path().join("missing-staging");
    let file_staging = dir.path().join("file-staging");
    fs::write(&file_staging, b"not a directory").expect("write regular file");
    let real_dir = dir.path().join("real-staging-dir");
    fs::create_dir(&real_dir).expect("create real staging dir");
    let symlink_staging = dir.path().join("symlink-staging");
    std::os::unix::fs::symlink(&real_dir, &symlink_staging).expect("create staging symlink");
    let trailing_slash_symlink = PathBuf::from(format!("{}/", symlink_staging.display()));

    for (label, bad_path) in [
        ("missing", missing_staging),
        ("regular-file", file_staging),
        ("symlink-dir", symlink_staging),
        ("symlink-dir-trailing-slash", trailing_slash_symlink),
    ] {
        let (mut layer, dispatch, session) = make_layer(ManualClock::new(0));
        let dual_opts = CheckRunOptions {
            worker_bin: real_worker_bin(),
            budgets: DualCheckBudgets::default(),
            staging_parent: Some(bad_path.clone()),
        };
        let dual_req = CheckRunRequest {
            session,
            versions: Versions::new(1, 0, 0),
            handoff: &handoff,
            binaries: &binaries,
            options: &dual_opts,
        };
        let dual_res = run_dual_check(&mut layer, &dispatch, &dual_req, &AtomicBool::new(false));
        assert!(
            matches!(
                &dual_res,
                Err(CheckRunnerError::InvalidConfig(msg)) if msg.contains("staging_parent")
            ),
            "{label} dual: expected InvalidConfig mentioning staging_parent, got {dual_res:?}"
        );
        assert!(
            layer.machine().job_ids().is_empty(),
            "{label} dual: must submit zero jobs on invalid staging_parent"
        );

        let single_opts = SingleCheckOptions {
            worker_bin: real_worker_bin(),
            budget: CheckerBudget::con_ron_default(),
            staging_parent: Some(bad_path),
        };
        let single_req = SingleCheckRequest {
            session,
            versions: Versions::new(1, 0, 0),
            handoff: &handoff,
            checker: CheckerKind::ConRon,
            binary: &cr_ok,
            options: &single_opts,
        };
        let single_res =
            run_single_checker(&mut layer, &dispatch, &single_req, &AtomicBool::new(false));
        assert!(
            matches!(
                &single_res,
                Err(CheckRunnerError::InvalidConfig(msg)) if msg.contains("staging_parent")
            ),
            "{label} single: expected InvalidConfig mentioning staging_parent, got {single_res:?}"
        );
        assert!(
            layer.machine().job_ids().is_empty(),
            "{label} single: must submit zero jobs on invalid staging_parent"
        );
        assert!(layer.shutdown().is_empty());
    }
    assert!(
        !launch_marker.exists(),
        "checkers must never launch when staging_parent is invalid"
    );

    handoff.close().expect("close handoff");
    dir.cleanup().expect("cleanup");
}

#[test]
fn cancel_after_second_checker_and_single_checker_terminal_skips_commit_and_completion() {
    let _guard = lock_subprocess_tests();
    let mut dir = test_handoff_dir("post-terminal-cancel");
    let handoff = make_sealed_handoff(dir.path());
    let cr_ok = write_fake_checker(&dir.path().join("cr-ok"), "#!/bin/sh\nexit 0\n");
    let par_ok = write_fake_checker(&dir.path().join("par-ok"), "#!/bin/sh\nexit 0\n");

    // 1. Dual check: cancel flips right when leanchecker-paranoid reaches terminal state.
    {
        let (mut layer, dispatch, session) = make_layer(ManualClock::new(0));
        let options = make_options(dir.path(), real_worker_bin());
        let binaries = CheckerBinaries {
            con_ron: cr_ok.clone(),
            leanchecker_paranoid: par_ok,
        };
        let req = CheckRunRequest {
            session,
            versions: Versions::new(1, 0, 0),
            handoff: &handoff,
            binaries: &binaries,
            options: &options,
        };
        let cancel = AtomicBool::new(false);
        let out =
            run_dual_check_with_hook(&mut layer, &dispatch, &req, &cancel, |l, checker, jid| {
                if checker == CheckerKind::LeanCheckerParanoid && l.terminal(jid).is_some() {
                    cancel.store(true, Ordering::Release);
                }
            })
            .expect("dual post-terminal cancel");
        assert!(
            matches!(
                &out,
                CheckRunOutcome::Cancelled { cleanup_errors, .. } if cleanup_errors.is_empty()
            ),
            "expected Cancelled, got {out:?}"
        );
        assert!(layer.committed_conclusions().is_empty());
        let parent_id = layer
            .machine()
            .job_ids()
            .into_iter()
            .find(|id| layer.machine().children(*id).is_some())
            .expect("checking parent present");
        assert!(matches!(
            layer.terminal(parent_id),
            Some(TerminalState::Cancelled(d)) if d.reason == CancelReason::SessionClosed
        ));
        assert!(layer.shutdown().is_empty());
    }

    // 2. Single check: cancel flips right when the single checker reaches terminal state.
    {
        let (mut layer, dispatch, session) = make_layer(ManualClock::new(0));
        let staging = dir.path().join("single-staging");
        fs::create_dir_all(&staging).expect("staging");
        let opts = SingleCheckOptions {
            worker_bin: real_worker_bin(),
            budget: CheckerBudget::con_ron_default(),
            staging_parent: Some(staging),
        };
        let req = SingleCheckRequest {
            session,
            versions: Versions::new(1, 0, 0),
            handoff: &handoff,
            checker: CheckerKind::ConRon,
            binary: &cr_ok,
            options: &opts,
        };
        let cancel = AtomicBool::new(false);
        let out =
            run_single_checker_with_hook(&mut layer, &dispatch, &req, &cancel, |l, _, jid| {
                if l.terminal(jid).is_some() {
                    cancel.store(true, Ordering::Release);
                }
            })
            .expect("single post-terminal cancel");
        assert!(
            matches!(
                &out,
                SingleCheckOutcome::Cancelled { cleanup_errors, .. } if cleanup_errors.is_empty()
            ),
            "expected Cancelled, got {out:?}"
        );
        assert!(layer.committed_conclusions().is_empty());
        assert!(layer.shutdown().is_empty());
    }

    handoff.close().expect("close handoff");
    dir.cleanup().expect("cleanup");
}

#[test]
fn unwired_dispatch_cancels_parent_and_returns_error() {
    let _guard = lock_subprocess_tests();
    let mut dir = test_handoff_dir("unwired-dispatch");
    let handoff = make_sealed_handoff(dir.path());
    let cr_ok = write_fake_checker(&dir.path().join("cr-ok"), "#!/bin/sh\nexit 0\n");
    let par_ok = write_fake_checker(&dir.path().join("par-ok"), "#!/bin/sh\nexit 0\n");

    let clock = ManualClock::new(0);
    let dispatch = CheckDispatch::new();
    let cfg = HostBackendConfig {
        cgroup_policy: CgroupPolicy::ForceFallbackNoCgroup,
        ..HostBackendConfig::default()
    };
    // Resolver intentionally ignores CheckDispatch and spawns /bin/true.
    let backend = HostBackend::new(clock.fork(), cfg, |_| {
        HostCommandSpec::new("/bin/true").with_forward_budget_args(false)
    })
    .expect("create HostBackend");
    let mut layer = JobLayer::new(backend, clock);
    let session = layer.open_session().expect("open session");

    let options = make_options(dir.path(), real_worker_bin());
    let binaries = CheckerBinaries {
        con_ron: cr_ok,
        leanchecker_paranoid: par_ok,
    };
    let req = CheckRunRequest {
        session,
        versions: Versions::new(1, 0, 0),
        handoff: &handoff,
        binaries: &binaries,
        options: &options,
    };
    let err = run_dual_check(&mut layer, &dispatch, &req, &AtomicBool::new(false))
        .expect_err("unwired dispatch must return error");
    assert!(
        matches!(err, CheckRunnerError::UnwiredDispatch(_)),
        "expected UnwiredDispatch, got {err:?}"
    );
    assert!(layer.committed_conclusions().is_empty());
    let parent_id = layer
        .machine()
        .job_ids()
        .into_iter()
        .find(|id| layer.machine().children(*id).is_some())
        .expect("checking parent present");
    assert!(
        matches!(layer.terminal(parent_id), Some(TerminalState::Cancelled(_))),
        "checking parent must be cancelled on unwired dispatch, got {:?}",
        layer.terminal(parent_id)
    );
    assert!(layer.shutdown().is_empty());

    handoff.close().expect("close handoff");
    dir.cleanup().expect("cleanup");
}

#[test]
fn exit_zero_with_rejects_stdout_still_accepts_and_commits() {
    let _guard = lock_subprocess_tests();
    let mut dir = test_handoff_dir("exit0-rejects-stdout");
    let handoff = make_sealed_handoff(dir.path());
    let cr_ok = write_fake_checker(
        &dir.path().join("cr-exit0-rejects"),
        "#!/bin/sh\necho 'con-ron: accepted 1 declarations in 1ms'\necho 'note: rejects nothing on exit 0'\nexit 0\n",
    );
    let par_ok = write_fake_checker(
        &dir.path().join("par-exit0-rejects"),
        "#!/bin/sh\necho 'Quotient post-check rejects text ignored on exit 0'\nexit 0\n",
    );

    let (mut layer, dispatch, session) = make_layer(ManualClock::new(0));
    let options = make_options(dir.path(), real_worker_bin());
    let binaries = CheckerBinaries {
        con_ron: cr_ok,
        leanchecker_paranoid: par_ok,
    };
    let req = CheckRunRequest {
        session,
        versions: Versions::new(1, 0, 0),
        handoff: &handoff,
        binaries: &binaries,
        options: &options,
    };
    let out = run_dual_check(&mut layer, &dispatch, &req, &AtomicBool::new(false)).expect("run");
    let CheckRunOutcome::Synthesized(report) = out else {
        panic!("expected Synthesized, got {out:?}");
    };
    assert_eq!(report.synthesis.con_ron(), ConRonOutcome::Accepted);
    assert_eq!(
        report.synthesis.leanchecker_paranoid(),
        ParanoidOutcome::Accepted
    );
    assert_eq!(report.synthesis.verdict(), CombinedVerdict::Accepted);
    assert!(report.synthesis.is_accepted());
    assert!(report.conclusion_committed);
    assert_eq!(layer.committed_conclusions(), &[report.parent_job_id]);
    assert!(layer.shutdown().is_empty());

    handoff.close().expect("close handoff");
    dir.cleanup().expect("cleanup");
}

#[test]
fn cancel_between_checkers_never_launches_second_checker() {
    let _guard = lock_subprocess_tests();
    let mut dir = test_handoff_dir("cancel-between");
    let handoff = make_sealed_handoff(dir.path());
    let par_marker = dir.path().join("par.launched");
    let cr_ok = write_fake_checker(&dir.path().join("cr-ok"), "#!/bin/sh\nexit 0\n");
    let par_mark = write_fake_checker(
        &dir.path().join("par-mark"),
        &format!("#!/bin/sh\necho hit > '{}'\nexit 0\n", par_marker.display()),
    );

    // 1. Child 1 accepted cleanly; cancel flips at child 1 terminal -> Cancelled, 0 launches of child 2.
    {
        let _ = fs::remove_file(&par_marker);
        let (mut layer, dispatch, session) = make_layer(ManualClock::new(0));
        let options = make_options(dir.path(), real_worker_bin());
        let binaries = CheckerBinaries {
            con_ron: cr_ok.clone(),
            leanchecker_paranoid: par_mark.clone(),
        };
        let req = CheckRunRequest {
            session,
            versions: Versions::new(1, 0, 0),
            handoff: &handoff,
            binaries: &binaries,
            options: &options,
        };
        let cancel = AtomicBool::new(false);
        let out =
            run_dual_check_with_hook(&mut layer, &dispatch, &req, &cancel, |l, checker, jid| {
                if checker == CheckerKind::ConRon && l.terminal(jid).is_some() {
                    cancel.store(true, Ordering::Release);
                }
            })
            .expect("cancel after child 1 accepted");
        assert!(matches!(
            &out,
            CheckRunOutcome::Cancelled { cleanup_errors, .. } if cleanup_errors.is_empty()
        ));
        assert!(!par_marker.exists(), "second checker must never launch");
        assert!(layer.committed_conclusions().is_empty());
        assert!(layer.shutdown().is_empty());
    }

    // 2. Child 1 succeeded at job layer with missing result.json (converging P);
    //    cancel flips at child 1 terminal -> Cancelled, 0 launches of child 2.
    {
        let _ = fs::remove_file(&par_marker);
        let wrapper = write_wrapper_script(
            &dir.path().join("omit-c1-result.sh"),
            &format!(
                "#!/bin/sh\n\
                 checker=''\nproof_sha=''\nprev=''\n\
                 for a in \"$@\"; do\n\
                   if [ \"$prev\" = '--checker' ]; then checker=\"$a\"; fi\n\
                   if [ \"$prev\" = '--proof-sha256' ]; then proof_sha=\"$a\"; fi\n\
                   prev=\"$a\"\n\
                 done\n\
                 if [ \"$checker\" = 'con-ron' ]; then\n\
                   printf 'final check_accepted digest=%s\\n' \"$proof_sha\" > \"$KRINO_REPORT_FILE\"\n\
                   exit 0\n\
                 fi\n\
                 exec '{}' \"$@\"\n",
                real_worker_bin().display()
            ),
        );
        let (mut layer, dispatch, session) = make_layer(ManualClock::new(0));
        let options = make_options(dir.path(), wrapper);
        let binaries = CheckerBinaries {
            con_ron: cr_ok,
            leanchecker_paranoid: par_mark,
        };
        let req = CheckRunRequest {
            session,
            versions: Versions::new(1, 0, 0),
            handoff: &handoff,
            binaries: &binaries,
            options: &options,
        };
        let cancel = AtomicBool::new(false);
        let out =
            run_dual_check_with_hook(&mut layer, &dispatch, &req, &cancel, |l, checker, jid| {
                if checker == CheckerKind::ConRon && l.terminal(jid).is_some() {
                    cancel.store(true, Ordering::Release);
                }
            })
            .expect("cancel after child 1 bad result");
        assert!(matches!(
            &out,
            CheckRunOutcome::Cancelled { cleanup_errors, .. } if cleanup_errors.is_empty()
        ));
        assert!(!par_marker.exists(), "second checker must never launch");
        assert!(layer.committed_conclusions().is_empty());
        assert!(layer.shutdown().is_empty());
    }

    handoff.close().expect("close handoff");
    dir.cleanup().expect("cleanup");
}

#[test]
fn external_parent_cancel_returns_cancelled() {
    let _guard = lock_subprocess_tests();
    let mut dir = test_handoff_dir("external-session-cancel");
    let handoff = make_sealed_handoff(dir.path());
    let par_marker = dir.path().join("par.launched");
    let cr_ok = write_fake_checker(&dir.path().join("cr-ok"), "#!/bin/sh\nexit 0\n");
    let par_mark = write_fake_checker(
        &dir.path().join("par-mark"),
        &format!("#!/bin/sh\necho hit > '{}'\nexit 0\n", par_marker.display()),
    );
    let par_ok = write_fake_checker(&dir.path().join("par-ok"), "#!/bin/sh\nexit 0\n");

    // 1. External `cancel_session` invoked via hook at child 1 terminal returns
    //    `CheckRunOutcome::Cancelled` without submitting child 2.
    {
        let (mut layer, dispatch, session) = make_layer(ManualClock::new(0));
        let options = make_options(dir.path(), real_worker_bin());
        let binaries = CheckerBinaries {
            con_ron: cr_ok.clone(),
            leanchecker_paranoid: par_mark,
        };
        let req = CheckRunRequest {
            session,
            versions: Versions::new(1, 0, 0),
            handoff: &handoff,
            binaries: &binaries,
            options: &options,
        };
        let cancel = AtomicBool::new(false);
        let out =
            run_dual_check_with_hook(&mut layer, &dispatch, &req, &cancel, |l, checker, jid| {
                if checker == CheckerKind::ConRon && l.terminal(jid).is_some() {
                    l.cancel_session(session);
                }
            })
            .expect("hook cancel_session after child 1");
        assert!(matches!(
            &out,
            CheckRunOutcome::Cancelled { detail, cleanup_errors }
                if detail.reason == CancelReason::SessionClosed && cleanup_errors.is_empty()
        ));
        assert!(!par_marker.exists(), "second checker must never launch");
        assert!(layer.committed_conclusions().is_empty());
        assert!(layer.shutdown().is_empty());
    }

    // 2. External `cancel_session` invoked via hook at child 2 terminal returns
    //    `CheckRunOutcome::Cancelled` instead of failing commit_gate as Error.
    {
        let (mut layer, dispatch, session) = make_layer(ManualClock::new(0));
        let options = make_options(dir.path(), real_worker_bin());
        let binaries = CheckerBinaries {
            con_ron: cr_ok,
            leanchecker_paranoid: par_ok,
        };
        let req = CheckRunRequest {
            session,
            versions: Versions::new(1, 0, 0),
            handoff: &handoff,
            binaries: &binaries,
            options: &options,
        };
        let cancel = AtomicBool::new(false);
        let out =
            run_dual_check_with_hook(&mut layer, &dispatch, &req, &cancel, |l, checker, jid| {
                if checker == CheckerKind::LeanCheckerParanoid && l.terminal(jid).is_some() {
                    l.cancel_session(session);
                }
            })
            .expect("hook cancel_session after child 2");
        assert!(matches!(
            &out,
            CheckRunOutcome::Cancelled { detail, cleanup_errors }
                if detail.reason == CancelReason::SessionClosed && cleanup_errors.is_empty()
        ));
        assert!(layer.committed_conclusions().is_empty());
        assert!(layer.shutdown().is_empty());
    }

    handoff.close().expect("close handoff");
    dir.cleanup().expect("cleanup");
}

#[test]
fn cgroup_v2_dual_accept_records_peak_memory_and_commits() {
    let _guard = lock_subprocess_tests();
    let mut dir = test_handoff_dir("cgroup-v2-accept");
    let handoff = make_sealed_handoff(dir.path());
    // Brief sleep ensures HostBackend observes each active cgroup v2 scope
    // before exit rather than racing a near-instantaneous process exit.
    let cr_ok = write_fake_checker(
        &dir.path().join("cr-ok"),
        "#!/bin/sh\n/bin/sleep 0.2\nexit 0\n",
    );
    let par_ok = write_fake_checker(
        &dir.path().join("par-ok"),
        "#!/bin/sh\n/bin/sleep 0.2\nexit 0\n",
    );

    let (mut layer, dispatch, session) = make_cgroup_layer(ManualClock::new(0));
    let options = make_options(dir.path(), real_worker_bin());
    let binaries = CheckerBinaries {
        con_ron: cr_ok,
        leanchecker_paranoid: par_ok,
    };
    let req = CheckRunRequest {
        session,
        versions: Versions::new(1, 0, 0),
        handoff: &handoff,
        binaries: &binaries,
        options: &options,
    };
    let out =
        run_dual_check(&mut layer, &dispatch, &req, &AtomicBool::new(false)).expect("cgroup run");
    let CheckRunOutcome::Synthesized(report) = out else {
        panic!("expected Synthesized, got {out:?}");
    };
    assert_eq!(report.synthesis.verdict(), CombinedVerdict::Accepted);
    assert!(report.conclusion_committed);
    assert_eq!(layer.committed_conclusions(), &[report.parent_job_id]);
    for rec in [&report.con_ron, &report.leanchecker_paranoid] {
        assert!(
            matches!(
                rec.host_record.as_ref().map(|r| &r.memory_enforcement),
                Some(MemoryEnforcement::CgroupV2 { .. })
            ),
            "expected CgroupV2 enforcement, got {:?}",
            rec.host_record.as_ref().map(|r| &r.memory_enforcement)
        );
        assert!(
            rec.resource_usage.peak_memory_bytes.is_some_and(|n| n > 0),
            "expected positive cgroup v2 memory.peak, got {:?}",
            rec.resource_usage.peak_memory_bytes
        );
        assert!(rec.cleanup_errors.is_empty());
    }
    assert!(layer.shutdown().is_empty());

    handoff.close().expect("close handoff");
    dir.cleanup().expect("cleanup");
}

#[test]
fn cgroup_v2_hard_memory_limit_oom_maps_to_resource_exhausted_and_runs_second_checker() {
    let _guard = lock_subprocess_tests();
    let mut dir = test_handoff_dir("cgroup-v2-oom");
    let handoff = make_sealed_handoff(dir.path());
    let started_marker = dir.path().join("cr-oom.started");
    let hard_limit = 32 * 1024 * 1024;
    // Record a startup marker before bounded 256 MiB (64 x 4 MiB) allocation so
    // the test proves the checker launched (not pre-launch worker OOM) and caps
    // memory growth if limits were ever unenforced.
    let cr_oom = write_fake_checker(
        &dir.path().join("cr-oom"),
        &format!(
            "#!/bin/sh\n\
             echo started > '{}'\n\
             exec /usr/bin/python3 -c 'import sys\nchunks = []\nfor _ in range(64):\n    b = bytearray(4 * 1024 * 1024)\n    b[::4096] = b\"x\" * (len(b) // 4096)\n    chunks.append(b)\nsys.exit(42)\n'\n",
            started_marker.display()
        ),
    );
    let par_ok = write_fake_checker(&dir.path().join("par-ok"), "#!/bin/sh\nexit 0\n");

    let (mut layer, dispatch, session) = make_cgroup_layer(ManualClock::new(0));
    let mut options = make_options(dir.path(), real_worker_bin());
    options.budgets.con_ron = options
        .budgets
        .con_ron
        .with_memory_limits(None, Some(hard_limit));
    options.budgets.leanchecker_paranoid = options
        .budgets
        .leanchecker_paranoid
        .with_memory_limits(None, Some(128 * 1024 * 1024));
    let binaries = CheckerBinaries {
        con_ron: cr_oom,
        leanchecker_paranoid: par_ok,
    };
    let req = CheckRunRequest {
        session,
        versions: Versions::new(1, 0, 0),
        handoff: &handoff,
        binaries: &binaries,
        options: &options,
    };
    let out =
        run_dual_check(&mut layer, &dispatch, &req, &AtomicBool::new(false)).expect("cgroup oom");
    let CheckRunOutcome::Synthesized(report) = out else {
        panic!("expected Synthesized, got {out:?}");
    };
    assert!(
        started_marker.is_file(),
        "OOM checker must have started before tripping memory limit"
    );
    assert!(report.con_ron.checker_launched);
    assert!(report.leanchecker_paranoid.checker_launched);
    assert_eq!(report.synthesis.con_ron(), ConRonOutcome::ResourceExhausted);
    assert!(matches!(
        report.con_ron.host_record.as_ref().map(|r| &r.memory_enforcement),
        Some(MemoryEnforcement::CgroupV2 { soft_bytes: None, hard_bytes }) if *hard_bytes == hard_limit
    ));
    assert!(report.con_ron.exit_code.is_none());
    assert!(report.con_ron.signal.is_none());
    assert!(report.con_ron.verified_binary_sha256.is_none());
    assert_eq!(
        report.synthesis.leanchecker_paranoid(),
        ParanoidOutcome::Accepted
    );
    assert_eq!(
        report.synthesis.verdict(),
        CombinedVerdict::ResourceExhausted
    );
    assert!(report.synthesis.retryable_with_larger_budget());
    assert!(!report.conclusion_committed);
    assert!(layer.committed_conclusions().is_empty());
    assert!(layer.shutdown().is_empty());

    handoff.close().expect("close handoff");
    dir.cleanup().expect("cleanup");
}

struct RestorePermsGuard {
    root: PathBuf,
    subdir: PathBuf,
}

impl Drop for RestorePermsGuard {
    fn drop(&mut self) {
        if self.subdir.exists() {
            let _ = fs::set_permissions(&self.subdir, fs::Permissions::from_mode(0o700));
        }
        let _ = fs::remove_dir_all(&self.root);
    }
}

#[test]
fn job_scratch_cleanup_failure_propagates_across_synthesized_and_cancelled() {
    let _guard = lock_subprocess_tests();
    let mut dir = test_handoff_dir("scratch-cleanup-prop");
    let handoff = make_sealed_handoff(dir.path());
    let par_ok = write_fake_checker(&dir.path().join("par-ok"), "#!/bin/sh\nexit 0\n");

    let make_guard = |record_path: &Path| {
        let scratch = fs::read_to_string(record_path)
            .expect("read recorded scratch path")
            .trim()
            .to_owned();
        RestorePermsGuard {
            subdir: Path::new(&scratch).join("locked-subdir"),
            root: PathBuf::from(scratch),
        }
    };

    // 1. Synthesized (Accepted): con-ron locks a subdir inside $TMPDIR (0o500) and exits 0.
    {
        let scratch_rec = dir.path().join("scratch-1.txt");
        let cr_lock = write_fake_checker(
            &dir.path().join("cr-lock-1"),
            &format!(
                "#!/bin/sh\n\
                 /bin/mkdir -p \"$TMPDIR/locked-subdir\"\n\
                 echo x > \"$TMPDIR/locked-subdir/file\"\n\
                 echo \"$TMPDIR\" > '{}'\n\
                 /bin/chmod 500 \"$TMPDIR/locked-subdir\"\n\
                 exit 0\n",
                scratch_rec.display()
            ),
        );
        let (mut layer, dispatch, session) = make_layer(ManualClock::new(0));
        let options = make_options(dir.path(), real_worker_bin());
        let binaries = CheckerBinaries {
            con_ron: cr_lock,
            leanchecker_paranoid: par_ok.clone(),
        };
        let req = CheckRunRequest {
            session,
            versions: Versions::new(1, 0, 0),
            handoff: &handoff,
            binaries: &binaries,
            options: &options,
        };
        let out =
            run_dual_check(&mut layer, &dispatch, &req, &AtomicBool::new(false)).expect("run 1");
        let guard = make_guard(&scratch_rec);
        let CheckRunOutcome::Synthesized(report) = out else {
            panic!("expected Synthesized, got {out:?}");
        };
        assert_eq!(report.synthesis.verdict(), CombinedVerdict::Accepted);
        assert!(report.conclusion_committed);
        assert!(
            report
                .con_ron
                .cleanup_errors
                .iter()
                .any(|e| e.contains("job scratch cleanup failed")),
            "expected job scratch cleanup error, got {:?}",
            report.con_ron.cleanup_errors
        );
        drop(guard);
        assert!(layer.shutdown().is_empty());
    }

    // 2. Cancelled at child 1 terminal (propagated via cr_rec.cleanup_errors).
    {
        let scratch_rec = dir.path().join("scratch-2.txt");
        let cr_lock = write_fake_checker(
            &dir.path().join("cr-lock-2"),
            &format!(
                "#!/bin/sh\n\
                 /bin/mkdir -p \"$TMPDIR/locked-subdir\"\n\
                 echo x > \"$TMPDIR/locked-subdir/file\"\n\
                 echo \"$TMPDIR\" > '{}'\n\
                 /bin/chmod 500 \"$TMPDIR/locked-subdir\"\n\
                 exit 0\n",
                scratch_rec.display()
            ),
        );
        let (mut layer, dispatch, session) = make_layer(ManualClock::new(0));
        let options = make_options(dir.path(), real_worker_bin());
        let binaries = CheckerBinaries {
            con_ron: cr_lock,
            leanchecker_paranoid: par_ok.clone(),
        };
        let req = CheckRunRequest {
            session,
            versions: Versions::new(1, 0, 0),
            handoff: &handoff,
            binaries: &binaries,
            options: &options,
        };
        let cancel = AtomicBool::new(false);
        let out =
            run_dual_check_with_hook(&mut layer, &dispatch, &req, &cancel, |l, checker, jid| {
                if checker == CheckerKind::ConRon && l.terminal(jid).is_some() {
                    cancel.store(true, Ordering::Release);
                }
            })
            .expect("run 2");
        let guard = make_guard(&scratch_rec);
        assert!(
            matches!(
                &out,
                CheckRunOutcome::Cancelled { cleanup_errors, .. }
                    if cleanup_errors.iter().any(|e| e.contains("job scratch cleanup failed"))
            ),
            "expected Cancelled with job scratch cleanup error, got {out:?}"
        );
        drop(guard);
        assert!(layer.shutdown().is_empty());
    }

    // 3. Cancelled mid-run on child 1 (propagated via OneCheckerOutcome::Cancelled).
    {
        let scratch_rec = dir.path().join("scratch-3.txt");
        let ready = dir.path().join("scratch-3.ready");
        let cr_lock_hang = write_fake_checker(
            &dir.path().join("cr-lock-3"),
            &format!(
                "#!/bin/sh\n\
                 /bin/mkdir -p \"$TMPDIR/locked-subdir\"\n\
                 echo x > \"$TMPDIR/locked-subdir/file\"\n\
                 echo \"$TMPDIR\" > '{}'\n\
                 /bin/chmod 500 \"$TMPDIR/locked-subdir\"\n\
                 echo ready > '{}.tmp' && /bin/mv '{}.tmp' '{}'\n\
                 /bin/sleep 60\n",
                scratch_rec.display(),
                ready.display(),
                ready.display(),
                ready.display()
            ),
        );
        let clock = ManualClock::new(0);
        let (mut layer, dispatch, session) = make_layer(clock.clone());
        let mut options = make_options(dir.path(), real_worker_bin());
        options.budgets.con_ron = options.budgets.con_ron.with_grace_period_ns(500);
        let binaries = CheckerBinaries {
            con_ron: cr_lock_hang,
            leanchecker_paranoid: par_ok,
        };
        let req = CheckRunRequest {
            session,
            versions: Versions::new(1, 0, 0),
            handoff: &handoff,
            binaries: &binaries,
            options: &options,
        };
        let cancel = AtomicBool::new(false);
        let poll_started = Instant::now();
        let mut triggered = false;
        let mut grace_advanced = false;
        let out =
            run_dual_check_with_hook(&mut layer, &dispatch, &req, &cancel, |l, checker, jid| {
                assert!(
                    poll_started.elapsed() < Duration::from_secs(30),
                    "scratch cleanup mid-run cancel poll exceeded 30s"
                );
                if checker != CheckerKind::ConRon {
                    return;
                }
                if !triggered && ready.is_file() {
                    cancel.store(true, Ordering::Release);
                    triggered = true;
                } else if triggered
                    && !grace_advanced
                    && matches!(l.machine().phase(jid), Some(JobPhase::Stopping { .. }))
                {
                    clock.advance_ns(500);
                    grace_advanced = true;
                }
            })
            .expect("run 3");
        let guard = make_guard(&scratch_rec);
        assert!(
            matches!(
                &out,
                CheckRunOutcome::Cancelled { cleanup_errors, .. }
                    if cleanup_errors.iter().any(|e| e.contains("job scratch cleanup failed"))
            ),
            "expected Cancelled with job scratch cleanup error, got {out:?}"
        );
        drop(guard);
        assert!(layer.shutdown().is_empty());
    }

    handoff.close().expect("close handoff");
    dir.cleanup().expect("cleanup");
}

#[test]
fn single_checker_external_cancel_returns_cancelled() {
    let _guard = lock_subprocess_tests();
    let mut dir = test_handoff_dir("single-ext-cancel");
    let handoff = make_sealed_handoff(dir.path());
    let pid_file = dir.path().join("single-ext.pid");
    let cr_hang = write_fake_checker(
        &dir.path().join("cr-hang"),
        &format!(
            "#!/bin/sh\n\
             trap '' TERM\n\
             echo $$ > '{}.tmp' && /bin/mv '{}.tmp' '{}'\n\
             /bin/sleep 60\n",
            pid_file.display(),
            pid_file.display(),
            pid_file.display()
        ),
    );

    let clock = ManualClock::new(0);
    let (mut layer, dispatch, session) = make_layer(clock.clone());
    let staging = dir.path().join("staging");
    fs::create_dir_all(&staging).expect("create staging");
    let opts = SingleCheckOptions {
        worker_bin: real_worker_bin(),
        budget: CheckerBudget::con_ron_default().with_grace_period_ns(500),
        staging_parent: Some(staging),
    };
    let req = SingleCheckRequest {
        session,
        versions: Versions::new(1, 0, 0),
        handoff: &handoff,
        checker: CheckerKind::ConRon,
        binary: &cr_hang,
        options: &opts,
    };
    let cancel = AtomicBool::new(false);
    let poll_started = Instant::now();
    let mut live_pid: Option<u32> = None;
    let mut grace_advanced = false;
    let out = run_single_checker_with_hook(&mut layer, &dispatch, &req, &cancel, |l, _, jid| {
        assert!(
            poll_started.elapsed() < Duration::from_secs(30),
            "single_checker_external_cancel poll exceeded 30s"
        );
        if live_pid.is_none()
            && let Ok(text) = fs::read_to_string(&pid_file)
            && let Ok(pid) = text.trim().parse::<u32>()
        {
            assert!(
                is_pid_alive(pid),
                "checker {pid} must be alive before external cancel"
            );
            live_pid = Some(pid);
            l.cancel_session(session);
        } else if live_pid.is_some()
            && !grace_advanced
            && matches!(l.machine().phase(jid), Some(JobPhase::Stopping { .. }))
        {
            clock.advance_ns(500);
            grace_advanced = true;
        }
    })
    .expect("single external cancel run");

    assert!(
        matches!(
            &out,
            SingleCheckOutcome::Cancelled { detail, cleanup_errors }
                if detail.reason == CancelReason::SessionClosed && cleanup_errors.is_empty()
        ),
        "expected Cancelled(SessionClosed), got {out:?}"
    );
    assert!(layer.committed_conclusions().is_empty());
    let pid = live_pid.expect("live checker PID recorded");
    let wait_until = Instant::now() + Duration::from_secs(2);
    while is_pid_alive(pid) && Instant::now() < wait_until {
        std::thread::sleep(Duration::from_millis(10));
    }
    assert!(
        !is_pid_alive(pid),
        "live checker pid {pid} survived external cancel teardown"
    );
    assert!(layer.shutdown().is_empty());

    handoff.close().expect("close handoff");
    dir.cleanup().expect("cleanup");
}
