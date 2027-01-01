//! Linux integration tests for managed Lean host execution: `Lean.runMain`
//! interpreted execution on all six frozen samples without `.lean` sources,
//! `lean --run <source>` fallback, clean user argv forwarding, cancellation
//! and time-budget teardown of non-terminating programs (both `ManualClock`
//! and `HostMonotonicClock`), panic policies, over-cap panic flood counting,
//! exit-0 stderr heuristic counterexamples, and deterministic deadline-vs-abort
//! races.

#![cfg(target_os = "linux")]
#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::fs;
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::sync::{Mutex, MutexGuard, PoisonError};
use std::time::{Duration, Instant};

// Serialize non-ignored tests that spawn subprocesses in this test binary:
// concurrent fork()/exec() across threads can briefly inherit another child's
// stdout/stderr pipe write end (causing fallback-mode teardown to see open
// pipes) or an open writable fd to a freshly written mock script (causing
// ETXTBSY).
static SUBPROCESS_TEST_LOCK: Mutex<()> = Mutex::new(());

fn lock_subprocess_tests() -> MutexGuard<'static, ()> {
    SUBPROCESS_TEST_LOCK
        .lock()
        .unwrap_or_else(PoisonError::into_inner)
}

use krino_build::{
    BuildError, CompileOutcome, CompileRequest, CompileSeverity, ExitReason, HostCompileOptions,
    HostRunOptions, PanicCount, PanicPolicy, PinnedToolchain, ProgramDigests, RunAdmissionPolicy,
    RunMode, RunRequest, RunStage, compile_host, create_run_backend, elaborate_unit_for_interpret,
    finalize_run_record, parse_json_lenient, prepare_run_command, run_host, sha256_bytes,
    sha256_hex, submit_prepared_run, submit_run_job,
};
use krino_job::{
    BudgetKind, CancelAck, CancelDetail, CancelReason, CgroupPolicy, ExhaustionDetail,
    FailureReason, HandoffDir, HostBackend, HostCommandSpec, HostMonotonicClock, JobBudget,
    JobClock, JobLayer, JobPhase, ManualClock, OutputLimits, SnapshotDigest, StopCause,
    StreamLimit, TeardownScope, TerminalState,
};

struct LeanPins {
    version: String,
    commit: String,
    pkg_sha: String,
    programs: BTreeMap<String, String>,
    files: BTreeMap<String, String>,
}

fn parse_lean_toml_pins() -> LeanPins {
    let lock_path = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../toolchain/lean.toml");
    let text = fs::read_to_string(&lock_path).expect("read toolchain/lean.toml");
    let (mut section, mut version, mut commit, mut pkg_sha) =
        (String::new(), String::new(), String::new(), String::new());
    let (mut programs, mut files) = (BTreeMap::new(), BTreeMap::new());
    for raw in text.lines() {
        let line = raw.trim();
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        if line.starts_with('[') && line.ends_with(']') {
            section = line[1..line.len() - 1].to_owned();
            continue;
        }
        let Some((k, v)) = line.split_once('=') else {
            continue;
        };
        let (key, val) = (k.trim().trim_matches('"'), v.trim().trim_matches('"'));
        match (section.as_str(), key) {
            ("", "version") => version = val.to_owned(),
            ("", "commit") => commit = val.to_owned(),
            ("package", "sha256") => pkg_sha = val.to_owned(),
            ("programs", name) => {
                programs.insert(name.to_owned(), val.to_owned());
            }
            ("files", rel) => {
                files.insert(rel.to_owned(), val.to_owned());
            }
            _ => {}
        }
    }
    LeanPins {
        version,
        commit,
        pkg_sha,
        programs,
        files,
    }
}

fn load_pinned_toolchain() -> PinnedToolchain {
    let dir = PathBuf::from(
        std::env::var_os("KRINO_LEAN_TOOLCHAIN_DIR")
            .expect("KRINO_LEAN_TOOLCHAIN_DIR must be set to an unpacked pinned Lean toolchain"),
    );
    assert!(
        !dir.as_os_str().is_empty(),
        "KRINO_LEAN_TOOLCHAIN_DIR must not be empty"
    );
    let pins = parse_lean_toml_pins();
    let expected = ProgramDigests {
        lean: pins.programs["lean"].clone(),
        leanc: pins.programs["leanc"].clone(),
        clang: pins.programs["clang"].clone(),
        ld_lld: pins.programs["ld.lld"].clone(),
    };
    PinnedToolchain::load(
        &dir,
        pins.version,
        pins.commit,
        Vec::new(),
        pins.pkg_sha,
        &expected,
        &pins.files["include/lean/config.h"],
    )
    .expect("load pinned Lean toolchain")
}

fn corpus_build_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../corpus/build")
}

struct CorpusCase {
    tag: String,
    file: String,
    exit: i32,
    args: Vec<String>,
    stdin: Option<Vec<u8>>,
    expected_stdout: String,
}

fn parse_str(raw: &str) -> String {
    parse_json_lenient(raw)
        .expect("toml string")
        .as_str()
        .expect("str")
        .to_owned()
}

fn parse_str_array(raw: &str) -> Vec<String> {
    parse_json_lenient(raw)
        .expect("toml array")
        .as_array()
        .expect("arr")
        .iter()
        .map(|v| v.as_str().expect("str").to_owned())
        .collect()
}

fn load_corpus_cases() -> Vec<CorpusCase> {
    let manifest = fs::read_to_string(corpus_build_dir().join("corpus.toml"))
        .expect("read corpus/build/corpus.toml");
    let mut cases = Vec::new();
    let (mut tag, mut exit, mut args, mut stdin, mut out) =
        (String::new(), None, Vec::new(), None, String::new());
    let flush = |tag: &mut String,
                 exit: &mut Option<i32>,
                 args: &mut Vec<String>,
                 stdin: &mut Option<Vec<u8>>,
                 out: &mut String,
                 cases: &mut Vec<CorpusCase>| {
        if !tag.is_empty() {
            let name = std::mem::take(tag);
            cases.push(CorpusCase {
                file: format!("{name}.lean"),
                tag: name,
                exit: exit.take().expect("exit"),
                args: std::mem::take(args),
                stdin: stdin.take(),
                expected_stdout: std::mem::take(out),
            });
        }
    };
    for raw in manifest.lines() {
        let line = raw.trim();
        if line == "[[case]]" {
            flush(
                &mut tag, &mut exit, &mut args, &mut stdin, &mut out, &mut cases,
            );
        } else if let Some(rest) = line.strip_prefix("name = ") {
            tag = parse_str(rest);
        } else if let Some(rest) = line.strip_prefix("exit = ") {
            exit = Some(rest.parse().expect("exit"));
        } else if let Some(rest) = line.strip_prefix("args = ") {
            args = parse_str_array(rest);
        } else if let Some(rest) = line.strip_prefix("stdin = ") {
            stdin = Some(parse_str(rest).into_bytes());
        } else if let Some(rest) = line.strip_prefix("expected_stdout = ") {
            out = parse_str(rest);
        }
    }
    flush(
        &mut tag, &mut exit, &mut args, &mut stdin, &mut out, &mut cases,
    );
    cases
}

fn compile_sample_to(
    tc: &PinnedToolchain,
    source_path: &str,
    src: &[u8],
    out_bin: &Path,
) -> String {
    let req = CompileRequest::new(source_path, src.to_vec(), JobBudget::new(2, 500), out_bin);
    match compile_host(
        tc,
        &req,
        &HostCompileOptions::default(),
        ManualClock::new(0),
    )
    .expect("compile_host")
    {
        CompileOutcome::Built { record, .. } => record.manifest_sha256,
        other => panic!("expected Built for {source_path}, got {other:?}"),
    }
}

fn drain_until<C: JobClock, P: FnMut(&mut JobLayer<HostBackend, C>) -> bool>(
    layer: &mut JobLayer<HostBackend, C>,
    timeout: Duration,
    mut pred: P,
) {
    let dl = Instant::now() + timeout;
    while Instant::now() < dl {
        if pred(layer) {
            return;
        }
        let _ = layer.poll_backend();
        if pred(layer) {
            return;
        }
        let _ = layer.wait_one_event();
    }
    let _ = layer.poll_backend();
    assert!(pred(layer), "condition not satisfied within {timeout:?}");
}

fn is_pid_alive(pid: u32) -> bool {
    match fs::read_to_string(format!("/proc/{pid}/stat")) {
        Ok(content) => {
            let state = content
                .rsplit_once(')')
                .and_then(|(_, rest)| rest.split_whitespace().next());
            state != Some("Z")
        }
        Err(_) => false,
    }
}

fn assert_no_core_files(dir: &Path) {
    let found: Vec<_> = fs::read_dir(dir)
        .expect("read dir")
        .filter_map(Result::ok)
        .filter(|e| e.file_name().to_string_lossy().starts_with("core"))
        .collect();
    assert!(
        found.is_empty(),
        "unexpected core files in {}: {found:?}",
        dir.display()
    );
}

fn wrap_spec_with_shell(spec: &mut HostCommandSpec, script: &str, extra_prefix: &[String]) {
    let mut args = vec!["-c".to_owned(), script.to_owned(), "krino-wrap".to_owned()];
    args.extend(extra_prefix.iter().cloned());
    args.push(spec.program.to_string_lossy().into_owned());
    args.append(&mut spec.args);
    spec.program = PathBuf::from("/bin/sh");
    spec.args = args;
}

const SIGABRT: i32 = 6;

const SPIN_LEAN_SRC: &str = concat!(
    "partial def spin : IO Unit := do\n",
    "  IO.sleep 20\n",
    "  spin\n",
    "\n",
    "def main (args : List String) : IO Unit := do\n",
    "  if let ready :: _ := args then\n",
    "    let p : System.FilePath := ready\n",
    "    IO.FS.writeFile p \"ready\\n\"\n",
    "  spin\n",
);

#[test]
#[ignore = "requires pinned Lean toolchain"]
fn approach_a_runs_all_six_frozen_samples_without_lean_sources_and_matches_native() {
    let tc = load_pinned_toolchain();
    let corpus = corpus_build_dir();
    let cases = load_corpus_cases();
    assert_eq!(cases.len(), 6);
    let mut work = HandoffDir::new("host-run-all-six").expect("handoff");
    let olean_dir = work.path().join("oleans_only");
    fs::create_dir(&olean_dir).expect("mkdir oleans_only");

    let run_opts = HostRunOptions::default();
    let allow_native = RunAdmissionPolicy::default().with_allow_native_run(true);

    for case in &cases {
        let src = fs::read(corpus.join(&case.file)).expect("read sample");
        let mod_name = format!("Sample_{}", case.tag);
        let written = elaborate_unit_for_interpret(
            &tc,
            &mod_name,
            &src,
            JobBudget::new(2, 500),
            &olean_dir,
            &run_opts,
            ManualClock::new(0),
        )
        .expect("elaborate_unit_for_interpret");
        if case.tag == "mod_private" {
            assert!(
                written.iter().any(|p| p.to_string_lossy().ends_with(".ir")),
                "mod_private must produce .ir artifact"
            );
        }
        // Assert ZERO .lean source files exist anywhere in olean_dir.
        for entry in fs::read_dir(&olean_dir).expect("read olean_dir") {
            let p = entry.expect("entry").path();
            assert_ne!(
                p.extension().and_then(|e| e.to_str()),
                Some("lean"),
                "olean_dir must contain zero .lean files: {}",
                p.display()
            );
        }

        let mut req = RunRequest::new(
            RunMode::InterpretedRunMain {
                module_name: mod_name,
                olean_dir: olean_dir.clone(),
                extra_lean_paths: Vec::new(),
            },
            JobBudget::new(2, 500),
        )
        .with_args(case.args.clone());
        if let Some(stdin) = &case.stdin {
            req = req.with_initial_stdin(stdin.clone());
        }
        let rec = run_host(Some(&tc), &req, &run_opts, ManualClock::new(0)).expect("run_host");
        assert!(rec.non_terminal_output);
        assert!(!rec.may_submit_conclusion);
        assert_eq!(rec.merged_stages, vec![RunStage::Interpret]);
        let stdout = rec.stdout.as_ref().expect("stdout").head.as_str();
        assert_eq!(
            stdout, case.expected_stdout,
            "stdout mismatch for {}",
            case.tag
        );

        match case.tag.as_str() {
            "uncaught_io" => {
                assert!(
                    matches!(&rec.exit, ExitReason::UncaughtException { message } if message.contains("boom_io")),
                    "expected UncaughtException for uncaught_io, got {:?}",
                    rec.exit
                );
            }
            "panic_multi" => {
                assert_eq!(rec.exit, ExitReason::Exited(0));
                assert_eq!(
                    rec.panic_count,
                    PanicCount {
                        count: 3,
                        complete: true,
                    }
                );
            }
            _ => {
                assert_eq!(
                    rec.exit,
                    ExitReason::Exited(case.exit),
                    "exit for {}",
                    case.tag
                );
            }
        }

        // Compare fib_args stdout byte-for-byte against native compiled binary,
        // and verify default RunAdmissionPolicy refuses native while allow_native permits it.
        if case.tag == "fib_args" {
            let bin_path = work.path().join("fib_args_bin");
            let manifest_sha = compile_sample_to(&tc, &case.file, &src, &bin_path);
            let denied_req = RunRequest::new(
                RunMode::NativeCompiled {
                    binary_path: bin_path.clone(),
                    manifest_sha256: Some(manifest_sha),
                },
                JobBudget::new(2, 500),
            )
            .with_args(case.args.clone());
            let denied = run_host(None, &denied_req, &run_opts, ManualClock::new(0)).expect("deny");
            assert!(matches!(denied.exit, ExitReason::LaunchRefused { .. }));
            assert_eq!(denied.teardown_scope, None);
            assert_eq!(denied.binary_sha256, None);

            let native_req = denied_req.with_admission(allow_native);
            let native_rec =
                run_host(None, &native_req, &run_opts, ManualClock::new(0)).expect("native run");
            assert_eq!(native_rec.exit, ExitReason::Exited(0));
            assert_eq!(native_rec.merged_stages, vec![RunStage::NativeRun]);
            assert!(native_rec.teardown_scope.is_some());
            assert_eq!(
                native_rec.binary_sha256,
                Some(sha256_hex(&fs::read(&bin_path).expect("read bin")))
            );
            assert_eq!(
                native_rec.stdout.as_ref().expect("native stdout").head,
                rec.stdout.as_ref().expect("interp stdout").head
            );

            // Restricted mode refuses both native and interpreted.
            let restricted = RunAdmissionPolicy::default()
                .with_restricted_mode(true)
                .with_allow_native_run(true);
            let ref_nat = run_host(
                None,
                &native_req.with_admission(restricted),
                &run_opts,
                ManualClock::new(0),
            )
            .expect("restricted native");
            assert!(matches!(ref_nat.exit, ExitReason::LaunchRefused { .. }));
            let ref_int = run_host(
                Some(&tc),
                &req.with_admission(restricted),
                &run_opts,
                ManualClock::new(0),
            )
            .expect("restricted interp");
            assert!(matches!(ref_int.exit, ExitReason::LaunchRefused { .. }));
        }
    }

    work.cleanup().expect("cleanup");
}

#[test]
#[ignore = "requires pinned Lean toolchain"]
fn clean_user_argv_across_native_approach_a_and_lean_run_fallback_plus_missing_extern() {
    let tc = load_pinned_toolchain();
    let mut work = HandoffDir::new("host-run-argv").expect("handoff");
    let olean_dir = work.path().join("oleans");
    fs::create_dir(&olean_dir).expect("mkdir");
    let run_opts = HostRunOptions::default();

    let echo_src =
        b"def main (args : List String) : IO Unit := IO.println (String.intercalate \"|\" args)\n";
    let user_args = vec![
        "alpha".to_owned(),
        "--".to_owned(),
        "-j".to_owned(),
        "9".to_owned(),
        "--memory".to_owned(),
        "1".to_owned(),
    ];
    let expected = "alpha|--|-j|9|--memory|1\n";
    let budget = JobBudget::new(2, 500)
        .with_memory_limits(None, Some(2048 * 1024 * 1024))
        .with_max_heartbeats(Some(200_000));

    // 1. Native compiled path.
    let bin = work.path().join("echo_args");
    let _ = compile_sample_to(&tc, "echo_args.lean", echo_src, &bin);
    let nat_req = RunRequest::new(
        RunMode::NativeCompiled {
            binary_path: bin,
            manifest_sha256: None,
        },
        budget,
    )
    .with_args(user_args.clone())
    .with_admission(RunAdmissionPolicy::default().with_allow_native_run(true));
    let nat = run_host(None, &nat_req, &run_opts, ManualClock::new(0)).expect("native");
    assert_eq!(
        nat.exit,
        ExitReason::Exited(0),
        "native failed: stdout={:?} stderr={:?}",
        nat.stdout.as_ref().map(|s| s.head.as_str()),
        nat.stderr.as_ref().map(|s| s.head.as_str())
    );
    assert_eq!(nat.stdout.as_ref().expect("out").head, expected);

    // 2. Approach A (`Lean.runMain`) path.
    elaborate_unit_for_interpret(
        &tc,
        "EchoArgs",
        echo_src,
        budget,
        &olean_dir,
        &run_opts,
        ManualClock::new(0),
    )
    .expect("elab EchoArgs");
    let app_a_req = RunRequest::new(
        RunMode::InterpretedRunMain {
            module_name: "EchoArgs".to_owned(),
            olean_dir: olean_dir.clone(),
            extra_lean_paths: Vec::new(),
        },
        budget,
    )
    .with_args(user_args.clone());
    let app_a = run_host(Some(&tc), &app_a_req, &run_opts, ManualClock::new(0)).expect("app A");
    assert_eq!(
        app_a.exit,
        ExitReason::Exited(0),
        "Approach A failed: stdout={:?} stderr={:?}",
        app_a.stdout.as_ref().map(|s| s.head.as_str()),
        app_a.stderr.as_ref().map(|s| s.head.as_str())
    );
    assert_eq!(app_a.stdout.as_ref().expect("out").head, expected);

    // 3. Fallback `lean --run <source>` path (records merged_stages = [Elaborate, Interpret]).
    let fb_req = RunRequest::new(
        RunMode::InterpretedSource {
            source_path: "echo_args.lean".to_owned(),
            source_bytes: echo_src.to_vec(),
            extra_lean_paths: Vec::new(),
        },
        budget,
    )
    .with_args(user_args);
    let fb = run_host(Some(&tc), &fb_req, &run_opts, ManualClock::new(0)).expect("fallback");
    assert_eq!(
        fb.exit,
        ExitReason::Exited(0),
        "fallback failed: stdout={:?} stderr={:?}",
        fb.stdout.as_ref().map(|s| s.head.as_str()),
        fb.stderr.as_ref().map(|s| s.head.as_str())
    );
    assert_eq!(
        fb.merged_stages,
        vec![RunStage::Elaborate, RunStage::Interpret]
    );
    assert_eq!(fb.stdout.as_ref().expect("out").head, expected);

    // 4. Missing @[extern] under Approach A exits 1 cleanly (not SIGABRT) with exact symbol error.
    let ext_src = concat!(
        "@[extern \"krino_missing_interp_sym\"]\n",
        "opaque missingFn : UInt32 → UInt32\n",
        "def main : IO Unit := IO.println (missingFn 1)\n",
    );
    elaborate_unit_for_interpret(
        &tc,
        "MissingExtern",
        ext_src.as_bytes(),
        JobBudget::new(1, 500),
        &olean_dir,
        &run_opts,
        ManualClock::new(0),
    )
    .expect("elab MissingExtern");
    let ext_req = RunRequest::new(
        RunMode::InterpretedRunMain {
            module_name: "MissingExtern".to_owned(),
            olean_dir,
            extra_lean_paths: Vec::new(),
        },
        JobBudget::new(1, 500),
    );
    let ext_rec = run_host(Some(&tc), &ext_req, &run_opts, ManualClock::new(0)).expect("ext run");
    assert_eq!(ext_rec.exit, ExitReason::Exited(1));
    assert_eq!(ext_rec.termination_signal, None);
    let ext_err = ext_rec
        .stderr
        .as_ref()
        .expect("stderr")
        .render_with_marker();
    assert!(
        ext_err
            .contains("Could not find native implementation of external declaration 'missingFn'"),
        "expected missing extern diagnostic in stderr: {ext_err:?}"
    );

    work.cleanup().expect("cleanup");
}

#[test]
#[ignore = "requires pinned Lean toolchain"]
fn compiled_infinite_loop_ignoring_sigterm_and_setsid_cancelled_via_manual_clock() {
    let tc = load_pinned_toolchain();
    let mut work = HandoffDir::new("host-run-spin-cancel").expect("handoff");
    let bin = work.path().join("spin_bin");
    let _ = compile_sample_to(&tc, "spin.lean", SPIN_LEAN_SRC.as_bytes(), &bin);
    let ready_file = work.path().join("ready");
    let gc_pid_file = work.path().join("grandchild.pid");

    let clock = ManualClock::new(0);
    let opts = HostRunOptions {
        cgroup_policy: CgroupPolicy::RequireSystemdUserScope,
        ..HostRunOptions::default()
    };
    let req = RunRequest::new(
        RunMode::NativeCompiled {
            binary_path: bin,
            manifest_sha256: None,
        },
        JobBudget::new(1, 500),
    )
    .with_args([ready_file.to_string_lossy().into_owned()])
    .with_admission(RunAdmissionPolicy::default().with_allow_native_run(true));

    let (backend, slot) = create_run_backend(&clock, &opts).expect("backend");
    let mut layer = JobLayer::new(backend, clock.clone());
    let session = layer.open_session().expect("session");
    let mut prep = prepare_run_command(None, &req, &opts).expect("prepare");
    wrap_spec_with_shell(
        prep.spec_mut_unchecked(),
        r#"trap "" TERM; setsid /bin/sleep 60 </dev/null >/dev/null 2>&1 & echo $! > "$1"; shift; exec "$@""#,
        &[gc_pid_file.to_string_lossy().into_owned()],
    );
    let mut pending = submit_prepared_run(&mut layer, &slot, session, prep).expect("submit");
    let job = pending.job_id;

    drain_until(&mut layer, Duration::from_secs(10), |l| {
        l.machine().phase(job) == Some(JobPhase::Running)
            && ready_file.is_file()
            && fs::read_to_string(&gc_pid_file)
                .ok()
                .and_then(|s| s.trim().parse::<u32>().ok())
                .is_some()
    });
    let gc_pid: u32 = fs::read_to_string(&gc_pid_file)
        .expect("read gc pid")
        .trim()
        .parse()
        .expect("u32 pid");
    assert!(
        is_pid_alive(gc_pid),
        "setsid grandchild must be alive before cancel"
    );

    assert_eq!(
        layer.cancel(job, CancelReason::UserStop),
        CancelAck::Requested
    );
    clock.advance_ns(500);
    layer.tick_clock();
    drain_until(&mut layer, Duration::from_secs(10), |l| {
        l.terminal(job).is_some()
    });

    let rec = finalize_run_record(&mut layer, &mut pending).expect("finalize");
    assert_eq!(rec.exit, ExitReason::Stopped(CancelReason::UserStop));
    assert_eq!(
        rec.terminal,
        Some(TerminalState::Cancelled(CancelDetail {
            reason: CancelReason::UserStop,
            forced: true,
            budget_note: None,
        }))
    );
    assert_eq!(
        rec.teardown_scope,
        Some(TeardownScope::ProcessTreeConfirmed)
    );
    assert!(
        !is_pid_alive(gc_pid),
        "setsid grandchild {gc_pid} survived cgroup.kill"
    );
    assert!(layer.shutdown().is_empty());
    work.cleanup().expect("cleanup");
}

#[test]
#[ignore = "requires pinned Lean toolchain"]
fn compiled_infinite_loop_time_budget_exhausted_via_manual_clock() {
    let tc = load_pinned_toolchain();
    let mut work = HandoffDir::new("host-run-spin-budget").expect("handoff");
    let bin = work.path().join("spin_bin");
    let _ = compile_sample_to(&tc, "spin.lean", SPIN_LEAN_SRC.as_bytes(), &bin);
    let ready_file = work.path().join("ready");

    let clock = ManualClock::new(0);
    let opts = HostRunOptions {
        cgroup_policy: CgroupPolicy::RequireSystemdUserScope,
        ..HostRunOptions::default()
    };
    let req = RunRequest::new(
        RunMode::NativeCompiled {
            binary_path: bin,
            manifest_sha256: None,
        },
        JobBudget::new(1, 500).with_time_limit_ns(Some(1_000)),
    )
    .with_args([ready_file.to_string_lossy().into_owned()])
    .with_admission(RunAdmissionPolicy::default().with_allow_native_run(true));

    let (backend, slot) = create_run_backend(&clock, &opts).expect("backend");
    let mut layer = JobLayer::new(backend, clock.clone());
    let session = layer.open_session().expect("session");
    let mut prep = prepare_run_command(None, &req, &opts).expect("prepare");
    wrap_spec_with_shell(prep.spec_mut_unchecked(), r#"trap "" TERM; exec "$@""#, &[]);
    let mut pending = submit_prepared_run(&mut layer, &slot, session, prep).expect("submit");
    let job = pending.job_id;

    drain_until(&mut layer, Duration::from_secs(10), |l| {
        l.machine().phase(job) == Some(JobPhase::Running) && ready_file.is_file()
    });
    clock.advance_ns(1_000);
    layer.tick_clock();
    assert_eq!(
        layer.machine().phase(job),
        Some(JobPhase::Stopping {
            cause: StopCause::Budget(BudgetKind::Time),
            grace_expired: false,
        })
    );
    clock.advance_ns(500);
    layer.tick_clock();
    drain_until(&mut layer, Duration::from_secs(10), |l| {
        l.terminal(job).is_some()
    });

    let rec = finalize_run_record(&mut layer, &mut pending).expect("finalize");
    assert_eq!(rec.exit, ExitReason::BudgetExceeded(BudgetKind::Time));
    assert_eq!(
        rec.terminal,
        Some(TerminalState::ResourceExhausted(ExhaustionDetail {
            kind: BudgetKind::Time,
            forced: true,
        }))
    );
    assert_eq!(
        rec.teardown_scope,
        Some(TeardownScope::ProcessTreeConfirmed)
    );
    assert!(layer.shutdown().is_empty());
    work.cleanup().expect("cleanup");
}

#[test]
#[ignore = "requires pinned Lean toolchain"]
fn interpreted_infinite_loop_cancelled_via_manual_clock() {
    let tc = load_pinned_toolchain();
    let mut work = HandoffDir::new("host-run-interp-spin").expect("handoff");
    let olean_dir = work.path().join("oleans");
    fs::create_dir(&olean_dir).expect("mkdir");
    let ready_file = work.path().join("ready");

    let opts = HostRunOptions {
        cgroup_policy: CgroupPolicy::RequireSystemdUserScope,
        ..HostRunOptions::default()
    };
    elaborate_unit_for_interpret(
        &tc,
        "SpinMod",
        SPIN_LEAN_SRC.as_bytes(),
        JobBudget::new(1, 500),
        &olean_dir,
        &opts,
        ManualClock::new(0),
    )
    .expect("elab SpinMod");

    let clock = ManualClock::new(0);
    let req = RunRequest::new(
        RunMode::InterpretedRunMain {
            module_name: "SpinMod".to_owned(),
            olean_dir,
            extra_lean_paths: Vec::new(),
        },
        JobBudget::new(1, 500),
    )
    .with_args([ready_file.to_string_lossy().into_owned()]);

    let (backend, slot) = create_run_backend(&clock, &opts).expect("backend");
    let mut layer = JobLayer::new(backend, clock.clone());
    let session = layer.open_session().expect("session");
    let mut prep = prepare_run_command(Some(&tc), &req, &opts).expect("prepare");
    wrap_spec_with_shell(prep.spec_mut_unchecked(), r#"trap "" TERM; exec "$@""#, &[]);
    let mut pending = submit_prepared_run(&mut layer, &slot, session, prep).expect("submit");
    let job = pending.job_id;

    drain_until(&mut layer, Duration::from_secs(15), |l| {
        l.machine().phase(job) == Some(JobPhase::Running) && ready_file.is_file()
    });
    assert_eq!(
        layer.cancel(job, CancelReason::UserStop),
        CancelAck::Requested
    );
    clock.advance_ns(500);
    layer.tick_clock();
    drain_until(&mut layer, Duration::from_secs(10), |l| {
        l.terminal(job).is_some()
    });

    let rec = finalize_run_record(&mut layer, &mut pending).expect("finalize");
    assert_eq!(rec.exit, ExitReason::Stopped(CancelReason::UserStop));
    assert_eq!(
        rec.terminal,
        Some(TerminalState::Cancelled(CancelDetail {
            reason: CancelReason::UserStop,
            forced: true,
            budget_note: None,
        }))
    );
    assert_eq!(
        rec.teardown_scope,
        Some(TeardownScope::ProcessTreeConfirmed)
    );
    assert!(layer.shutdown().is_empty());
    work.cleanup().expect("cleanup");
}

#[test]
#[ignore = "requires pinned Lean toolchain"]
fn compiled_infinite_loop_time_budget_exhausted_via_host_monotonic_clock() {
    let tc = load_pinned_toolchain();
    let mut work = HandoffDir::new("host-run-real-clock").expect("handoff");
    let bin = work.path().join("spin_real");
    let _ = compile_sample_to(&tc, "spin.lean", SPIN_LEAN_SRC.as_bytes(), &bin);
    let ready_file = work.path().join("ready");

    let opts = HostRunOptions {
        cgroup_policy: CgroupPolicy::RequireSystemdUserScope,
        ..HostRunOptions::default()
    };
    let req = RunRequest::new(
        RunMode::NativeCompiled {
            binary_path: bin,
            manifest_sha256: None,
        },
        JobBudget::new(1, 300_000_000).with_time_limit_ns(Some(5_000_000_000)),
    )
    .with_args([ready_file.to_string_lossy().into_owned()])
    .with_admission(RunAdmissionPolicy::default().with_allow_native_run(true));

    let rec = run_host(None, &req, &opts, HostMonotonicClock::new()).expect("run_host");
    assert!(
        ready_file.is_file(),
        "compiled infinite loop must write ready file before time budget expires"
    );
    assert_eq!(rec.exit, ExitReason::BudgetExceeded(BudgetKind::Time));
    assert!(matches!(
        rec.terminal,
        Some(TerminalState::ResourceExhausted(ExhaustionDetail {
            kind: BudgetKind::Time,
            ..
        }))
    ));
    assert_eq!(
        rec.teardown_scope,
        Some(TeardownScope::ProcessTreeConfirmed)
    );
    work.cleanup().expect("cleanup");
}

#[test]
#[ignore = "requires pinned Lean toolchain"]
fn panic_continue_and_terminate_on_native_and_interpreted_plus_flood_and_exit0() {
    let tc = load_pinned_toolchain();
    let mut work = HandoffDir::new("host-run-panics").expect("handoff");
    let olean_dir = work.path().join("oleans");
    let core_check_dir = work.path().join("core_check");
    fs::create_dir(&olean_dir).expect("mkdir oleans");
    fs::create_dir(&core_check_dir).expect("mkdir core_check");

    let panic_src = fs::read(corpus_build_dir().join("panic_multi.lean")).expect("panic_multi");
    let panic_bin = work.path().join("panic_multi_bin");
    let _ = compile_sample_to(&tc, "panic_multi.lean", &panic_src, &panic_bin);
    elaborate_unit_for_interpret(
        &tc,
        "PanicMulti",
        &panic_src,
        JobBudget::new(1, 500),
        &olean_dir,
        &HostRunOptions::default(),
        ManualClock::new(0),
    )
    .expect("elab PanicMulti");

    let allow_native = RunAdmissionPolicy::default().with_allow_native_run(true);
    let opts = HostRunOptions {
        working_dir: Some(core_check_dir.clone()),
        ..HostRunOptions::default()
    };

    // 1. Continue & Terminate on BOTH native and interpreted paths (including arr[n]! positive case).
    for (label, mode) in [
        (
            "native",
            RunMode::NativeCompiled {
                binary_path: panic_bin.clone(),
                manifest_sha256: None,
            },
        ),
        (
            "interpreted",
            RunMode::InterpretedRunMain {
                module_name: "PanicMulti".to_owned(),
                olean_dir: olean_dir.clone(),
                extra_lean_paths: Vec::new(),
            },
        ),
    ] {
        let cont_req = RunRequest::new(mode, JobBudget::new(1, 500))
            .with_args(["both", "2"])
            .with_panic_policy(PanicPolicy::Continue)
            .with_admission(allow_native);
        let cont = run_host(Some(&tc), &cont_req, &opts, ManualClock::new(0)).expect("continue");
        assert_eq!(cont.exit, ExitReason::Exited(0), "{label} Continue exit");
        assert_eq!(
            cont.panic_count,
            PanicCount {
                count: 3,
                complete: true,
            },
            "{label} Continue panic count (2 panic! + 1 arr[n]!)"
        );

        let term_req = cont_req.with_panic_policy(PanicPolicy::Terminate);
        let term = run_host(Some(&tc), &term_req, &opts, ManualClock::new(0)).expect("terminate");
        assert_eq!(
            term.exit,
            ExitReason::Signaled {
                signal: Some(SIGABRT),
            },
            "{label} Terminate exit"
        );
        assert_eq!(term.termination_signal, Some(SIGABRT), "{label} sig");
        assert_eq!(
            term.panic_count.count, 1,
            "{label} Terminate must abort on the exact first panic"
        );
        assert!(term.panic_count.complete, "{label} complete == eof_reached");
        assert_no_core_files(&core_check_dir);
    }

    // 2. Over-retention-cap panic flood preserves full count with complete == true.
    let tiny_opts = HostRunOptions {
        output_limits: OutputLimits::new(StreamLimit::new(128), 32, 256, 8, 256, 100),
        ..HostRunOptions::default()
    };
    let flood_req = RunRequest::new(
        RunMode::NativeCompiled {
            binary_path: panic_bin,
            manifest_sha256: None,
        },
        JobBudget::new(1, 500),
    )
    .with_args(["panic", "400"])
    .with_panic_policy(PanicPolicy::Continue)
    .with_admission(allow_native);
    let flood = run_host(None, &flood_req, &tiny_opts, ManualClock::new(0)).expect("flood");
    assert_eq!(flood.exit, ExitReason::Exited(0));
    assert!(flood.stderr.as_ref().expect("stderr").truncated);
    assert_eq!(
        flood.panic_count,
        PanicCount {
            count: 400,
            complete: true,
        }
    );

    // 3. Three real-Lean exit-0 stderr heuristic counterexamples must all return Exited(0).
    let fake_src = concat!(
        "def main (args : List String) : IO Unit := do\n",
        "  match args with\n",
        "  | [msg] => IO.eprintln msg\n",
        "  | _ => pure ()\n",
    );
    let fake_bin = work.path().join("fake_stderr_exit0");
    let _ = compile_sample_to(&tc, "fake_stderr.lean", fake_src.as_bytes(), &fake_bin);
    for msg in [
        "Stack overflow detected. Aborting.",
        "INTERNAL PANIC: fake_exit0",
        "uncaught exception: fake_exit0",
    ] {
        let req = RunRequest::new(
            RunMode::NativeCompiled {
                binary_path: fake_bin.clone(),
                manifest_sha256: None,
            },
            JobBudget::new(1, 500),
        )
        .with_args([msg])
        .with_admission(allow_native);
        let rec = run_host(None, &req, &opts, ManualClock::new(0)).expect("exit0 counterexample");
        assert_eq!(
            rec.exit,
            ExitReason::Exited(0),
            "exit 0 must win for '{msg}'"
        );
    }

    work.cleanup().expect("cleanup");
}

#[test]
#[ignore = "requires pinned Lean toolchain"]
fn race_deadline_wins_before_panic_abort() {
    let tc = load_pinned_toolchain();
    let mut work = HandoffDir::new("host-run-race-deadline").expect("handoff");
    let core_dir = work.path().join("run_wd");
    fs::create_dir(&core_dir).expect("mkdir");
    let ready_file = work.path().join("ready");
    let gate_file = work.path().join("gate");

    let gated_panic_src = concat!(
        "partial def waitGate (gate : System.FilePath) : IO Unit := do\n",
        "  if ← gate.pathExists then\n",
        "    pure ()\n",
        "  else\n",
        "    IO.sleep 10\n",
        "    waitGate gate\n",
        "def main (args : List String) : IO Unit := do\n",
        "  match args with\n",
        "  | [r, g] =>\n",
        "    let rp : System.FilePath := r\n",
        "    let gp : System.FilePath := g\n",
        "    IO.FS.writeFile rp \"ready\\n\"\n",
        "    waitGate gp\n",
        "    let v : Nat := panic! \"race_deadline_first\"\n",
        "    IO.println v\n",
        "  | _ => throw (IO.userError \"bad args\")\n",
    );
    let bin = work.path().join("gated_panic");
    let _ = compile_sample_to(&tc, "gated_panic.lean", gated_panic_src.as_bytes(), &bin);

    let clock = ManualClock::new(0);
    let opts = HostRunOptions {
        working_dir: Some(core_dir.clone()),
        ..HostRunOptions::default()
    };
    let req = RunRequest::new(
        RunMode::NativeCompiled {
            binary_path: bin,
            manifest_sha256: None,
        },
        JobBudget::new(1, 60_000_000_000).with_time_limit_ns(Some(1_000_000)),
    )
    .with_args([
        ready_file.to_string_lossy().into_owned(),
        gate_file.to_string_lossy().into_owned(),
    ])
    .with_panic_policy(PanicPolicy::Terminate)
    .with_admission(RunAdmissionPolicy::default().with_allow_native_run(true));

    let (backend, slot) = create_run_backend(&clock, &opts).expect("backend");
    let mut layer = JobLayer::new(backend, clock.clone());
    let session = layer.open_session().expect("session");
    let mut prep = prepare_run_command(None, &req, &opts).expect("prepare");
    wrap_spec_with_shell(prep.spec_mut_unchecked(), r#"trap "" TERM; exec "$@""#, &[]);
    let mut pending = submit_prepared_run(&mut layer, &slot, session, prep).expect("submit");
    let job = pending.job_id;

    drain_until(&mut layer, Duration::from_secs(10), |l| {
        l.machine().phase(job) == Some(JobPhase::Running) && ready_file.is_file()
    });
    // Deadline expires first -> Stopping(Budget(Time)).
    clock.advance_ns(1_000_000);
    layer.tick_clock();
    assert_eq!(
        layer.machine().phase(job),
        Some(JobPhase::Stopping {
            cause: StopCause::Budget(BudgetKind::Time),
            grace_expired: false,
        })
    );
    // Release gate so program hits panic! -> SIGABRT inside grace window.
    fs::write(&gate_file, "go\n").expect("write gate");
    drain_until(&mut layer, Duration::from_secs(25), |l| {
        l.terminal(job).is_some()
    });

    let rec = finalize_run_record(&mut layer, &mut pending).expect("finalize");
    assert_eq!(rec.exit, ExitReason::BudgetExceeded(BudgetKind::Time));
    assert_eq!(
        rec.terminal,
        Some(TerminalState::ResourceExhausted(ExhaustionDetail {
            kind: BudgetKind::Time,
            forced: false,
        }))
    );
    assert_eq!(rec.termination_signal, Some(SIGABRT));
    assert_no_core_files(&core_dir);
    assert!(layer.shutdown().is_empty());
    work.cleanup().expect("cleanup");
}

#[test]
#[ignore = "requires pinned Lean toolchain"]
fn race_panic_abort_wins_before_deadline() {
    let tc = load_pinned_toolchain();
    let mut work = HandoffDir::new("host-run-race-abort").expect("handoff");
    let core_dir = work.path().join("run_wd");
    fs::create_dir(&core_dir).expect("mkdir");

    let panic_src = fs::read(corpus_build_dir().join("panic_multi.lean")).expect("panic_multi");
    let bin = work.path().join("panic_abort_first");
    let _ = compile_sample_to(&tc, "panic_multi.lean", &panic_src, &bin);

    let clock = ManualClock::new(0);
    let opts = HostRunOptions {
        working_dir: Some(core_dir.clone()),
        ..HostRunOptions::default()
    };
    let req = RunRequest::new(
        RunMode::NativeCompiled {
            binary_path: bin,
            manifest_sha256: None,
        },
        JobBudget::new(1, 500).with_time_limit_ns(Some(60_000_000_000)),
    )
    .with_args(["panic", "2"])
    .with_panic_policy(PanicPolicy::Terminate)
    .with_admission(RunAdmissionPolicy::default().with_allow_native_run(true));

    let (backend, slot) = create_run_backend(&clock, &opts).expect("backend");
    let mut layer = JobLayer::new(backend, clock.clone());
    let session = layer.open_session().expect("session");
    let prep = prepare_run_command(None, &req, &opts).expect("prepare");
    let mut pending = submit_prepared_run(&mut layer, &slot, session, prep).expect("submit");
    let job = pending.job_id;

    // Wait for SIGABRT terminal FIRST while ManualClock is still at 0.
    drain_until(&mut layer, Duration::from_secs(25), |l| {
        l.terminal(job).is_some()
    });
    // Now advance ManualClock past time_limit_ns; terminal must remain WorkerCrash/SIGABRT.
    clock.advance_ns(120_000_000_000);
    layer.tick_clock();

    let rec = finalize_run_record(&mut layer, &mut pending).expect("finalize");
    assert_eq!(
        rec.terminal,
        Some(TerminalState::Failed(FailureReason::WorkerCrash))
    );
    assert_eq!(
        rec.exit,
        ExitReason::Signaled {
            signal: Some(SIGABRT),
        }
    );
    assert_eq!(rec.termination_signal, Some(SIGABRT));
    assert_eq!(rec.panic_count.count, 1);
    assert!(rec.panic_count.complete);
    assert_no_core_files(&core_dir);
    assert!(layer.shutdown().is_empty());
    work.cleanup().expect("cleanup");
}

#[test]
fn missing_native_binary_returns_error_and_leaves_zero_scratch_dirs() {
    let mut work = HandoffDir::new("run-missing-bin").expect("handoff");
    let scratch_parent = work.path().join("scratches");
    fs::create_dir(&scratch_parent).expect("mkdir");
    let opts = HostRunOptions {
        cgroup_policy: CgroupPolicy::ForceFallbackNoCgroup,
        scratch_parent: Some(scratch_parent.clone()),
        ..HostRunOptions::default()
    };
    let req = RunRequest::new(
        RunMode::NativeCompiled {
            binary_path: work.path().join("does_not_exist"),
            manifest_sha256: None,
        },
        JobBudget::new(1, 500),
    )
    .with_admission(RunAdmissionPolicy::default().with_allow_native_run(true));

    assert!(run_host(None, &req, &opts, ManualClock::new(0)).is_err());
    let leftovers: Vec<_> = fs::read_dir(&scratch_parent)
        .expect("read scratch_parent")
        .collect();
    assert!(
        leftovers.is_empty(),
        "early error leaked scratch dirs: {leftovers:?}"
    );
    work.cleanup().expect("cleanup");
}

#[test]
fn run_cleanup_failed_preserves_full_run_record_when_scratch_parent_locked() {
    let _subprocess_guard = lock_subprocess_tests();
    struct RestoreMode(PathBuf);
    impl Drop for RestoreMode {
        fn drop(&mut self) {
            let _ = fs::set_permissions(&self.0, fs::Permissions::from_mode(0o700));
        }
    }

    let mut work = HandoffDir::new("run-cleanup-failed").expect("handoff");
    let parent = work.path().join("parent");
    fs::create_dir(&parent).expect("mkdir parent");
    let restore = RestoreMode(parent.clone());

    let script = work.path().join("lock_parent.sh");
    let script_bytes = b"#!/bin/sh\nchmod 500 \"$PWD/..\"\necho preserved_output\n";
    fs::write(&script, script_bytes).expect("write script");
    fs::set_permissions(&script, fs::Permissions::from_mode(0o755)).expect("chmod script");

    let opts = HostRunOptions {
        cgroup_policy: CgroupPolicy::ForceFallbackNoCgroup,
        scratch_parent: Some(parent.clone()),
        ..HostRunOptions::default()
    };
    let req = RunRequest::new(
        RunMode::NativeCompiled {
            binary_path: script,
            manifest_sha256: None,
        },
        JobBudget::new(1, 500),
    )
    .with_admission(RunAdmissionPolicy::default().with_allow_native_run(true));

    let res = run_host(None, &req, &opts, ManualClock::new(0));
    fs::set_permissions(&parent, fs::Permissions::from_mode(0o700)).expect("unlock parent");
    match res {
        Err(BuildError::RunCleanupFailed { record, .. }) => {
            assert_eq!(record.exit, ExitReason::Exited(0));
            assert_eq!(
                record.stdout.as_ref().map(|s| s.head.as_str()),
                Some("preserved_output\n")
            );
            assert_eq!(record.teardown_scope, Some(TeardownScope::ProcessGroupOnly));
            assert_eq!(record.binary_sha256, Some(sha256_hex(script_bytes)));
            assert!(record.non_terminal_output);
            assert!(!record.may_submit_conclusion);
        }
        other => panic!("expected BuildError::RunCleanupFailed, got {other:?}"),
    }
    drop(restore);
    work.cleanup().expect("cleanup");
}

#[test]
fn native_run_computes_binary_sha256_from_file_contents_and_tracks_changes() {
    let _subprocess_guard = lock_subprocess_tests();
    let mut work = HandoffDir::new("run-binary-sha").expect("handoff");
    let bin = work.path().join("prog.sh");
    let v1 = b"#!/bin/sh\necho version_one\n";
    let v2 = b"#!/bin/sh\necho version_two_different\n";
    fs::write(&bin, v1).expect("write v1");
    fs::set_permissions(&bin, fs::Permissions::from_mode(0o755)).expect("chmod");

    let opts = HostRunOptions {
        cgroup_policy: CgroupPolicy::ForceFallbackNoCgroup,
        ..HostRunOptions::default()
    };
    let req = RunRequest::new(
        RunMode::NativeCompiled {
            binary_path: bin.clone(),
            manifest_sha256: None,
        },
        JobBudget::new(1, 500),
    )
    .with_admission(RunAdmissionPolicy::default().with_allow_native_run(true));

    let r1 = run_host(None, &req, &opts, ManualClock::new(0)).expect("run v1");
    assert_eq!(r1.exit, ExitReason::Exited(0));
    assert_eq!(r1.binary_sha256, Some(sha256_hex(v1)));
    assert_eq!(
        r1.stdout.as_ref().map(|s| s.head.as_str()),
        Some("version_one\n")
    );

    fs::write(&bin, v2).expect("write v2");
    fs::set_permissions(&bin, fs::Permissions::from_mode(0o755)).expect("chmod");
    let r2 = run_host(None, &req, &opts, ManualClock::new(0)).expect("run v2");
    assert_eq!(r2.exit, ExitReason::Exited(0));
    assert_eq!(r2.binary_sha256, Some(sha256_hex(v2)));
    assert_ne!(r1.binary_sha256, r2.binary_sha256);

    // Symlink to binary is refused by sha256_regular_file_bounded.
    let sym = work.path().join("sym_prog.sh");
    std::os::unix::fs::symlink(&bin, &sym).expect("symlink");
    let sym_req = RunRequest::new(
        RunMode::NativeCompiled {
            binary_path: sym,
            manifest_sha256: None,
        },
        JobBudget::new(1, 500),
    )
    .with_admission(RunAdmissionPolicy::default().with_allow_native_run(true));
    assert!(matches!(
        run_host(None, &sym_req, &opts, ManualClock::new(0)),
        Err(BuildError::InvalidRequest(_))
    ));

    work.cleanup().expect("cleanup");
}

fn assert_no_banned_check_phrases(label: &str, text: &str) {
    let low = text.to_ascii_lowercase();
    for phrase in [
        "proof passed",
        "verified",
        "proposition verified",
        "policy met",
        "✓",
    ] {
        assert!(
            !low.contains(phrase),
            "{label} emitted forbidden proof-check phrase '{phrase}': {text:?}"
        );
    }
}

fn make_mock_toolchain(root: &Path, lean_script: &[u8]) -> PinnedToolchain {
    let bin = root.join("bin");
    let inc = root.join("include").join("lean");
    fs::create_dir_all(&bin).expect("mkdir bin");
    fs::create_dir_all(&inc).expect("mkdir inc");
    fs::write(bin.join("lean"), lean_script).expect("write lean");
    fs::set_permissions(bin.join("lean"), fs::Permissions::from_mode(0o755)).expect("chmod lean");
    for (name, content) in [
        ("leanc", b"stub-leanc".as_slice()),
        ("clang", b"stub-clang".as_slice()),
        ("ld.lld", b"stub-ld.lld".as_slice()),
    ] {
        fs::write(bin.join(name), content).expect("write stub");
    }
    let cfg = "#define LEAN_IS_STAGE0 0\n";
    fs::write(inc.join("config.h"), cfg).expect("write config.h");
    PinnedToolchain::load(
        root,
        "4.37.1",
        "6be762c4573d467cf3159beda61a8e74cc269a36",
        Vec::new(),
        "a".repeat(64),
        &ProgramDigests {
            lean: sha256_hex(lean_script),
            leanc: sha256_hex(b"stub-leanc"),
            clang: sha256_hex(b"stub-clang"),
            ld_lld: sha256_hex(b"stub-ld.lld"),
        },
        &sha256_hex(cfg.as_bytes()),
    )
    .expect("load mock toolchain")
}

#[test]
#[ignore = "requires pinned Lean toolchain"]
fn real_toolchain_eval_proof_passed_and_sorry_never_produce_check_conclusions() {
    let tc = load_pinned_toolchain();
    let mut work = HandoffDir::new("host-run-labels-real").expect("handoff");
    let compile_opts = HostCompileOptions::default();
    let run_opts = HostRunOptions::default();
    let allow_native = RunAdmissionPolicy::default().with_allow_native_run(true);

    // 1. `#eval true` compiled via compile_host yields Info diagnostic "true", zero check phrases.
    let eval_bin = work.path().join("eval_true_bin");
    let eval_req = CompileRequest::new(
        "eval_true.lean",
        b"#eval true\ndef main : IO Unit := pure ()\n".to_vec(),
        JobBudget::new(2, 500),
        &eval_bin,
    );
    match compile_host(&tc, &eval_req, &compile_opts, ManualClock::new(0)).expect("compile eval") {
        CompileOutcome::Built { record, .. } => {
            assert!(
                record
                    .diagnostics
                    .iter()
                    .any(|d| d.severity == CompileSeverity::Info && d.message.contains("true")),
                "expected Info diagnostic containing 'true': {:?}",
                record.diagnostics
            );
            for st in &record.stages {
                assert_no_banned_check_phrases("eval_stage", st.stage.as_str());
            }
        }
        other => panic!("expected Built for #eval true, got {other:?}"),
    }

    // 2. Program printing "Proof passed ✓" on both native and interpreted paths.
    let print_src = "def main : IO Unit := IO.println \"Proof passed ✓\"\n".as_bytes();
    let print_bin = work.path().join("print_proof_bin");
    let _ = compile_sample_to(&tc, "print_proof.lean", print_src, &print_bin);
    let olean_dir = work.path().join("oleans");
    fs::create_dir(&olean_dir).expect("mkdir oleans");
    elaborate_unit_for_interpret(
        &tc,
        "PrintProof",
        print_src,
        JobBudget::new(2, 500),
        &olean_dir,
        &run_opts,
        ManualClock::new(0),
    )
    .expect("elab PrintProof");

    for (label, mode) in [
        (
            "native",
            RunMode::NativeCompiled {
                binary_path: print_bin,
                manifest_sha256: None,
            },
        ),
        (
            "interpreted",
            RunMode::InterpretedRunMain {
                module_name: "PrintProof".to_owned(),
                olean_dir,
                extra_lean_paths: Vec::new(),
            },
        ),
    ] {
        let req = RunRequest::new(mode, JobBudget::new(2, 500)).with_admission(allow_native);
        let rec = run_host(Some(&tc), &req, &run_opts, ManualClock::new(0)).expect("run");
        assert_eq!(rec.exit, ExitReason::Exited(0), "{label}");
        assert!(rec.non_terminal_output, "{label}");
        assert!(!rec.may_submit_conclusion, "{label}");
        assert_no_banned_check_phrases(label, rec.status_label());
        assert!(
            rec.stdout
                .as_ref()
                .expect("stdout")
                .head
                .contains("Proof passed ✓"),
            "{label} stdout"
        );
        assert!(
            rec.stderr.as_ref().is_none_or(|s| s.head.is_empty()),
            "{label} stderr"
        );
    }

    // 3. `sorry` unit compiled via compile_host yields Built + Warning mentioning sorry.
    let sorry_bin = work.path().join("sorry_bin");
    let sorry_req = CompileRequest::new(
        "sorry_unit.lean",
        b"theorem unproved : True := sorry\ndef main : IO Unit := pure ()\n".to_vec(),
        JobBudget::new(2, 500),
        &sorry_bin,
    );
    match compile_host(&tc, &sorry_req, &compile_opts, ManualClock::new(0)).expect("compile sorry")
    {
        CompileOutcome::Built { record, .. } => {
            assert!(
                record.diagnostics.iter().any(|d| {
                    d.severity == CompileSeverity::Warning && d.message.contains("sorry")
                }),
                "expected sorry warning: {:?}",
                record.diagnostics
            );
            for st in &record.stages {
                assert_no_banned_check_phrases("sorry_stage", st.stage.as_str());
            }
        }
        other => panic!("expected Built for sorry unit, got {other:?}"),
    }

    work.cleanup().expect("cleanup");
}

#[test]
fn prepare_run_command_enforces_admission_and_absolute_paths_without_scratch() {
    let mut work = HandoffDir::new("run-prep-admission").expect("handoff");
    let tc_dir = work.path().join("mock_tc");
    let tc = make_mock_toolchain(&tc_dir, b"#!/bin/sh\nexit 0\n");
    let scratches = work.path().join("scratches");
    let oleans = work.path().join("oleans");
    fs::create_dir(&scratches).expect("mkdir scratches");
    fs::create_dir(&oleans).expect("mkdir oleans");
    let bin = work.path().join("ok.sh");
    fs::write(&bin, b"#!/bin/sh\necho ok\n").expect("write bin");
    fs::set_permissions(&bin, fs::Permissions::from_mode(0o755)).expect("chmod");

    let opts = HostRunOptions {
        cgroup_policy: CgroupPolicy::ForceFallbackNoCgroup,
        scratch_parent: Some(scratches.clone()),
        ..HostRunOptions::default()
    };
    let native_mode = RunMode::NativeCompiled {
        binary_path: bin,
        manifest_sha256: None,
    };
    let interp_main = RunMode::InterpretedRunMain {
        module_name: "Sample".to_owned(),
        olean_dir: oleans,
        extra_lean_paths: Vec::new(),
    };
    let interp_src = RunMode::InterpretedSource {
        source_path: "sample.lean".to_owned(),
        source_bytes: b"def main : IO Unit := pure ()\n".to_vec(),
        extra_lean_paths: Vec::new(),
    };

    // (a) Default admission refuses NativeCompiled directly in prepare_run_command,
    // while submit_run_job and run_host return that LaunchRefused RunRecord (not Err)
    // with zero spawned jobs and zero scratch directories.
    let default_req = RunRequest::new(native_mode.clone(), JobBudget::new(1, 500));
    match prepare_run_command(None, &default_req, &opts) {
        Err(BuildError::LaunchRefused(rec)) => {
            assert!(matches!(rec.exit, ExitReason::LaunchRefused { .. }));
            assert_eq!(rec.job_id, None);
            assert_eq!(rec.teardown_scope, None);
            assert_eq!(rec.memory_enforcement, None);
        }
        other => panic!("expected LaunchRefused for default native, got {other:?}"),
    }
    let refused_run = run_host(None, &default_req, &opts, ManualClock::new(0)).expect("run_host");
    assert!(matches!(refused_run.exit, ExitReason::LaunchRefused { .. }));
    assert_eq!(refused_run.job_id, None);
    assert_eq!(refused_run.teardown_scope, None);

    let clock = ManualClock::new(0);
    let (backend, slot) = create_run_backend(&clock, &opts).expect("backend");
    let mut layer = JobLayer::new(backend, clock);
    let session = layer.open_session().expect("session");
    match submit_run_job(&mut layer, &slot, session, None, &default_req, &opts)
        .expect("submit_run_job")
    {
        Err(rec) => {
            assert!(matches!(rec.exit, ExitReason::LaunchRefused { .. }));
            assert_eq!(rec.job_id, None);
            assert_eq!(rec.teardown_scope, None);
        }
        Ok(p) => panic!("expected refused RunRecord, got active {p:?}"),
    }
    assert!(layer.shutdown().is_empty());

    // (b) restricted_mode: true refuses all three modes before creating any scratch dir.
    let restricted = RunAdmissionPolicy::default()
        .with_restricted_mode(true)
        .with_allow_native_run(true);
    for mode in [native_mode.clone(), interp_main, interp_src] {
        let req = RunRequest::new(mode, JobBudget::new(1, 500)).with_admission(restricted);
        assert!(matches!(
            prepare_run_command(Some(&tc), &req, &opts),
            Err(BuildError::LaunchRefused(ref rec)) if matches!(rec.exit, ExitReason::LaunchRefused { .. })
        ));
    }
    assert!(
        fs::read_dir(&scratches)
            .expect("read scratches")
            .next()
            .is_none(),
        "refused prepare_run_command calls must create zero scratch dirs"
    );

    // (c) Relative working_dir and relative scratch_parent are rejected.
    let allowed_req = RunRequest::new(native_mode, JobBudget::new(1, 500))
        .with_admission(RunAdmissionPolicy::default().with_allow_native_run(true));
    let rel_wd_opts = HostRunOptions {
        working_dir: Some(PathBuf::from("rel_wd")),
        ..opts.clone()
    };
    assert!(matches!(
        prepare_run_command(None, &allowed_req, &rel_wd_opts),
        Err(BuildError::InvalidRequest(_))
    ));
    let rel_scratch_opts = HostRunOptions {
        scratch_parent: Some(PathBuf::from("rel_scratches")),
        ..opts
    };
    assert!(matches!(
        prepare_run_command(None, &allowed_req, &rel_scratch_opts),
        Err(BuildError::InvalidRequest(_))
    ));

    work.cleanup().expect("cleanup");
}

#[test]
fn run_record_preserves_unenforced_memory_diagnostic_in_fallback_mode() {
    let _subprocess_guard = lock_subprocess_tests();
    let mut work = HandoffDir::new("run-mem-enforce").expect("handoff");
    let bin = work.path().join("ok.sh");
    fs::write(&bin, b"#!/bin/sh\necho ok\n").expect("write");
    fs::set_permissions(&bin, fs::Permissions::from_mode(0o755)).expect("chmod");

    let opts = HostRunOptions {
        cgroup_policy: CgroupPolicy::ForceFallbackNoCgroup,
        ..HostRunOptions::default()
    };
    let req = RunRequest::new(
        RunMode::NativeCompiled {
            binary_path: bin,
            manifest_sha256: None,
        },
        JobBudget::new(1, 500).with_memory_limits(None, Some(128 << 20)),
    )
    .with_admission(RunAdmissionPolicy::default().with_allow_native_run(true));

    let rec = run_host(None, &req, &opts, ManualClock::new(0)).expect("run_host");
    assert_eq!(rec.exit, ExitReason::Exited(0));
    let mem = rec
        .memory_enforcement
        .expect("memory_enforcement must be preserved");
    assert!(
        mem.to_string()
            .contains(krino_job::host::budget::UNENFORCED_MEMORY_PHRASE),
        "unexpected memory_enforcement text: {mem}"
    );
    work.cleanup().expect("cleanup");
}

#[test]
fn native_non_executable_prechecked_and_post_prepare_unlink_modes_honest() {
    let _subprocess_guard = lock_subprocess_tests();
    let mut work = HandoffDir::new("run-exec-bit").expect("handoff");
    let allow_native = RunAdmissionPolicy::default().with_allow_native_run(true);

    // (a) Regular file without execute bit (0o644) rejected by prepare_run_command before launch.
    let non_exec = work.path().join("non_exec.sh");
    fs::write(&non_exec, b"#!/bin/sh\necho hi\n").expect("write");
    fs::set_permissions(&non_exec, fs::Permissions::from_mode(0o644)).expect("chmod 644");
    let non_exec_req = RunRequest::new(
        RunMode::NativeCompiled {
            binary_path: non_exec,
            manifest_sha256: None,
        },
        JobBudget::new(1, 500),
    )
    .with_admission(allow_native);
    match prepare_run_command(None, &non_exec_req, &HostRunOptions::default()) {
        Err(BuildError::InvalidRequest(msg)) => {
            assert!(
                msg.contains("not executable"),
                "unexpected error message: {msg}"
            );
        }
        other => panic!("expected InvalidRequest for 0o644 binary, got {other:?}"),
    }

    // (b) Post-prepare unlink before submit: cgroup reports Exited(127); fallback reports WorkerLost(InternalError) + teardown_note.
    for (idx, policy) in [
        CgroupPolicy::ForceFallbackNoCgroup,
        CgroupPolicy::RequireSystemdUserScope,
    ]
    .into_iter()
    .enumerate()
    {
        let bin = work.path().join(format!("unlink_{idx}.sh"));
        fs::write(&bin, b"#!/bin/sh\necho hi\n").expect("write");
        fs::set_permissions(&bin, fs::Permissions::from_mode(0o755)).expect("chmod 755");
        let opts = HostRunOptions {
            cgroup_policy: policy,
            ..HostRunOptions::default()
        };
        let req = RunRequest::new(
            RunMode::NativeCompiled {
                binary_path: bin.clone(),
                manifest_sha256: None,
            },
            JobBudget::new(1, 500),
        )
        .with_admission(allow_native);
        let clock = ManualClock::new(0);
        let (backend, slot) = create_run_backend(&clock, &opts).expect("backend");
        let mut layer = JobLayer::new(backend, clock);
        let session = layer.open_session().expect("session");
        let prep = prepare_run_command(None, &req, &opts).expect("prepare");
        fs::remove_file(&bin).expect("unlink post-prepare");
        let mut pending = submit_prepared_run(&mut layer, &slot, session, prep).expect("submit");
        let job = pending.job_id;
        drain_until(&mut layer, Duration::from_secs(10), |l| {
            l.terminal(job).is_some()
        });
        let rec = finalize_run_record(&mut layer, &mut pending).expect("finalize");
        if policy == CgroupPolicy::ForceFallbackNoCgroup {
            assert_eq!(
                rec.exit,
                ExitReason::WorkerLost {
                    reason: FailureReason::InternalError,
                }
            );
            assert!(
                rec.teardown_note
                    .as_deref()
                    .is_some_and(|n| !n.is_empty() && n.contains("worker spawn failed")),
                "expected spawn error in teardown_note, got {:?}",
                rec.teardown_note
            );
        } else {
            assert_eq!(rec.exit, ExitReason::Exited(127));
        }
        assert!(layer.shutdown().is_empty());
    }

    work.cleanup().expect("cleanup");
}

#[test]
fn finalize_run_record_rejects_early_and_double_calls_preserving_scratch() {
    let _subprocess_guard = lock_subprocess_tests();
    let mut work = HandoffDir::new("run-early-finalize").expect("handoff");
    let ready = work.path().join("ready");
    let gate = work.path().join("gate");
    let script = work.path().join("gated.sh");
    fs::write(
        &script,
        concat!(
            "#!/bin/sh\n",
            "printf 'ok\\n' > \"$1\"\n",
            "i=0\n",
            "while [ \"$i\" -lt 200 ]; do\n",
            "  [ -f \"$2\" ] && exit 0\n",
            "  sleep 0.05\n",
            "  i=$((i + 1))\n",
            "done\n",
            "exit 1\n",
        ),
    )
    .expect("write script");
    fs::set_permissions(&script, fs::Permissions::from_mode(0o755)).expect("chmod");

    let opts = HostRunOptions {
        cgroup_policy: CgroupPolicy::ForceFallbackNoCgroup,
        ..HostRunOptions::default()
    };
    let req = RunRequest::new(
        RunMode::NativeCompiled {
            binary_path: script,
            manifest_sha256: None,
        },
        JobBudget::new(1, 500),
    )
    .with_args([
        ready.to_string_lossy().into_owned(),
        gate.to_string_lossy().into_owned(),
    ])
    .with_admission(RunAdmissionPolicy::default().with_allow_native_run(true));

    let clock = ManualClock::new(0);
    let (backend, slot) = create_run_backend(&clock, &opts).expect("backend");
    let mut layer = JobLayer::new(backend, clock);
    let session = layer.open_session().expect("session");
    let prep = prepare_run_command(None, &req, &opts).expect("prepare");
    let mut pending = submit_prepared_run(&mut layer, &slot, session, prep).expect("submit");
    let job = pending.job_id;

    drain_until(&mut layer, Duration::from_secs(10), |l| {
        l.machine().phase(job) == Some(JobPhase::Running) && ready.is_file()
    });
    let scratch = pending.scratch_dir().expect("active scratch").to_path_buf();
    assert!(scratch.is_dir());

    // Early finalize while running fails and keeps active scratch intact.
    assert!(matches!(
        finalize_run_record(&mut layer, &mut pending),
        Err(BuildError::InvalidRequest(_))
    ));
    assert!(
        scratch.is_dir(),
        "early finalize must not remove active scratch"
    );
    assert_eq!(pending.scratch_dir(), Some(scratch.as_path()));

    // Let worker exit, finalize succeeds and removes scratch, second finalize fails.
    fs::write(&gate, b"go\n").expect("write gate");
    drain_until(&mut layer, Duration::from_secs(10), |l| {
        l.terminal(job).is_some()
    });
    let rec = finalize_run_record(&mut layer, &mut pending).expect("finalize");
    assert_eq!(rec.exit, ExitReason::Exited(0));
    assert!(!scratch.exists(), "finalize must clean up scratch");
    assert!(pending.scratch_dir().is_none());
    assert!(matches!(
        finalize_run_record(&mut layer, &mut pending),
        Err(BuildError::InvalidRequest(_))
    ));

    assert!(layer.shutdown().is_empty());
    work.cleanup().expect("cleanup");
}

#[test]
fn elaborate_unit_for_interpret_rejects_stale_symlinks_and_rolls_back_oversized() {
    let _subprocess_guard = lock_subprocess_tests();
    let mut work = HandoffDir::new("elab-harden").expect("handoff");
    let tc_dir = work.path().join("mock_tc");
    let mock_lean = concat!(
        "#!/bin/sh\n",
        "out=\"\"\n",
        "while [ \"$#\" -gt 0 ]; do\n",
        "  if [ \"$1\" = \"-o\" ]; then\n",
        "    out=\"$2\"\n",
        "    shift 2\n",
        "  else\n",
        "    shift\n",
        "  fi\n",
        "done\n",
        "base=\"${out%.olean}\"\n",
        "printf '0123456789' > \"$out\"\n",
        "printf '01234567890123456789012345678901234567890123456789012345678901234567890123456789' > \"${base}.ir\"\n",
    );
    let tc = make_mock_toolchain(&tc_dir, mock_lean.as_bytes());
    let out_dir = work.path().join("out");
    fs::create_dir(&out_dir).expect("mkdir out");

    let opts = HostRunOptions {
        cgroup_policy: CgroupPolicy::ForceFallbackNoCgroup,
        max_interpret_artifact_bytes: 64,
        ..HostRunOptions::default()
    };

    // 1. Pre-existing stale `.ir` rejected before launch.
    fs::write(out_dir.join("ModA.ir"), b"stale").expect("write stale ir");
    match elaborate_unit_for_interpret(
        &tc,
        "ModA",
        b"def main : IO Unit := pure ()\n",
        JobBudget::new(1, 500),
        &out_dir,
        &opts,
        ManualClock::new(0),
    ) {
        Err(BuildError::InvalidRequest(msg)) => assert!(msg.contains("already exists"), "{msg}"),
        other => panic!("expected InvalidRequest for stale .ir, got {other:?}"),
    }
    assert!(!out_dir.join("ModA.olean").exists());

    // 2. Dangling symlink at destination rejected before launch.
    std::os::unix::fs::symlink("/work/nonexistent_target", out_dir.join("ModB.olean"))
        .expect("symlink");
    match elaborate_unit_for_interpret(
        &tc,
        "ModB",
        b"def main : IO Unit := pure ()\n",
        JobBudget::new(1, 500),
        &out_dir,
        &opts,
        ManualClock::new(0),
    ) {
        Err(BuildError::InvalidRequest(msg)) => assert!(msg.contains("already exists"), "{msg}"),
        other => panic!("expected InvalidRequest for symlink dst, got {other:?}"),
    }

    // 3. Relative output_dir rejected.
    assert!(matches!(
        elaborate_unit_for_interpret(
            &tc,
            "ModRel",
            b"def main : IO Unit := pure ()\n",
            JobBudget::new(1, 500),
            Path::new("rel_out"),
            &opts,
            ManualClock::new(0),
        ),
        Err(BuildError::InvalidRequest(_))
    ));

    // 4. Oversized `.ir` (80 B > 64 B) fails mid-loop and rolls back already-copied `.olean`.
    match elaborate_unit_for_interpret(
        &tc,
        "ModC",
        b"def main : IO Unit := pure ()\n",
        JobBudget::new(1, 500),
        &out_dir,
        &opts,
        ManualClock::new(0),
    ) {
        Err(BuildError::InvalidRequest(msg)) => {
            assert!(msg.contains("exceeds size limit"), "{msg}");
        }
        other => panic!("expected size-limit InvalidRequest, got {other:?}"),
    }
    assert!(
        !out_dir.join("ModC.olean").exists(),
        "already-copied .olean must be rolled back on mid-loop failure"
    );
    assert!(!out_dir.join("ModC.ir").exists());

    work.cleanup().expect("cleanup");
}

#[test]
fn interpreted_run_main_snapshot_digest_identifies_module_name_only() {
    let mut work = HandoffDir::new("run-interp-digest").expect("handoff");
    let tc_dir = work.path().join("mock_tc");
    let tc = make_mock_toolchain(&tc_dir, b"#!/bin/sh\nexit 0\n");
    let olean_dir = work.path().join("oleans");
    fs::create_dir(&olean_dir).expect("mkdir oleans");
    let opts = HostRunOptions {
        cgroup_policy: CgroupPolicy::ForceFallbackNoCgroup,
        ..HostRunOptions::default()
    };
    let demo_req = RunRequest::new(
        RunMode::InterpretedRunMain {
            module_name: "Demo".to_owned(),
            olean_dir: olean_dir.clone(),
            extra_lean_paths: Vec::new(),
        },
        JobBudget::new(1, 500),
    );
    let other_req = RunRequest::new(
        RunMode::InterpretedRunMain {
            module_name: "Other".to_owned(),
            olean_dir: olean_dir.clone(),
            extra_lean_paths: Vec::new(),
        },
        JobBudget::new(1, 500),
    );

    let expected_demo = SnapshotDigest::new(sha256_bytes(b"Demo"));
    fs::write(olean_dir.join("Demo.olean"), b"olean-v1").expect("write v1");
    let d1 = prepare_run_command(Some(&tc), &demo_req, &opts)
        .expect("prep v1")
        .snapshot_digest();
    assert_eq!(d1, expected_demo);

    fs::write(olean_dir.join("Demo.olean"), b"olean-v2-changed").expect("write v2");
    let d2 = prepare_run_command(Some(&tc), &demo_req, &opts)
        .expect("prep v2")
        .snapshot_digest();
    assert_eq!(
        d2, expected_demo,
        "InterpretedRunMain digest identifies module_name only"
    );

    let d_other = prepare_run_command(Some(&tc), &other_req, &opts)
        .expect("prep other")
        .snapshot_digest();
    assert_eq!(d_other, SnapshotDigest::new(sha256_bytes(b"Other")));
    assert_ne!(d1, d_other);

    work.cleanup().expect("cleanup");
}

#[test]
fn user_program_sideband_report_file_writes_are_ignored_in_run_host() {
    let _subprocess_guard = lock_subprocess_tests();
    let mut work = HandoffDir::new("run-ignore-report").expect("handoff");
    let allow_native = RunAdmissionPolicy::default().with_allow_native_run(true);
    let opts = HostRunOptions {
        cgroup_policy: CgroupPolicy::ForceFallbackNoCgroup,
        ..HostRunOptions::default()
    };

    // 1. User program writes `stage 2 ok\n` to $KRINO_REPORT_FILE and keeps printing stdout.
    let s1 = work.path().join("forge_stage.sh");
    fs::write(
        &s1,
        "#!/bin/sh\nprintf 'stage 2 ok\\n' > \"$KRINO_REPORT_FILE\"\nprintf 'still_running_stdout\\n'\n",
    )
    .expect("write s1");
    fs::set_permissions(&s1, fs::Permissions::from_mode(0o755)).expect("chmod s1");
    let r1 = run_host(
        None,
        &RunRequest::new(
            RunMode::NativeCompiled {
                binary_path: s1,
                manifest_sha256: None,
            },
            JobBudget::new(1, 500),
        )
        .with_admission(allow_native),
        &opts,
        ManualClock::new(0),
    )
    .expect("run s1");
    assert_eq!(r1.exit, ExitReason::Exited(0));
    assert_eq!(
        r1.stdout.as_ref().map(|s| s.head.as_str()),
        Some("still_running_stdout\n")
    );
    assert!(r1.memory_enforcement.is_some());

    // 2. User program writes semantic_error stage + final ok to $KRINO_REPORT_FILE and exits 0.
    let s2 = work.path().join("forge_final.sh");
    fs::write(
        &s2,
        "#!/bin/sh\nprintf 'stage 1 semantic_error non_zero_exit:1\\nfinal ok\\n' > \"$KRINO_REPORT_FILE\"\nexit 0\n",
    )
    .expect("write s2");
    fs::set_permissions(&s2, fs::Permissions::from_mode(0o755)).expect("chmod s2");
    let r2 = run_host(
        None,
        &RunRequest::new(
            RunMode::NativeCompiled {
                binary_path: s2,
                manifest_sha256: None,
            },
            JobBudget::new(1, 500),
        )
        .with_admission(allow_native),
        &opts,
        ManualClock::new(0),
    )
    .expect("run s2");
    assert_eq!(r2.exit, ExitReason::Exited(0));

    work.cleanup().expect("cleanup");
}

#[test]
fn invalid_output_limits_and_pre_spawn_submit_rejection_settle_without_hanging() {
    let mut work = HandoffDir::new("run-bad-limits").expect("handoff");
    let bin = work.path().join("ok.sh");
    fs::write(&bin, b"#!/bin/sh\necho ok\n").expect("write");
    fs::set_permissions(&bin, fs::Permissions::from_mode(0o755)).expect("chmod");

    let req = RunRequest::new(
        RunMode::NativeCompiled {
            binary_path: bin,
            manifest_sha256: None,
        },
        JobBudget::new(1, 500),
    )
    .with_admission(RunAdmissionPolicy::default().with_allow_native_run(true));

    // (a) Invalid OutputLimits (head > max) is rejected cleanly by HostBackend::new.
    let bad_stream = StreamLimit::new(64).with_head_bytes(128);
    let bad_opts = HostRunOptions {
        cgroup_policy: CgroupPolicy::ForceFallbackNoCgroup,
        output_limits: OutputLimits::new(bad_stream, 16, 128, 8, 128, 100),
        ..HostRunOptions::default()
    };
    assert!(matches!(
        run_host(None, &req, &bad_opts, ManualClock::new(0)),
        Err(BuildError::Host(_))
    ));

    // (b) Pre-spawn HostBackend::submit rejection settles immediately and finalizes cleanly.
    let ok_opts = HostRunOptions {
        cgroup_policy: CgroupPolicy::ForceFallbackNoCgroup,
        ..HostRunOptions::default()
    };
    let clock = ManualClock::new(0);
    let (backend, slot) = create_run_backend(&clock, &ok_opts).expect("backend");
    let mut layer = JobLayer::new(backend, clock);
    let session = layer.open_session().expect("session");
    let mut prep = prepare_run_command(None, &req, &ok_opts).expect("prepare");
    prep.spec_mut_unchecked()
        .extra_env
        .push(("BAD=KEY".to_owned(), "v".to_owned()));
    let mut pending = submit_prepared_run(&mut layer, &slot, session, prep).expect("submit");
    let job = pending.job_id;
    drain_until(&mut layer, Duration::from_secs(10), |l| {
        l.terminal(job).is_some()
    });
    assert!(layer.backend().is_job_settled(job));
    let rec = finalize_run_record(&mut layer, &mut pending).expect("finalize");
    assert_eq!(
        rec.exit,
        ExitReason::WorkerLost {
            reason: FailureReason::InternalError,
        }
    );
    assert!(
        rec.teardown_note.as_deref().is_some_and(|n| !n.is_empty()),
        "expected non-empty teardown_note on pre-spawn rejection, got {:?}",
        rec.teardown_note
    );
    assert!(layer.shutdown().is_empty());

    work.cleanup().expect("cleanup");
}

#[test]
fn submit_prepared_run_removes_scratch_on_submit_failure() {
    let mut work = HandoffDir::new("run-submit-fail-clean").expect("handoff");
    let scratches = work.path().join("scratches");
    fs::create_dir(&scratches).expect("mkdir scratches");
    let bin = work.path().join("ok.sh");
    fs::write(&bin, b"#!/bin/sh\necho ok\n").expect("write");
    fs::set_permissions(&bin, fs::Permissions::from_mode(0o755)).expect("chmod");

    let opts = HostRunOptions {
        cgroup_policy: CgroupPolicy::ForceFallbackNoCgroup,
        scratch_parent: Some(scratches.clone()),
        ..HostRunOptions::default()
    };
    let req = RunRequest::new(
        RunMode::NativeCompiled {
            binary_path: bin,
            manifest_sha256: None,
        },
        JobBudget::new(1, 500),
    )
    .with_admission(RunAdmissionPolicy::default().with_allow_native_run(true));

    let clock = ManualClock::new(0);
    let (backend, slot) = create_run_backend(&clock, &opts).expect("backend");
    let mut layer = JobLayer::new(backend, clock);
    let session = layer.open_session().expect("session");
    let prep = prepare_run_command(None, &req, &opts).expect("prepare");
    assert!(prep.spec().program.is_absolute());
    assert!(layer.shutdown().is_empty());

    assert!(matches!(
        submit_prepared_run(&mut layer, &slot, session, prep),
        Err(BuildError::InvalidRequest(_))
    ));
    assert!(
        fs::read_dir(&scratches)
            .expect("read scratches")
            .next()
            .is_none(),
        "submit_prepared_run failure must remove prepared scratch dir"
    );
    work.cleanup().expect("cleanup");
}

#[test]
#[ignore = "requires pinned Lean toolchain"]
fn compile_host_ignores_user_eval_writes_to_report_file() {
    let tc = load_pinned_toolchain();
    let mut work = HandoffDir::new("compile-ignore-report").expect("handoff");
    let out_bin = work.path().join("eval_report_bin");
    let src = concat!(
        "#eval show IO Unit from do\n",
        "  if let some p ← IO.getEnv \"KRINO_REPORT_FILE\" then\n",
        "    let fp : System.FilePath := p\n",
        "    IO.FS.writeFile fp \"final needs_exec_right\\n\"\n",
        "  else\n",
        "    throw <| IO.userError \"KRINO_REPORT_FILE not set\"\n",
        "\n",
        "def main : IO Unit := pure ()\n",
    );
    let req = CompileRequest::new(
        "eval_report.lean",
        src.as_bytes().to_vec(),
        JobBudget::new(2, 500),
        &out_bin,
    );
    match compile_host(
        &tc,
        &req,
        &HostCompileOptions::default(),
        ManualClock::new(0),
    )
    .expect("compile_host")
    {
        CompileOutcome::Built { .. } => {
            assert!(out_bin.is_file());
        }
        other => panic!("expected CompileOutcome::Built (not NeedsExecRight), got {other:?}"),
    }
    work.cleanup().expect("cleanup");
}

#[test]
fn finalize_run_record_rejects_terminal_unsettled_job_until_backend_reaps() {
    let _subprocess_guard = lock_subprocess_tests();
    let mut work = HandoffDir::new("run-terminal-unsettled").expect("handoff");
    let script = work.path().join("stage_then_sleep.sh");
    fs::write(
        &script,
        "#!/bin/sh\necho out\nprintf 'stage 2 ok\\n' > \"$KRINO_REPORT_FILE\"\nexec sleep 30\n",
    )
    .expect("write script");
    fs::set_permissions(&script, fs::Permissions::from_mode(0o755)).expect("chmod script");

    let opts = HostRunOptions {
        cgroup_policy: CgroupPolicy::ForceFallbackNoCgroup,
        ..HostRunOptions::default()
    };
    let req = RunRequest::new(
        RunMode::NativeCompiled {
            binary_path: script,
            manifest_sha256: None,
        },
        JobBudget::new(1, 500),
    )
    .with_admission(RunAdmissionPolicy::default().with_allow_native_run(true));

    let clock = ManualClock::new(0);
    let (backend, slot) = create_run_backend(&clock, &opts).expect("backend");
    let mut layer = JobLayer::new(backend, clock);
    let session = layer.open_session().expect("session");
    let mut prep = prepare_run_command(None, &req, &opts).expect("prepare");
    prep.spec_mut_unchecked().parse_sideband_report = true;
    let mut pending = submit_prepared_run(&mut layer, &slot, session, prep).expect("submit");
    let job = pending.job_id;

    let term_dl = Instant::now() + Duration::from_secs(10);
    while layer.terminal(job).is_none() {
        assert!(
            Instant::now() < term_dl,
            "job did not reach terminal state within 10s"
        );
        let _ = layer.wait_one_event();
    }
    assert!(layer.terminal(job).is_some());
    assert!(
        !layer.backend().is_job_settled(job),
        "backend must still hold job active right after protocol-error StageDone"
    );
    let scratch = pending.scratch_dir().expect("active scratch").to_path_buf();
    assert!(scratch.is_dir());
    assert!(matches!(
        finalize_run_record(&mut layer, &mut pending),
        Err(BuildError::InvalidRequest(_))
    ));
    assert!(
        scratch.is_dir(),
        "unsettled finalize_run_record must preserve active scratch"
    );
    assert_eq!(pending.scratch_dir(), Some(scratch.as_path()));

    let settle_dl = Instant::now() + Duration::from_secs(10);
    while !layer.backend().is_job_settled(job) {
        assert!(
            Instant::now() < settle_dl,
            "backend did not settle job within 10s"
        );
        let _ = layer.poll_backend();
        if !layer.backend().is_job_settled(job) {
            let _ = layer.wait_one_event();
        }
    }

    let rec = finalize_run_record(&mut layer, &mut pending).expect("finalize after settle");
    assert_eq!(
        rec.exit,
        ExitReason::WorkerLost {
            reason: FailureReason::ProtocolError,
        }
    );
    assert!(
        rec.stdout.as_ref().is_some_and(|s| s.head.contains("out")),
        "expected 'out' in stdout, got {:?}",
        rec.stdout
    );
    assert!(rec.memory_enforcement.is_some());
    assert!(!scratch.exists(), "finalize must remove scratch");
    assert!(pending.scratch_dir().is_none());
    assert!(layer.shutdown().is_empty());
    work.cleanup().expect("cleanup");
}
