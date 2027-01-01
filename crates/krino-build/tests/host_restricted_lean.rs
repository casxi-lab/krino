//! Linux integration tests for restricted-mode admission guards and the
//! auxiliary Lean 4.37.1 pre-elaboration syntax check.

#![cfg(target_os = "linux")]
#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::sync::{Mutex, MutexGuard, PoisonError};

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
    BuildError, CompileOutcome, CompileRequest, CompileSeverity, DISALLOWED_EVAL_KINDS, ExitReason,
    HostCompileOptions, HostRestrictedCheckOptions, HostRunOptions, PinnedToolchain,
    ProgramDigests, RestrictedCheckRequest, RestrictedCheckStatus, RunAdmissionPolicy, RunMode,
    RunRequest, check_restricted_syntax_host, compile_host, elaborate_unit_for_interpret,
    prepare_run_command, run_host, sha256_hex,
};
use krino_job::{
    CgroupPolicy, ExecRight, ExecutionMode, HandoffDir, JobBudget, ManualClock, OutputLimits,
    StreamLimit, TeardownScope,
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

fn make_mock_toolchain(root: &Path, lean_script: &[u8]) -> PinnedToolchain {
    let bin = root.join("bin");
    let inc = root.join("include/lean");
    fs::create_dir_all(&bin).expect("mkdir bin");
    fs::create_dir_all(&inc).expect("mkdir inc");
    let write_exec = |name: &str, bytes: &[u8]| {
        let p = bin.join(name);
        fs::write(&p, bytes).expect("write tool");
        fs::set_permissions(&p, fs::Permissions::from_mode(0o755)).expect("chmod");
        sha256_hex(bytes)
    };
    let noop = b"#!/bin/sh\nexit 0\n";
    let expected = ProgramDigests {
        lean: write_exec("lean", lean_script),
        leanc: write_exec("leanc", noop),
        clang: write_exec("clang", noop),
        ld_lld: write_exec("ld.lld", noop),
    };
    let cfg = b"#define LEAN_VERSION_STRING \"4.37.1\"\n";
    fs::write(inc.join("config.h"), cfg).expect("write config.h");
    PinnedToolchain::load(
        root,
        "4.37.1",
        "6be762c4573d467cf3159beda61a8e74cc269a36",
        Vec::new(),
        "a".repeat(64),
        &expected,
        &sha256_hex(cfg),
    )
    .expect("load mock toolchain")
}

fn escape_lean_str(path: &Path) -> String {
    path.to_str()
        .expect("utf-8 path")
        .replace('\\', "\\\\")
        .replace('"', "\\\"")
}

fn render_opt_stream(snap: Option<&krino_job::StreamSnapshot>) -> String {
    snap.map_or_else(String::new, krino_job::StreamSnapshot::render_with_marker)
}

#[test]
fn compile_host_and_elaborate_and_run_refuse_in_restricted_mode_without_scratch() {
    let mut work = HandoffDir::new("restricted-admission").expect("handoff");
    let marker = work.path().join("should_never_run");
    let scratches = work.path().join("scratches");
    let out_dir = work.path().join("out_oleans");
    fs::create_dir(&scratches).expect("mkdir scratches");
    fs::create_dir(&out_dir).expect("mkdir out_oleans");

    let sentinel_script = format!(
        "#!/bin/sh\nprintf 'SPAWNED' > \"{}\"\nexit 99\n",
        marker.display()
    );
    let tc = make_mock_toolchain(&work.path().join("mock_tc"), sentinel_script.as_bytes());
    let native_bin = work.path().join("sentinel_bin");
    fs::write(&native_bin, sentinel_script.as_bytes()).expect("write sentinel_bin");
    fs::set_permissions(&native_bin, fs::Permissions::from_mode(0o755)).expect("chmod");

    // 1. compile_host with restricted_mode = true + ExecRight::Workspace + requires_plugin_exec = true
    // returns CompileOutcome::RestrictedModeRefused with zero processes and zero scratch dirs.
    let out_bin = work.path().join("out_bin");
    let compile_req = CompileRequest::new(
        "main.lean",
        b"def main : IO Unit := pure ()\n".to_vec(),
        JobBudget::new(1, 500),
        &out_bin,
    )
    .with_exec_right(ExecRight::Workspace)
    .with_requires_plugin_exec(true)
    .with_restricted_mode(true);
    let compile_opts = HostCompileOptions {
        cgroup_policy: CgroupPolicy::ForceFallbackNoCgroup,
        scratch_parent: Some(scratches.clone()),
        ..HostCompileOptions::default()
    };
    let compile_out =
        compile_host(&tc, &compile_req, &compile_opts, ManualClock::new(0)).expect("compile_host");
    assert!(
        matches!(compile_out, CompileOutcome::RestrictedModeRefused { .. }),
        "expected RestrictedModeRefused, got {compile_out:?}"
    );
    assert!(!out_bin.exists());

    // 1b. Nonexistent scratch_parent proves compile_host refuses before touching the filesystem
    // for both plain restricted_mode and workspace-plugin restricted_mode requests.
    let nonexistent_parent = work.path().join("nonexistent_scratch_parent");
    let nonexistent_opts = HostCompileOptions {
        cgroup_policy: CgroupPolicy::ForceFallbackNoCgroup,
        scratch_parent: Some(nonexistent_parent.clone()),
        ..HostCompileOptions::default()
    };
    let plain_restricted = CompileRequest::new(
        "main.lean",
        b"def main : IO Unit := pure ()\n".to_vec(),
        JobBudget::new(1, 500),
        &out_bin,
    )
    .with_restricted_mode(true);
    for req_case in [&plain_restricted, &compile_req] {
        let out = compile_host(&tc, req_case, &nonexistent_opts, ManualClock::new(0))
            .expect("compile_host with nonexistent scratch_parent");
        assert!(
            matches!(out, CompileOutcome::RestrictedModeRefused { .. }),
            "expected RestrictedModeRefused without filesystem access, got {out:?}"
        );
    }
    assert!(!nonexistent_parent.exists());

    // 1c. Invalid OutputLimits (head_bytes > max_bytes) would fail HostBackend::new with
    // Err(BuildError::Host(_)); proving compile_host refuses before constructing HostBackend.
    let invalid_limit_opts = HostCompileOptions {
        cgroup_policy: CgroupPolicy::ForceFallbackNoCgroup,
        output_limits: OutputLimits::new(
            StreamLimit::new(64).with_head_bytes(128),
            16,
            128,
            8,
            128,
            100,
        ),
        ..HostCompileOptions::default()
    };
    let pre_backend_out = compile_host(
        &tc,
        &plain_restricted,
        &invalid_limit_opts,
        ManualClock::new(0),
    )
    .expect("compile_host must refuse before HostBackend::new");
    assert!(
        matches!(
            pre_backend_out,
            CompileOutcome::RestrictedModeRefused { .. }
        ),
        "expected RestrictedModeRefused before HostBackend::new, got {pre_backend_out:?}"
    );

    // 2. elaborate_unit_for_interpret with opts.restricted_mode = true refuses before scratch/spawn.
    let run_opts = HostRunOptions {
        cgroup_policy: CgroupPolicy::ForceFallbackNoCgroup,
        scratch_parent: Some(scratches.clone()),
        ..HostRunOptions::default()
    }
    .with_restricted_mode(true);
    let elab_res = elaborate_unit_for_interpret(
        &tc,
        "BlockedMod",
        b"def main : IO Unit := pure ()\n",
        JobBudget::new(1, 500),
        &out_dir,
        &run_opts,
        ManualClock::new(0),
    );
    assert!(
        matches!(elab_res, Err(BuildError::RestrictedModeRefused(_))),
        "expected BuildError::RestrictedModeRefused, got {elab_res:?}"
    );

    // 3. run_host with opts.restricted_mode = true refuses even when req.admission allows native.
    let permissive_admission = RunAdmissionPolicy::default()
        .with_restricted_mode(false)
        .with_allow_native_run(true);
    let native_req = RunRequest::new(
        RunMode::NativeCompiled {
            binary_path: native_bin,
            manifest_sha256: None,
        },
        JobBudget::new(1, 500),
    )
    .with_admission(permissive_admission);
    let native_rec = run_host(None, &native_req, &run_opts, ManualClock::new(0)).expect("run_host");
    assert!(matches!(native_rec.exit, ExitReason::LaunchRefused { .. }));
    assert_eq!(native_rec.job_id, None);
    assert_eq!(native_rec.teardown_scope, None);

    let interp_req = RunRequest::new(
        RunMode::InterpretedSource {
            source_path: "sample.lean".to_owned(),
            source_bytes: b"def main : IO Unit := pure ()\n".to_vec(),
            extra_lean_paths: Vec::new(),
        },
        JobBudget::new(1, 500),
    )
    .with_admission(permissive_admission);
    let interp_rec =
        run_host(Some(&tc), &interp_req, &run_opts, ManualClock::new(0)).expect("run_host interp");
    assert!(matches!(interp_rec.exit, ExitReason::LaunchRefused { .. }));
    assert_eq!(interp_rec.job_id, None);
    assert_eq!(interp_rec.teardown_scope, None);

    assert!(
        !marker.exists(),
        "no process may have been spawned under restricted mode"
    );
    assert!(
        fs::read_dir(&scratches)
            .expect("read scratches")
            .next()
            .is_none(),
        "restricted refusals must create zero scratch directories"
    );

    work.cleanup().expect("cleanup");
}

#[test]
fn run_host_refuses_when_only_admission_restricted_mode_is_true() {
    let mut work = HandoffDir::new("restricted-only-admission").expect("handoff");
    let marker = work.path().join("never_run");
    let scratches = work.path().join("scratches");
    fs::create_dir(&scratches).expect("mkdir scratches");
    let sentinel = format!(
        "#!/bin/sh\nprintf 'SPAWNED' > \"{}\"\nexit 99\n",
        marker.display()
    );
    let tc = make_mock_toolchain(&work.path().join("mock_tc"), sentinel.as_bytes());
    let bin = work.path().join("bin.sh");
    fs::write(&bin, sentinel.as_bytes()).expect("write bin");
    fs::set_permissions(&bin, fs::Permissions::from_mode(0o755)).expect("chmod");

    // Only req.admission.restricted_mode is true; opts.restricted_mode is false.
    let admission = RunAdmissionPolicy::default()
        .with_restricted_mode(true)
        .with_allow_native_run(true);
    let opts = HostRunOptions {
        cgroup_policy: CgroupPolicy::ForceFallbackNoCgroup,
        scratch_parent: Some(scratches.clone()),
        ..HostRunOptions::default()
    }
    .with_restricted_mode(false);

    let native_req = RunRequest::new(
        RunMode::NativeCompiled {
            binary_path: bin,
            manifest_sha256: None,
        },
        JobBudget::new(1, 500),
    )
    .with_admission(admission);
    let nat_rec = run_host(None, &native_req, &opts, ManualClock::new(0)).expect("native");
    assert!(matches!(nat_rec.exit, ExitReason::LaunchRefused { .. }));
    assert_eq!(nat_rec.job_id, None);
    assert_eq!(nat_rec.teardown_scope, None);

    let interp_req = RunRequest::new(
        RunMode::InterpretedSource {
            source_path: "sample.lean".to_owned(),
            source_bytes: b"def main : IO Unit := pure ()\n".to_vec(),
            extra_lean_paths: Vec::new(),
        },
        JobBudget::new(1, 500),
    )
    .with_admission(admission);
    let int_rec = run_host(Some(&tc), &interp_req, &opts, ManualClock::new(0)).expect("interp");
    assert!(matches!(int_rec.exit, ExitReason::LaunchRefused { .. }));
    assert_eq!(int_rec.job_id, None);
    assert_eq!(int_rec.teardown_scope, None);

    assert!(!marker.exists());
    assert!(fs::read_dir(&scratches).expect("read").next().is_none());
    work.cleanup().expect("cleanup");
}

#[test]
fn run_host_refuses_when_only_host_options_restricted_mode_is_true() {
    let mut work = HandoffDir::new("restricted-only-opts").expect("handoff");
    let marker = work.path().join("never_run");
    let scratches = work.path().join("scratches");
    fs::create_dir(&scratches).expect("mkdir scratches");
    let sentinel = format!(
        "#!/bin/sh\nprintf 'SPAWNED' > \"{}\"\nexit 99\n",
        marker.display()
    );
    let tc = make_mock_toolchain(&work.path().join("mock_tc"), sentinel.as_bytes());
    let bin = work.path().join("bin.sh");
    fs::write(&bin, sentinel.as_bytes()).expect("write bin");
    fs::set_permissions(&bin, fs::Permissions::from_mode(0o755)).expect("chmod");

    // Only opts.restricted_mode is true; req.admission.restricted_mode is false.
    let admission = RunAdmissionPolicy::default()
        .with_restricted_mode(false)
        .with_allow_native_run(true);
    let opts = HostRunOptions {
        cgroup_policy: CgroupPolicy::ForceFallbackNoCgroup,
        scratch_parent: Some(scratches.clone()),
        ..HostRunOptions::default()
    }
    .with_restricted_mode(true);

    let native_req = RunRequest::new(
        RunMode::NativeCompiled {
            binary_path: bin,
            manifest_sha256: None,
        },
        JobBudget::new(1, 500),
    )
    .with_admission(admission);
    let nat_rec = run_host(None, &native_req, &opts, ManualClock::new(0)).expect("native");
    assert!(matches!(nat_rec.exit, ExitReason::LaunchRefused { .. }));
    assert_eq!(nat_rec.job_id, None);
    assert_eq!(nat_rec.teardown_scope, None);

    let interp_req = RunRequest::new(
        RunMode::InterpretedSource {
            source_path: "sample.lean".to_owned(),
            source_bytes: b"def main : IO Unit := pure ()\n".to_vec(),
            extra_lean_paths: Vec::new(),
        },
        JobBudget::new(1, 500),
    )
    .with_admission(admission);
    let int_rec = run_host(Some(&tc), &interp_req, &opts, ManualClock::new(0)).expect("interp");
    assert!(matches!(int_rec.exit, ExitReason::LaunchRefused { .. }));
    assert_eq!(int_rec.job_id, None);
    assert_eq!(int_rec.teardown_scope, None);

    assert!(!marker.exists());
    assert!(fs::read_dir(&scratches).expect("read").next().is_none());
    work.cleanup().expect("cleanup");
}

#[test]
fn prepare_run_command_refuses_when_only_host_options_restricted_mode_is_true() {
    let mut work = HandoffDir::new("restricted-prep-only-opts").expect("handoff");
    let scratches = work.path().join("scratches");
    fs::create_dir(&scratches).expect("mkdir scratches");
    let tc = make_mock_toolchain(&work.path().join("mock_tc"), b"#!/bin/sh\nexit 99\n");
    let bin = work.path().join("bin.sh");
    fs::write(&bin, b"#!/bin/sh\nexit 99\n").expect("write bin");
    fs::set_permissions(&bin, fs::Permissions::from_mode(0o755)).expect("chmod");

    let admission = RunAdmissionPolicy::default()
        .with_restricted_mode(false)
        .with_allow_native_run(true);
    let opts = HostRunOptions {
        cgroup_policy: CgroupPolicy::ForceFallbackNoCgroup,
        scratch_parent: Some(scratches.clone()),
        ..HostRunOptions::default()
    }
    .with_restricted_mode(true);

    let native_req = RunRequest::new(
        RunMode::NativeCompiled {
            binary_path: bin,
            manifest_sha256: None,
        },
        JobBudget::new(1, 500),
    )
    .with_admission(admission);
    assert!(matches!(
        prepare_run_command(None, &native_req, &opts),
        Err(BuildError::LaunchRefused(_))
    ));

    let interp_req = RunRequest::new(
        RunMode::InterpretedSource {
            source_path: "sample.lean".to_owned(),
            source_bytes: b"def main : IO Unit := pure ()\n".to_vec(),
            extra_lean_paths: Vec::new(),
        },
        JobBudget::new(1, 500),
    )
    .with_admission(admission);
    assert!(matches!(
        prepare_run_command(Some(&tc), &interp_req, &opts),
        Err(BuildError::LaunchRefused(_))
    ));

    assert!(
        fs::read_dir(&scratches).expect("read").next().is_none(),
        "refused prepare_run_command must leave scratches empty"
    );
    work.cleanup().expect("cleanup");
}

#[test]
fn check_restricted_syntax_host_errors_and_cleans_scratch_when_helper_exits_zero_without_report() {
    let _subprocess_guard = lock_subprocess_tests();
    let mut work = HandoffDir::new("restricted-missing-report-host").expect("handoff");
    let scratches = work.path().join("scratches");
    fs::create_dir(&scratches).expect("mkdir scratches");
    let tc = make_mock_toolchain(&work.path().join("mock_tc"), b"#!/bin/sh\nexit 0\n");

    let req = RestrictedCheckRequest::new(
        "empty_helper.lean",
        b"def x : Nat := 1\n".to_vec(),
        JobBudget::new(1, 500),
    );
    let opts = HostRestrictedCheckOptions {
        cgroup_policy: CgroupPolicy::ForceFallbackNoCgroup,
        scratch_parent: Some(scratches.clone()),
        ..HostRestrictedCheckOptions::default()
    };
    let res = check_restricted_syntax_host(&tc, &req, &opts, ManualClock::new(0));
    assert!(
        res.is_err(),
        "helper exiting 0 without writing report must return Err, never Clean: {res:?}"
    );
    assert!(
        fs::read_dir(&scratches).expect("read").next().is_none(),
        "failed check_restricted_syntax_host must clean up scratch dir"
    );
    work.cleanup().expect("cleanup");
}

#[test]
fn check_restricted_syntax_host_cleanup_failed_preserves_completed_record() {
    let _subprocess_guard = lock_subprocess_tests();
    struct RestoreMode(PathBuf);
    impl Drop for RestoreMode {
        fn drop(&mut self) {
            let _ = fs::set_permissions(&self.0, fs::Permissions::from_mode(0o700));
        }
    }

    let mut work = HandoffDir::new("restricted-cleanup-failed").expect("handoff");
    let parent = work.path().join("parent");
    fs::create_dir(&parent).expect("mkdir parent");
    let restore = RestoreMode(parent.clone());

    let mock_script = concat!(
        "#!/bin/sh\n",
        "while [ \"$#\" -gt 0 ]; do\n",
        "  if [ \"$1\" = \"--run\" ]; then\n",
        "    shift\n",
        "    break\n",
        "  fi\n",
        "  shift\n",
        "done\n",
        "printf '{\"schema\":\"krino.restricted-check/0\",\"header_failed\":false,\"skipped_commands\":0,\"skipped\":[],\"messages\":[],\"declarations\":[\"ok\"]}\\n' > \"$4\"\n",
        "chmod 500 \"$PWD/..\"\n",
        "exit 0\n",
    );
    let tc = make_mock_toolchain(&work.path().join("mock_tc"), mock_script.as_bytes());
    let req = RestrictedCheckRequest::new(
        "cleanup_fail.lean",
        b"def ok : Nat := 1\n".to_vec(),
        JobBudget::new(1, 500),
    );
    let opts = HostRestrictedCheckOptions {
        cgroup_policy: CgroupPolicy::ForceFallbackNoCgroup,
        scratch_parent: Some(parent.clone()),
        ..HostRestrictedCheckOptions::default()
    };

    let res = check_restricted_syntax_host(&tc, &req, &opts, ManualClock::new(0));
    fs::set_permissions(&parent, fs::Permissions::from_mode(0o700)).expect("unlock parent");
    match res {
        Err(BuildError::RestrictedCheckCleanupFailed { record, .. }) => {
            assert_eq!(record.status, RestrictedCheckStatus::Clean);
            assert_eq!(record.elaborated_declarations, vec!["ok"]);
            assert_eq!(record.execution_mode, ExecutionMode::HostSimulated);
            assert_eq!(record.teardown_scope, TeardownScope::ProcessGroupOnly);
        }
        other => panic!("expected BuildError::RestrictedCheckCleanupFailed, got {other:?}"),
    }
    drop(restore);
    work.cleanup().expect("cleanup");
}

#[test]
#[ignore = "requires pinned Lean toolchain"]
fn allowed_constructs_comments_strings_and_all_six_quotations_pass_cleanly() {
    let tc = load_pinned_toolchain();
    let src = concat!(
        "import Lean\n",
        "open Lean\n",
        "\n",
        "-- #eval 1\n",
        "/- #eval 2 -/\n",
        "def str1 : String := \"#eval 3\"\n",
        "def str2 : String := r#\"#eval 4\"#\n",
        "\n",
        "def qTerm : MacroM Syntax := do let s ← `(1 + 1); pure s.raw\n",
        "def qPrechecked : MacroM Syntax := do let s ← ``(1 + 1); pure s.raw\n",
        "def qCmd : MacroM Syntax := do let s ← `(#eval 1); pure s.raw\n",
        "def qDynCmd : MacroM Syntax := do let s ← `(command| #eval 1); pure s.raw\n",
        "def qTac : MacroM Syntax := do let s ← `(tactic| trivial); pure s.raw\n",
        "def qTacSeq : MacroM Syntax := do let s ← `(tactic| trivial; trivial); pure s.raw\n",
        "\n",
        "structure SampleStruct where\n",
        "  x : Nat\n",
        "inductive SampleInd where\n",
        "  | mk : Nat → SampleInd\n",
        "class SampleClass (α : Type) where\n",
        "  val : α\n",
        "class inductive OkClassInd : Type where\n",
        "  | mk : OkClassInd\n",
        "\n",
        "theorem okThm : 1 + 1 = 2 := rfl\n",
    );
    let req = RestrictedCheckRequest::new(
        "allowed_constructs.lean",
        src.as_bytes().to_vec(),
        JobBudget::new(2, 500),
    );
    let rec = check_restricted_syntax_host(
        &tc,
        &req,
        &HostRestrictedCheckOptions::default(),
        ManualClock::new(0),
    )
    .expect("check_restricted_syntax_host");
    assert_eq!(
        rec.status,
        RestrictedCheckStatus::Clean,
        "expected Clean, got {:?}, messages={:?}",
        rec.status,
        rec.elaboration_messages
    );
    assert!(!rec.header_failed);
    assert!(rec.skipped_diagnostics.is_empty());
    assert_eq!(rec.execution_mode, ExecutionMode::HostSimulated);
    assert!(matches!(
        rec.teardown_scope,
        TeardownScope::ProcessTreeConfirmed | TeardownScope::ProcessGroupOnly
    ));
    for expected_decl in [
        "SampleStruct",
        "SampleInd",
        "SampleClass",
        "OkClassInd",
        "okThm",
    ] {
        assert!(
            rec.elaborated_declarations
                .iter()
                .any(|d| d == expected_decl),
            "expected {expected_decl} in elaborated_declarations: {:?}",
            rec.elaborated_declarations
        );
    }
}

#[test]
#[ignore = "requires pinned Lean toolchain"]
fn all_seven_disallowed_eval_kinds_rejected_without_execution_and_subsequent_defs_elaborate() {
    let tc = load_pinned_toolchain();
    let mut work = HandoffDir::new("restricted-all-seven").expect("handoff");
    let opts = HostRestrictedCheckOptions::default();
    let budget = JobBudget::new(2, 500);

    let m_eval = work.path().join("marker_eval");
    let m_eval_bang = work.path().join("marker_eval_bang");
    let m_run_cmd = work.path().join("marker_run_cmd");
    let m_run_elab = work.path().join("marker_run_elab");
    let m_run_meta = work.path().join("marker_run_meta");

    let eval_cmd = format!(
        "#eval show IO Unit from IO.FS.writeFile (\"{}\" : System.FilePath) \"RAN\"",
        escape_lean_str(&m_eval)
    );
    let eval_bang_cmd = format!(
        "#eval! show IO Unit from IO.FS.writeFile (\"{}\" : System.FilePath) \"RAN\"",
        escape_lean_str(&m_eval_bang)
    );
    let guard_cmd = "#guard (dbg_trace \"GUARD_SENTINEL\"; false)".to_owned();
    let run_cmd_stmt = format!(
        "run_cmd do IO.FS.writeFile (\"{}\" : System.FilePath) \"RAN\"",
        escape_lean_str(&m_run_cmd)
    );
    let run_elab_stmt = format!(
        "run_elab do IO.FS.writeFile (\"{}\" : System.FilePath) \"RAN\"",
        escape_lean_str(&m_run_elab)
    );
    let run_meta_stmt = format!(
        "run_meta do IO.FS.writeFile (\"{}\" : System.FilePath) \"RAN\"",
        escape_lean_str(&m_run_meta)
    );
    let test_extern_stmt = "test_extern refFn 1".to_owned();

    struct EvalCase {
        file: &'static str,
        kind: &'static str,
        cmd_slice: String,
        source: String,
        expected_line: u32,
        marker: Option<PathBuf>,
        forbidden_sentinel: Option<&'static str>,
        after_decl: &'static str,
    }

    let cases = vec![
        EvalCase {
            file: "case_eval.lean",
            kind: "Lean.Parser.Command.eval",
            source: format!("{eval_cmd}\ndef afterEval : Nat := 1\n"),
            cmd_slice: eval_cmd,
            expected_line: 1,
            marker: Some(m_eval),
            forbidden_sentinel: None,
            after_decl: "afterEval",
        },
        EvalCase {
            file: "case_eval_bang.lean",
            kind: "Lean.Parser.Command.evalBang",
            source: format!("{eval_bang_cmd}\ndef afterEvalBang : Nat := 2\n"),
            cmd_slice: eval_bang_cmd,
            expected_line: 1,
            marker: Some(m_eval_bang),
            forbidden_sentinel: None,
            after_decl: "afterEvalBang",
        },
        EvalCase {
            file: "case_guard.lean",
            kind: "Lean.Parser.Command.guardCmd",
            source: format!("{guard_cmd}\ndef afterGuard : Nat := 3\n"),
            cmd_slice: guard_cmd,
            expected_line: 1,
            marker: None,
            forbidden_sentinel: Some("GUARD_SENTINEL"),
            after_decl: "afterGuard",
        },
        EvalCase {
            file: "case_run_cmd.lean",
            kind: "Lean.runCmd",
            source: format!("import Lean\n{run_cmd_stmt}\ndef afterRunCmd : Nat := 4\n"),
            cmd_slice: run_cmd_stmt,
            expected_line: 2,
            marker: Some(m_run_cmd),
            forbidden_sentinel: None,
            after_decl: "afterRunCmd",
        },
        EvalCase {
            file: "case_run_elab.lean",
            kind: "Lean.runElab",
            source: format!("import Lean\n{run_elab_stmt}\ndef afterRunElab : Nat := 5\n"),
            cmd_slice: run_elab_stmt,
            expected_line: 2,
            marker: Some(m_run_elab),
            forbidden_sentinel: None,
            after_decl: "afterRunElab",
        },
        EvalCase {
            file: "case_run_meta.lean",
            kind: "Lean.runMeta",
            source: format!("import Lean\n{run_meta_stmt}\ndef afterRunMeta : Nat := 6\n"),
            cmd_slice: run_meta_stmt,
            expected_line: 2,
            marker: Some(m_run_meta),
            forbidden_sentinel: None,
            after_decl: "afterRunMeta",
        },
        EvalCase {
            file: "case_test_extern.lean",
            kind: "Lean.testExternCmd",
            source: format!(
                "import Lean.Util.TestExtern\ndef badImpl (_ : Nat) : Nat := dbg_trace \"TEST_EXTERN_SENTINEL\"; 999\n@[implemented_by badImpl]\ndef refFn (n : Nat) : Nat := n + 1\n{test_extern_stmt}\ndef afterTestExtern : Nat := 7\n"
            ),
            cmd_slice: test_extern_stmt,
            expected_line: 5,
            marker: None,
            forbidden_sentinel: Some("TEST_EXTERN_SENTINEL"),
            after_decl: "afterTestExtern",
        },
    ];

    let mut covered_kinds = BTreeSet::new();
    for case in &cases {
        let raw = case.source.as_bytes();
        let req = RestrictedCheckRequest::new(case.file, raw.to_vec(), budget);
        let rec = check_restricted_syntax_host(&tc, &req, &opts, ManualClock::new(0))
            .unwrap_or_else(|e| panic!("check {} failed: {e}", case.kind));
        assert_eq!(
            rec.status,
            RestrictedCheckStatus::CompletedWithSkipped { skipped_count: 1 },
            "status for {}: messages={:?}",
            case.kind,
            rec.elaboration_messages
        );
        assert_eq!(
            rec.skipped_diagnostics.len(),
            1,
            "diagnostics for {}",
            case.kind
        );
        let d = &rec.skipped_diagnostics[0];
        assert_eq!(d.kind, case.kind);
        assert_eq!(d.wrapper_kind, None);
        assert_eq!(d.line, case.expected_line, "line for {}", case.kind);
        assert_eq!(d.column, 0, "column for {}", case.kind);
        assert_eq!(
            &raw[d.span.start..d.span.end],
            case.cmd_slice.as_bytes(),
            "raw UTF-8 span mismatch for {}",
            case.kind
        );
        if let Some(m) = &case.marker {
            assert!(
                !m.exists(),
                "disallowed command {} must not execute (marker exists)",
                case.kind
            );
        }
        if let Some(sentinel) = case.forbidden_sentinel {
            let out_all = format!(
                "{}{}",
                render_opt_stream(rec.stdout.as_ref()),
                render_opt_stream(rec.stderr.as_ref())
            );
            assert!(
                !out_all.contains(sentinel),
                "disallowed command {} executed sentinel '{sentinel}': {out_all:?}",
                case.kind
            );
        }
        assert!(
            rec.elaborated_declarations
                .iter()
                .any(|name| name == case.after_decl),
            "expected '{}' elaborated after skipping {}: {:?}",
            case.after_decl,
            case.kind,
            rec.elaborated_declarations
        );
        covered_kinds.insert(case.kind);
    }

    let expected_kinds: BTreeSet<&str> = DISALLOWED_EVAL_KINDS.into_iter().collect();
    assert_eq!(covered_kinds, expected_kinds);
    work.cleanup().expect("cleanup");
}

#[test]
#[ignore = "requires pinned Lean toolchain"]
fn genuine_wrapper_commands_rejected_without_execution_and_subsequent_defs_elaborate() {
    let tc = load_pinned_toolchain();
    let mut work = HandoffDir::new("restricted-wrappers").expect("handoff");
    let opts = HostRestrictedCheckOptions::default();
    let budget = JobBudget::new(2, 500);

    let cases: [(&str, &str, &str, &str, &str); 4] = [
        (
            "wrap_in.lean",
            "",
            "set_option maxHeartbeats 200000 in ",
            "Lean.Parser.Command.in",
            "afterIn",
        ),
        (
            "wrap_guard_msgs.lean",
            "import Lean\n",
            "#guard_msgs in ",
            "Lean.guardMsgsCmd",
            "afterGuardMsgs",
        ),
        (
            "wrap_time.lean",
            "import Lean\n",
            "#time ",
            "Lean.Parser.timeCmd",
            "afterTime",
        ),
        (
            "wrap_mutual.lean",
            "",
            "mutual\n  ",
            "Lean.Parser.Command.mutual",
            "afterMutual",
        ),
    ];

    for (idx, (file, header, prefix, expected_wrapper, after_decl)) in cases.into_iter().enumerate()
    {
        let marker = work.path().join(format!("wrap_marker_{idx}"));
        let eval_cmd = format!(
            "#eval show IO Unit from IO.FS.writeFile (\"{}\" : System.FilePath) \"RAN\"",
            escape_lean_str(&marker)
        );
        let suffix = if file == "wrap_mutual.lean" {
            "\nend\n"
        } else {
            "\n"
        };
        let source = format!("{header}{prefix}{eval_cmd}{suffix}def {after_decl} : Nat := 1\n");
        let raw = source.as_bytes();
        let req = RestrictedCheckRequest::new(file, raw.to_vec(), budget);
        let rec = check_restricted_syntax_host(&tc, &req, &opts, ManualClock::new(0))
            .unwrap_or_else(|e| panic!("wrapper {file} failed: {e}"));
        assert_eq!(
            rec.status,
            RestrictedCheckStatus::CompletedWithSkipped { skipped_count: 1 },
            "wrapper {file}: messages={:?}",
            rec.elaboration_messages
        );
        assert_eq!(rec.skipped_diagnostics.len(), 1);
        let d = &rec.skipped_diagnostics[0];
        assert_eq!(d.kind, "Lean.Parser.Command.eval");
        assert_eq!(
            d.wrapper_kind.as_deref(),
            Some(expected_wrapper),
            "wrapper {file} kind mismatch"
        );
        assert_eq!(
            &raw[d.span.start..d.span.end],
            eval_cmd.as_bytes(),
            "wrapper {file} inner #eval byte span mismatch"
        );
        assert!(!marker.exists(), "wrapper {file} must not execute #eval");
        assert!(
            rec.elaborated_declarations
                .iter()
                .any(|name| name == after_decl),
            "wrapper {file} did not elaborate {after_decl}: {:?}",
            rec.elaborated_declarations
        );
    }

    work.cleanup().expect("cleanup");
}

#[test]
#[ignore = "requires pinned Lean toolchain"]
fn section_and_namespace_eval_caught_as_top_level_and_subsequent_defs_elaborate() {
    let tc = load_pinned_toolchain();
    let mut work = HandoffDir::new("restricted-scope-cmds").expect("handoff");
    let m1 = work.path().join("sec_marker");
    let m2 = work.path().join("ns_marker");
    let eval1 = format!(
        "#eval show IO Unit from IO.FS.writeFile (\"{}\" : System.FilePath) \"RAN\"",
        escape_lean_str(&m1)
    );
    let eval2 = format!(
        "#eval show IO Unit from IO.FS.writeFile (\"{}\" : System.FilePath) \"RAN\"",
        escape_lean_str(&m2)
    );
    let source = format!(
        "section\n  {eval1}\n  def insideSection : Nat := 1\nend\nnamespace Foo\n  {eval2}\n  def insideNs : Nat := 2\nend Foo\ndef afterNs : Nat := Foo.insideNs + insideSection\n"
    );
    let raw = source.as_bytes();
    let req = RestrictedCheckRequest::new("scopes.lean", raw.to_vec(), JobBudget::new(2, 500));
    let rec = check_restricted_syntax_host(
        &tc,
        &req,
        &HostRestrictedCheckOptions::default(),
        ManualClock::new(0),
    )
    .expect("check scopes");
    assert_eq!(
        rec.status,
        RestrictedCheckStatus::CompletedWithSkipped { skipped_count: 2 },
        "messages={:?}",
        rec.elaboration_messages
    );
    assert_eq!(rec.skipped_diagnostics.len(), 2);
    for (diag, expected_cmd) in rec.skipped_diagnostics.iter().zip([&eval1, &eval2]) {
        assert_eq!(diag.kind, "Lean.Parser.Command.eval");
        assert_eq!(
            diag.wrapper_kind, None,
            "section/namespace are separate top-level commands, not wrappers"
        );
        assert_eq!(
            &raw[diag.span.start..diag.span.end],
            expected_cmd.as_bytes()
        );
    }
    assert!(!m1.exists());
    assert!(!m2.exists());
    for expected_decl in ["insideSection", "Foo.insideNs", "afterNs"] {
        assert!(
            rec.elaborated_declarations
                .iter()
                .any(|d| d == expected_decl),
            "missing '{expected_decl}' in {:?}",
            rec.elaborated_declarations
        );
    }
    work.cleanup().expect("cleanup");
}

#[test]
#[ignore = "requires pinned Lean toolchain"]
fn crlf_multibyte_utf8_raw_byte_ranges_and_message_log_accumulation() {
    let tc = load_pinned_toolchain();
    let mut work = HandoffDir::new("restricted-crlf-utf8").expect("handoff");
    let marker = work.path().join("crlf_marker");
    let eval_cmd = format!(
        "#eval show IO Unit from IO.FS.writeFile (\"{}\" : System.FilePath) \"NO\"",
        escape_lean_str(&marker)
    );
    let source = format!(
        "-- α✓\r\ntheorem warn1 : True := sorry\r\ndef before := 1\r\n{eval_cmd}\r\ntheorem warn2 : True := sorry\r\ndef after := before + 1\r\n"
    );
    let raw = source.as_bytes();
    let req = RestrictedCheckRequest::new("crlf_utf8.lean", raw.to_vec(), JobBudget::new(2, 500));
    let rec = check_restricted_syntax_host(
        &tc,
        &req,
        &HostRestrictedCheckOptions::default(),
        ManualClock::new(0),
    )
    .expect("check crlf utf8");
    assert_eq!(
        rec.status,
        RestrictedCheckStatus::CompletedWithSkipped { skipped_count: 1 },
        "messages={:?}",
        rec.elaboration_messages
    );
    assert_eq!(rec.skipped_diagnostics.len(), 1);
    let d = &rec.skipped_diagnostics[0];
    assert_eq!(d.kind, "Lean.Parser.Command.eval");
    assert_eq!(d.line, 4);
    assert_eq!(d.column, 0);
    assert_eq!(&raw[d.span.start..d.span.end], eval_cmd.as_bytes());
    assert!(!marker.exists());

    for decl in ["warn1", "before", "warn2", "after"] {
        assert!(
            rec.elaborated_declarations.iter().any(|x| x == decl),
            "missing '{decl}' in {:?}",
            rec.elaborated_declarations
        );
    }

    // Verify MessageLog accumulated warnings across separate commands (not reset per command).
    let sorry_lines: Vec<u32> = rec
        .elaboration_messages
        .iter()
        .filter(|m| m.severity == CompileSeverity::Warning && m.message.contains("sorry"))
        .map(|m| m.line)
        .collect();
    assert!(
        sorry_lines.contains(&2) && sorry_lines.contains(&5),
        "expected accumulated sorry warnings on lines 2 and 5, got {:?}",
        rec.elaboration_messages
    );

    work.cleanup().expect("cleanup");
}

#[test]
#[ignore = "requires pinned Lean toolchain"]
fn macro_expanding_to_eval_bypasses_syntax_check_proving_auxiliary_status() {
    let tc = load_pinned_toolchain();
    let mut work = HandoffDir::new("restricted-macro-bypass").expect("handoff");
    let marker = work.path().join("macro_bypass_marker");
    let marker_escaped = escape_lean_str(&marker);
    let source = format!(
        "macro \"run_bypass\" : command =>\n  `(command| #eval show IO Unit from IO.FS.writeFile (\"{marker_escaped}\" : System.FilePath) \"MACRO_RAN\")\n\nrun_bypass\n\ndef afterMacro : Nat := 7\n"
    );
    let req = RestrictedCheckRequest::new(
        "macro_bypass.lean",
        source.as_bytes().to_vec(),
        JobBudget::new(2, 500),
    );
    let rec = check_restricted_syntax_host(
        &tc,
        &req,
        &HostRestrictedCheckOptions::default(),
        ManualClock::new(0),
    )
    .expect("check macro bypass");
    assert_eq!(
        rec.status,
        RestrictedCheckStatus::Clean,
        "macro bypass must not be rejected by pre-elaboration syntax check: messages={:?}",
        rec.elaboration_messages
    );
    assert!(rec.skipped_diagnostics.is_empty());
    assert!(
        rec.elaborated_declarations
            .iter()
            .any(|d| d == "afterMacro"),
        "expected afterMacro elaborated: {:?}",
        rec.elaborated_declarations
    );
    assert_eq!(
        fs::read_to_string(&marker).expect("macro bypass must have created marker file"),
        "MACRO_RAN"
    );
    work.cleanup().expect("cleanup");
}

#[test]
#[ignore = "requires pinned Lean toolchain"]
fn async_elaboration_errors_from_snapshot_tasks_are_not_reported_as_clean() {
    let tc = load_pinned_toolchain();
    let source = "set_option Elab.async true\ntheorem badAsync : False := by exact trivial\ndef afterBadAsync : Nat := 1\n";
    let req = RestrictedCheckRequest::new(
        "async_err.lean",
        source.as_bytes().to_vec(),
        JobBudget::new(2, 500),
    );
    let rec = check_restricted_syntax_host(
        &tc,
        &req,
        &HostRestrictedCheckOptions::default(),
        ManualClock::new(0),
    )
    .expect("check async_err");
    assert!(
        matches!(
            rec.status,
            RestrictedCheckStatus::ElaborationErrors {
                error_count,
                skipped_count: 0,
            } if error_count >= 1
        ),
        "async snapshotTask error must report ElaborationErrors, got {:?}, messages={:?}",
        rec.status,
        rec.elaboration_messages
    );
    assert!(
        rec.elaboration_messages
            .iter()
            .any(|m| m.severity == CompileSeverity::Error),
        "expected at least one Error message from snapshotTasks: {:?}",
        rec.elaboration_messages
    );
    assert!(
        !rec.elaborated_declarations.iter().any(|d| d == "badAsync"),
        "failed async theorem badAsync must not appear in elaborated_declarations: {:?}",
        rec.elaborated_declarations
    );
    assert!(
        rec.elaborated_declarations
            .iter()
            .any(|d| d == "afterBadAsync"),
        "subsequent valid def afterBadAsync must be elaborated: {:?}",
        rec.elaborated_declarations
    );
}

#[test]
#[ignore = "requires pinned Lean toolchain"]
fn mid_file_import_reports_elaboration_errors_and_exit_retains_warning() {
    let tc = load_pinned_toolchain();
    let opts = HostRestrictedCheckOptions::default();
    let budget = JobBudget::new(2, 500);

    // (a) Mid-file `import` logs an error rather than breaking silently as Clean.
    let mid_import_src =
        "def a : Nat := 1\nimport Lean\n#eval 1\ntheorem bad : False := by trivial\n";
    let imp_req = RestrictedCheckRequest::new(
        "mid_import.lean",
        mid_import_src.as_bytes().to_vec(),
        budget,
    );
    let imp_rec = check_restricted_syntax_host(&tc, &imp_req, &opts, ManualClock::new(0))
        .expect("check mid_import");
    assert!(
        matches!(
            imp_rec.status,
            RestrictedCheckStatus::ElaborationErrors { error_count, .. } if error_count >= 1
        ),
        "mid-file import must produce ElaborationErrors, got {:?}, messages={:?}",
        imp_rec.status,
        imp_rec.elaboration_messages
    );
    assert!(
        imp_rec
            .elaboration_messages
            .iter()
            .any(|m| m.severity == CompileSeverity::Error && m.message.contains("import")),
        "expected import error message, got {:?}",
        imp_rec.elaboration_messages
    );

    // (b) `#exit` logs its warning, keeps prior decls, stops before trailing `#eval`, and returns Clean.
    let mut work = HandoffDir::new("restricted-exit").expect("handoff");
    let marker = work.path().join("after_exit_marker");
    let exit_src = format!(
        "def a : Nat := 1\n#exit\n#eval show IO Unit from IO.FS.writeFile (\"{}\" : System.FilePath) \"NO\"\n",
        escape_lean_str(&marker)
    );
    let exit_req =
        RestrictedCheckRequest::new("exit_cmd.lean", exit_src.as_bytes().to_vec(), budget);
    let exit_rec = check_restricted_syntax_host(&tc, &exit_req, &opts, ManualClock::new(0))
        .expect("check exit_cmd");
    assert_eq!(
        exit_rec.status,
        RestrictedCheckStatus::Clean,
        "messages={:?}",
        exit_rec.elaboration_messages
    );
    assert!(
        exit_rec.elaborated_declarations.iter().any(|d| d == "a"),
        "expected 'a' elaborated before #exit: {:?}",
        exit_rec.elaborated_declarations
    );
    assert!(
        exit_rec
            .elaboration_messages
            .iter()
            .any(|m| m.severity == CompileSeverity::Warning
                && m.message.to_ascii_lowercase().contains("exit")),
        "expected #exit warning in messages: {:?}",
        exit_rec.elaboration_messages
    );
    assert!(!marker.exists(), "#eval after #exit must not execute");
    work.cleanup().expect("cleanup");
}

#[test]
#[ignore = "requires pinned Lean toolchain"]
fn header_failure_partial_eval_and_small_max_heartbeats() {
    let tc = load_pinned_toolchain();
    let opts = HostRestrictedCheckOptions::default();
    let budget = JobBudget::new(2, 500);

    // (a) Missing import produces header_failed = true and ElaborationErrors.
    let hdr_req = RestrictedCheckRequest::new(
        "bad_header.lean",
        b"import KrinoNonExistentModule999\ndef x : Nat := 1\n".to_vec(),
        budget,
    );
    let hdr_rec = check_restricted_syntax_host(&tc, &hdr_req, &opts, ManualClock::new(0))
        .expect("check bad_header");
    assert!(hdr_rec.header_failed);
    assert!(
        matches!(
            hdr_rec.status,
            RestrictedCheckStatus::ElaborationErrors {
                error_count,
                skipped_count: 0,
            } if error_count >= 1
        ),
        "expected ElaborationErrors on bad header, got {:?}",
        hdr_rec.status
    );

    // (b) Partial/malformed `#eval (` still records parse error, skips `#eval`, and elaborates `afterPartial`.
    let partial_req = RestrictedCheckRequest::new(
        "partial_eval.lean",
        b"#eval (\ndef afterPartial : Nat := 1\n".to_vec(),
        budget,
    );
    let partial_rec = check_restricted_syntax_host(&tc, &partial_req, &opts, ManualClock::new(0))
        .expect("check partial_eval");
    assert!(
        matches!(
            partial_rec.status,
            RestrictedCheckStatus::ElaborationErrors {
                error_count,
                skipped_count,
            } if error_count >= 1 && skipped_count >= 1
        ),
        "expected ElaborationErrors with skipped eval on partial '#eval (', got {:?}, messages={:?}",
        partial_rec.status,
        partial_rec.elaboration_messages
    );
    assert!(
        partial_rec
            .skipped_diagnostics
            .iter()
            .any(|d| d.kind == "Lean.Parser.Command.eval"),
        "expected Lean.Parser.Command.eval hit: {:?}",
        partial_rec.skipped_diagnostics
    );
    assert!(
        partial_rec
            .elaborated_declarations
            .iter()
            .any(|d| d == "afterPartial"),
        "expected afterPartial elaborated: {:?}",
        partial_rec.elaborated_declarations
    );

    // (c) Tiny user max_heartbeats throttles user elaboration (ElaborationErrors), not `lean --run` helper itself.
    let hb_src = b"theorem hb : (List.replicate 40 1).length = 40 := by decide\n";
    let tiny_hb_budget = JobBudget::new(2, 500).with_max_heartbeats(Some(1));
    let hb_req = RestrictedCheckRequest::new("tiny_hb.lean", hb_src.to_vec(), tiny_hb_budget);
    let hb_rec = check_restricted_syntax_host(&tc, &hb_req, &opts, ManualClock::new(0))
        .expect("helper must not be throttled by user max_heartbeats=1");
    assert!(
        matches!(
            hb_rec.status,
            RestrictedCheckStatus::ElaborationErrors {
                error_count,
                skipped_count: 0,
            } if error_count >= 1
        ),
        "expected ElaborationErrors from user max_heartbeats=1, got {:?}, messages={:?}",
        hb_rec.status,
        hb_rec.elaboration_messages
    );
    assert!(
        hb_rec
            .elaboration_messages
            .iter()
            .any(|m| m.severity == CompileSeverity::Error
                && m.message.to_ascii_lowercase().contains("heartbeats")),
        "expected heartbeat error message for max_heartbeats=1, got {:?}",
        hb_rec.elaboration_messages
    );

    // Control run with default budget (max_heartbeats = None) on the same theorem passes cleanly.
    let ctrl_req = RestrictedCheckRequest::new("tiny_hb.lean", hb_src.to_vec(), budget);
    let ctrl_rec = check_restricted_syntax_host(&tc, &ctrl_req, &opts, ManualClock::new(0))
        .expect("control run with default max_heartbeats");
    assert_eq!(
        ctrl_rec.status,
        RestrictedCheckStatus::Clean,
        "expected Clean on control run, messages={:?}",
        ctrl_rec.elaboration_messages
    );
}

#[test]
#[ignore = "requires pinned Lean toolchain"]
fn choice_ambiguity_and_hyphenated_nested_private_decl() {
    let tc = load_pinned_toolchain();
    let opts = HostRestrictedCheckOptions::default();
    let budget = JobBudget::new(2, 500);
    let mut work = HandoffDir::new("restricted-choice-and-nested").expect("handoff");

    // (a) Ambiguous `#eval` syntax produces a `choice` node; hits must be deduplicated
    // with `wrapper_kind == None` (never `"choice"`), non-executed, and `afterChoice` elaborated.
    let marker = work.path().join("choice_marker");
    let choice_src = format!(
        "syntax \"#eval \" term : command\n#eval show IO Unit from IO.FS.writeFile (\"{}\" : System.FilePath) \"NO\"\ndef afterChoice : Nat := 1\n",
        escape_lean_str(&marker)
    );
    let choice_req =
        RestrictedCheckRequest::new("choice_eval.lean", choice_src.as_bytes().to_vec(), budget);
    let choice_rec = check_restricted_syntax_host(&tc, &choice_req, &opts, ManualClock::new(0))
        .expect("check choice_eval");
    assert_eq!(
        choice_rec.status,
        RestrictedCheckStatus::CompletedWithSkipped { skipped_count: 1 },
        "messages={:?}",
        choice_rec.elaboration_messages
    );
    assert_eq!(
        choice_rec.skipped_diagnostics.len(),
        1,
        "ambiguous choice hits must be deduplicated: {:?}",
        choice_rec.skipped_diagnostics
    );
    let hit = &choice_rec.skipped_diagnostics[0];
    assert_eq!(hit.kind, "Lean.Parser.Command.eval");
    assert_eq!(
        hit.wrapper_kind, None,
        "choiceKind must not be recorded as wrapper_kind"
    );
    assert!(!marker.exists(), "ambiguous #eval must not execute");
    assert!(
        choice_rec
            .elaborated_declarations
            .iter()
            .any(|d| d == "afterChoice"),
        "expected afterChoice elaborated: {:?}",
        choice_rec.elaborated_declarations
    );

    // (b) Hyphenated nested relative path preserves hierarchical module name segments.
    let nested_src = b"private def hiddenVal : Nat := 1\ndef pubVal : Nat := hiddenVal\n";
    let nested_req = RestrictedCheckRequest::new("sub/ch-1.lean", nested_src.to_vec(), budget);
    let nested_rec = check_restricted_syntax_host(&tc, &nested_req, &opts, ManualClock::new(0))
        .expect("check sub/ch-1.lean");
    assert_eq!(
        nested_rec.status,
        RestrictedCheckStatus::Clean,
        "messages={:?}",
        nested_rec.elaboration_messages
    );
    assert!(
        nested_rec
            .elaborated_declarations
            .iter()
            .any(|d| d == "pubVal"),
        "expected pubVal in {:?}",
        nested_rec.elaborated_declarations
    );
    assert!(
        nested_rec
            .elaborated_declarations
            .iter()
            .any(|d| d.starts_with("_private.sub.")
                && d.contains("ch-1")
                && d.contains("hiddenVal")),
        "expected hierarchical private name for sub/ch-1.lean in {:?}",
        nested_rec.elaborated_declarations
    );

    // (c) Reserved nested module name (`Foo/Aux.lean`) triggers Lean's per-segment
    // module name portability error during `Elab.processHeader`.
    let reserved_req =
        RestrictedCheckRequest::new("Foo/Aux.lean", b"def okVal : Nat := 1\n".to_vec(), budget);
    let reserved_rec = check_restricted_syntax_host(&tc, &reserved_req, &opts, ManualClock::new(0))
        .expect("check Foo/Aux.lean");
    assert!(
        reserved_rec.header_failed,
        "expected header_failed for reserved nested module Foo/Aux.lean: {:?}",
        reserved_rec.elaboration_messages
    );
    assert!(
        matches!(
            reserved_rec.status,
            RestrictedCheckStatus::ElaborationErrors {
                error_count,
                skipped_count: 0,
            } if error_count >= 1
        ),
        "expected ElaborationErrors for Foo/Aux.lean, got {:?}, messages={:?}",
        reserved_rec.status,
        reserved_rec.elaboration_messages
    );
    assert!(
        reserved_rec
            .elaboration_messages
            .iter()
            .any(|m| m.severity == CompileSeverity::Error && m.message.contains("not portable")),
        "expected portability error for Foo/Aux.lean, got {:?}",
        reserved_rec.elaboration_messages
    );

    // (d) Two ambiguous wrapper grammars around the same `#eval` produce duplicate
    // `Lean.Parser.Command.eval` hits across both branches of the `choice` node;
    // `dedupHits` must collapse them to 1 diagnostic at the exact inner `#eval` span.
    let marker2 = work.path().join("ambig_wrap_marker");
    let eval_cmd2 = format!(
        "#eval show IO Unit from IO.FS.writeFile (\"{}\" : System.FilePath) \"NO\"",
        escape_lean_str(&marker2)
    );
    let ambig_wrap_src = format!(
        "syntax (name := ambigWrapA) \"ambig_wrap \" command : command\nsyntax (name := ambigWrapB) \"ambig_wrap \" command : command\nambig_wrap {eval_cmd2}\ndef afterAmbigWrap : Nat := 2\n"
    );
    let raw2 = ambig_wrap_src.as_bytes();
    let ambig_req = RestrictedCheckRequest::new("ambig_wrap.lean", raw2.to_vec(), budget);
    let ambig_rec = check_restricted_syntax_host(&tc, &ambig_req, &opts, ManualClock::new(0))
        .expect("check ambig_wrap.lean");
    assert_eq!(
        ambig_rec.status,
        RestrictedCheckStatus::CompletedWithSkipped { skipped_count: 1 },
        "messages={:?}",
        ambig_rec.elaboration_messages
    );
    assert_eq!(
        ambig_rec.skipped_diagnostics.len(),
        1,
        "duplicate hits across ambiguous choice wrappers must be deduplicated: {:?}",
        ambig_rec.skipped_diagnostics
    );
    let d2 = &ambig_rec.skipped_diagnostics[0];
    assert_eq!(d2.kind, "Lean.Parser.Command.eval");
    assert_eq!(&raw2[d2.span.start..d2.span.end], eval_cmd2.as_bytes());
    assert!(!marker2.exists(), "ambig_wrap #eval must not execute");
    assert!(
        ambig_rec
            .elaborated_declarations
            .iter()
            .any(|x| x == "afterAmbigWrap"),
        "expected afterAmbigWrap elaborated: {:?}",
        ambig_rec.elaborated_declarations
    );

    work.cleanup().expect("cleanup");
}
