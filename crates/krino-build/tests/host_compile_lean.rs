//! Linux integration tests compiling all six frozen Lean 4.37.1 samples
//! natively through `krino-build` against the pinned Lean release package.

#![cfg(target_os = "linux")]
#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::fs;
use std::io::Write;
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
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
    ArtifactFormat, BuildError, CANONICAL_PREFIX_MAP_OPTION, CompileErrorClass, CompileOutcome,
    CompileRequest, CompileSeverity, CompileStage, HostCompileOptions, PinnedToolchain,
    ProgramDigests, SizeLimits, compile_host, parse_json_lenient, sha256_hex,
};
use krino_job::{
    CgroupPolicy, ExecRight, FailureReason, HandoffDir, JobBudget, ManualClock, OutputLimits,
    StreamLimit, TerminalState,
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
    let mut section = String::new();
    let mut version = String::new();
    let mut commit = String::new();
    let mut pkg_sha = String::new();
    let mut programs = BTreeMap::new();
    let mut files = BTreeMap::new();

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
        let key = k.trim().trim_matches('"');
        let val = v.trim().trim_matches('"');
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
    assert!(
        !version.is_empty(),
        "missing version in toolchain/lean.toml"
    );
    assert!(!commit.is_empty(), "missing commit in toolchain/lean.toml");
    assert!(
        !pkg_sha.is_empty(),
        "missing package sha256 in toolchain/lean.toml"
    );
    assert!(
        files.contains_key("include/lean/config.h"),
        "missing [files].\"include/lean/config.h\" in toolchain/lean.toml"
    );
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

#[derive(Debug, PartialEq, Eq)]
struct CorpusCase {
    tag: String,
    file: String,
    exit: i32,
    args: Vec<String>,
    stdin: Option<Vec<u8>>,
    expected_stdout: Option<String>,
    expected_stderr_contains: Vec<String>,
}

fn parse_toml_string(raw: &str) -> String {
    parse_json_lenient(raw)
        .expect("valid TOML basic string")
        .as_str()
        .expect("string value")
        .to_owned()
}

fn parse_toml_string_array(raw: &str) -> Vec<String> {
    parse_json_lenient(raw)
        .expect("valid TOML string array")
        .as_array()
        .expect("array value")
        .iter()
        .map(|v| v.as_str().expect("string element").to_owned())
        .collect()
}

fn load_corpus_cases() -> Vec<CorpusCase> {
    struct RawCase {
        tag: String,
        file: String,
        exit: Option<i32>,
        args: Vec<String>,
        stdin: Option<Vec<u8>>,
        expected_stdout: Option<String>,
        expected_stderr_contains: Vec<String>,
        has_for: bool,
    }
    let finish = |raw: RawCase| -> CorpusCase {
        assert!(!raw.tag.is_empty(), "case missing name");
        assert!(raw.has_for, "case '{}' missing `for`", raw.tag);
        let exit = raw
            .exit
            .unwrap_or_else(|| panic!("case '{}' missing `exit`", raw.tag));
        CorpusCase {
            tag: raw.tag,
            file: raw.file,
            exit,
            args: raw.args,
            stdin: raw.stdin,
            expected_stdout: raw.expected_stdout,
            expected_stderr_contains: raw.expected_stderr_contains,
        }
    };

    let manifest = fs::read_to_string(corpus_build_dir().join("corpus.toml"))
        .expect("read corpus/build/corpus.toml");
    let mut cases: Vec<CorpusCase> = Vec::new();
    let mut cur: Option<RawCase> = None;

    for raw in manifest.lines() {
        let line = raw.trim();
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        if line == "[[case]]" {
            if let Some(done) = cur.take() {
                cases.push(finish(done));
            }
            cur = Some(RawCase {
                tag: String::new(),
                file: String::new(),
                exit: None,
                args: Vec::new(),
                stdin: None,
                expected_stdout: None,
                expected_stderr_contains: Vec::new(),
                has_for: false,
            });
        } else if let Some(case) = cur.as_mut() {
            if let Some(rest) = line.strip_prefix("name = ") {
                let name = parse_toml_string(rest);
                case.file = format!("{name}.lean");
                case.tag = name;
            } else if let Some(rest) = line.strip_prefix("exit = ") {
                case.exit = Some(rest.parse::<i32>().expect("integer exit"));
            } else if let Some(rest) = line.strip_prefix("args = ") {
                case.args = parse_toml_string_array(rest);
            } else if let Some(rest) = line.strip_prefix("stdin = ") {
                case.stdin = Some(parse_toml_string(rest).into_bytes());
            } else if let Some(rest) = line.strip_prefix("expected_stdout = ") {
                case.expected_stdout = Some(parse_toml_string(rest));
            } else if let Some(rest) = line.strip_prefix("expected_stderr_contains = ") {
                case.expected_stderr_contains = parse_toml_string_array(rest);
            } else if let Some(rest) = line.strip_prefix("for = ") {
                assert!(
                    !parse_toml_string(rest).trim().is_empty(),
                    "empty `for` description in corpus.toml"
                );
                case.has_for = true;
            } else {
                panic!("unknown corpus.toml key: {line}");
            }
        } else {
            panic!("unexpected corpus.toml line before [[case]]: {line}");
        }
    }
    if let Some(done) = cur.take() {
        cases.push(finish(done));
    }
    cases
}

#[test]
fn corpus_build_toml_cases_are_complete_and_valid() {
    let cases = load_corpus_cases();
    assert_eq!(cases.len(), 6, "expected 6 frozen build corpus cases");
    let dir = corpus_build_dir();
    for case in &cases {
        assert!(!case.tag.is_empty());
        assert!(dir.join(&case.file).is_file(), "missing {}", case.file);
        assert!(
            !(129..=192).contains(&case.exit),
            "case {} exit {} overlaps signal range",
            case.tag,
            case.exit
        );
        assert!(
            case.expected_stdout.is_some(),
            "case {} must declare expected_stdout",
            case.tag
        );
    }
}

#[test]
fn compile_host_rejects_invalid_source_paths_before_launching() {
    let mut tc_dir = HandoffDir::new("mock-tc-invalid-src").expect("mock tc dir");
    let bin_dir = tc_dir.path().join("bin");
    let inc_dir = tc_dir.path().join("include").join("lean");
    fs::create_dir_all(&bin_dir).expect("mkdir bin");
    fs::create_dir_all(&inc_dir).expect("mkdir include");
    for prog in ["lean", "leanc", "clang", "ld.lld"] {
        fs::write(bin_dir.join(prog), format!("placeholder-{prog}\n")).expect("write prog");
    }
    let cfg_text = "#pragma once\n#define LEAN_IS_STAGE0 0\n";
    fs::write(inc_dir.join("config.h"), cfg_text).expect("write config.h");
    let expected = ProgramDigests {
        lean: sha256_hex(b"placeholder-lean\n"),
        leanc: sha256_hex(b"placeholder-leanc\n"),
        clang: sha256_hex(b"placeholder-clang\n"),
        ld_lld: sha256_hex(b"placeholder-ld.lld\n"),
    };
    let fake_tc = PinnedToolchain::load(
        tc_dir.path(),
        "4.37.1",
        "0".repeat(40),
        Vec::new(),
        "a".repeat(64),
        &expected,
        &sha256_hex(cfg_text.as_bytes()),
    )
    .expect("load mock toolchain");
    let mut work = HandoffDir::new("bad-source-paths").expect("handoff dir");
    let scratch_name = "must_not_be_created";
    let opts = HostCompileOptions {
        scratch_parent: Some(work.path().to_path_buf()),
        scratch_dir_name: Some(scratch_name.to_owned()),
        ..HostCompileOptions::default()
    };

    for (idx, bad_path) in [
        "--plugin=plugin/x.so",
        "-o",
        "sub/-x.lean",
        "M.c",
        ".lean",
        "sub/.lean",
    ]
    .iter()
    .enumerate()
    {
        let out = work.path().join(format!("bad_{idx}"));
        let req = CompileRequest::new(
            *bad_path,
            b"def main : IO Unit := pure ()\n".to_vec(),
            JobBudget::new(1, 500),
            &out,
        );
        assert!(
            matches!(
                compile_host(&fake_tc, &req, &opts, ManualClock::new(0)),
                Err(BuildError::InvalidRequest(_))
            ),
            "path '{bad_path}' must fail before launch"
        );
        assert!(!out.exists(), "no artifact must exist for '{bad_path}'");
        assert!(
            !work.path().join(scratch_name).exists(),
            "no scratch dir must be created for '{bad_path}'"
        );
    }

    work.cleanup().expect("cleanup");
    tc_dir.cleanup().expect("cleanup tc");
}

#[test]
fn compile_host_surfaces_cleanup_failed_when_scratch_parent_locked() {
    let _subprocess_guard = lock_subprocess_tests();
    struct RestoreMode(PathBuf);
    impl Drop for RestoreMode {
        fn drop(&mut self) {
            let _ = fs::set_permissions(&self.0, fs::Permissions::from_mode(0o700));
        }
    }

    let mut tc_dir = HandoffDir::new("mock-tc-cleanup-fail").expect("mock tc");
    let bin_dir = tc_dir.path().join("bin");
    let inc_dir = tc_dir.path().join("include").join("lean");
    fs::create_dir_all(&bin_dir).expect("mkdir bin");
    fs::create_dir_all(&inc_dir).expect("mkdir inc");

    let lean_script = b"#!/bin/sh\nchmod 500 \"$PWD/..\"\nexit 1\n";
    fs::write(bin_dir.join("lean"), lean_script).expect("write lean");
    fs::set_permissions(bin_dir.join("lean"), fs::Permissions::from_mode(0o755))
        .expect("chmod lean");
    for prog in ["leanc", "clang", "ld.lld"] {
        fs::write(bin_dir.join(prog), format!("stub-{prog}\n")).expect("write stub");
    }
    let cfg_text = "#define LEAN_IS_STAGE0 0\n";
    fs::write(inc_dir.join("config.h"), cfg_text).expect("write config.h");
    let expected = ProgramDigests {
        lean: sha256_hex(lean_script),
        leanc: sha256_hex(b"stub-leanc\n"),
        clang: sha256_hex(b"stub-clang\n"),
        ld_lld: sha256_hex(b"stub-ld.lld\n"),
    };
    let tc = PinnedToolchain::load(
        tc_dir.path(),
        "4.37.1",
        "0".repeat(40),
        Vec::new(),
        "a".repeat(64),
        &expected,
        &sha256_hex(cfg_text.as_bytes()),
    )
    .expect("load mock tc");

    let mut work = HandoffDir::new("compile-cleanup-fail").expect("work");
    let parent = work.path().join("parent");
    fs::create_dir(&parent).expect("mkdir parent");
    let restore = RestoreMode(parent.clone());
    let out = work.path().join("out_bin");
    let req = CompileRequest::new(
        "a.lean",
        b"def main : IO Unit := pure ()\n".to_vec(),
        JobBudget::new(1, 500),
        &out,
    );
    let opts = HostCompileOptions {
        cgroup_policy: CgroupPolicy::ForceFallbackNoCgroup,
        scratch_parent: Some(parent.clone()),
        scratch_dir_name: Some("s".to_owned()),
        ..HostCompileOptions::default()
    };
    let res = compile_host(&tc, &req, &opts, ManualClock::new(0));
    fs::set_permissions(&parent, fs::Permissions::from_mode(0o700)).expect("unlock parent");
    match res {
        Err(BuildError::CleanupFailed {
            artifact_written,
            prior,
            ..
        }) => {
            assert!(!artifact_written);
            assert!(matches!(*prior, Ok(CompileOutcome::CompileError { .. })));
        }
        other => panic!("expected CleanupFailed preserving CompileError, got {other:?}"),
    }
    drop(restore);
    work.cleanup().expect("cleanup work");
    tc_dir.cleanup().expect("cleanup tc");
}

#[test]
fn compile_host_returns_stopped_when_worker_killed_by_signal() {
    let _subprocess_guard = lock_subprocess_tests();
    let mut tc_dir = HandoffDir::new("mock-tc-signal-kill").expect("mock tc");
    let bin_dir = tc_dir.path().join("bin");
    let inc_dir = tc_dir.path().join("include").join("lean");
    fs::create_dir_all(&bin_dir).expect("mkdir bin");
    fs::create_dir_all(&inc_dir).expect("mkdir inc");

    let lean_script = b"#!/bin/sh\nkill -9 $$\n";
    fs::write(bin_dir.join("lean"), lean_script).expect("write lean");
    fs::set_permissions(bin_dir.join("lean"), fs::Permissions::from_mode(0o755))
        .expect("chmod lean");
    for prog in ["leanc", "clang", "ld.lld"] {
        fs::write(bin_dir.join(prog), format!("stub-{prog}\n")).expect("write stub");
    }
    let cfg_text = "#define LEAN_IS_STAGE0 0\n";
    fs::write(inc_dir.join("config.h"), cfg_text).expect("write config.h");
    let expected = ProgramDigests {
        lean: sha256_hex(lean_script),
        leanc: sha256_hex(b"stub-leanc\n"),
        clang: sha256_hex(b"stub-clang\n"),
        ld_lld: sha256_hex(b"stub-ld.lld\n"),
    };
    let tc = PinnedToolchain::load(
        tc_dir.path(),
        "4.37.1",
        "0".repeat(40),
        Vec::new(),
        "a".repeat(64),
        &expected,
        &sha256_hex(cfg_text.as_bytes()),
    )
    .expect("load mock tc");

    let mut work = HandoffDir::new("compile-signal-kill").expect("work");
    let out = work.path().join("out_bin");
    let req = CompileRequest::new(
        "a.lean",
        b"def main : IO Unit := pure ()\n".to_vec(),
        JobBudget::new(1, 500),
        &out,
    );
    let opts = HostCompileOptions {
        cgroup_policy: CgroupPolicy::ForceFallbackNoCgroup,
        ..HostCompileOptions::default()
    };
    match compile_host(&tc, &req, &opts, ManualClock::new(0)).expect("compile_host result") {
        CompileOutcome::Stopped { terminal, stages } => {
            assert!(!terminal.is_succeeded());
            assert_eq!(terminal, TerminalState::Failed(FailureReason::WorkerCrash));
            assert_eq!(stages.len(), 1);
            assert!(!stages[0].succeeded);
            assert!(stages[0].exit_code.is_none());
        }
        other => panic!("expected CompileOutcome::Stopped, got {other:?}"),
    }
    assert!(!out.exists());

    work.cleanup().expect("cleanup work");
    tc_dir.cleanup().expect("cleanup tc");
}

#[test]
fn compile_host_enforces_c_compile_object_size_limit() {
    let _subprocess_guard = lock_subprocess_tests();
    let mut tc_dir = HandoffDir::new("mock-tc-obj-limit").expect("mock tc");
    let bin_dir = tc_dir.path().join("bin");
    let inc_dir = tc_dir.path().join("include").join("lean");
    fs::create_dir_all(&bin_dir).expect("mkdir bin");
    fs::create_dir_all(&inc_dir).expect("mkdir inc");

    let lean_script = b"#!/bin/sh\n\
ofile=\"\"\n\
cfile=\"\"\n\
while [ $# -gt 0 ]; do\n\
  case \"$1\" in\n\
    -o) ofile=\"$2\"; shift 2 ;;\n\
    -c) cfile=\"$2\"; shift 2 ;;\n\
    *) shift ;;\n\
  esac\n\
done\n\
[ -n \"$ofile\" ] && [ -n \"$cfile\" ] || exit 2\n\
: > \"$ofile\"\n\
head -c 512 /dev/zero > \"$cfile\"\n";
    let leanc_script = b"#!/bin/sh\n\
if [ \"$1\" != \"-c\" ]; then\n\
  exit 99\n\
fi\n\
while [ $# -gt 0 ]; do\n\
  if [ \"$1\" = \"-o\" ]; then\n\
    head -c 4096 /dev/zero > \"$2\"\n\
    exit 0\n\
  fi\n\
  shift\n\
done\n\
exit 2\n";
    fs::write(bin_dir.join("lean"), lean_script).expect("write lean");
    fs::set_permissions(bin_dir.join("lean"), fs::Permissions::from_mode(0o755))
        .expect("chmod lean");
    fs::write(bin_dir.join("leanc"), leanc_script).expect("write leanc");
    fs::set_permissions(bin_dir.join("leanc"), fs::Permissions::from_mode(0o755))
        .expect("chmod leanc");
    for prog in ["clang", "ld.lld"] {
        fs::write(bin_dir.join(prog), format!("stub-{prog}\n")).expect("write stub");
    }
    let cfg_text = "#define LEAN_IS_STAGE0 0\n";
    fs::write(inc_dir.join("config.h"), cfg_text).expect("write config.h");
    let expected = ProgramDigests {
        lean: sha256_hex(lean_script),
        leanc: sha256_hex(leanc_script),
        clang: sha256_hex(b"stub-clang\n"),
        ld_lld: sha256_hex(b"stub-ld.lld\n"),
    };
    let tc = PinnedToolchain::load(
        tc_dir.path(),
        "4.37.1",
        "0".repeat(40),
        Vec::new(),
        "a".repeat(64),
        &expected,
        &sha256_hex(cfg_text.as_bytes()),
    )
    .expect("load mock tc");

    let mut work = HandoffDir::new("compile-obj-limit").expect("work");
    let out = work.path().join("out_bin");
    let req = CompileRequest::new(
        "a.lean",
        b"def main : IO Unit := pure ()\n".to_vec(),
        JobBudget::new(1, 500),
        &out,
    )
    .with_size_limits(SizeLimits::default().with_max_intermediate_bytes(512));
    let opts = HostCompileOptions {
        cgroup_policy: CgroupPolicy::ForceFallbackNoCgroup,
        ..HostCompileOptions::default()
    };
    match compile_host(&tc, &req, &opts, ManualClock::new(0)).expect("compile_host result") {
        CompileOutcome::SizeLimitExceeded {
            stage,
            actual_bytes,
            limit_bytes,
            stages,
        } => {
            assert_eq!(stage, CompileStage::CCompile);
            assert_eq!(actual_bytes, 4096);
            assert_eq!(limit_bytes, 512);
            assert_eq!(stages.len(), 2);
            assert_eq!(stages[0].stage, CompileStage::Elaborate);
            assert!(stages[0].succeeded);
            assert_eq!(stages[1].stage, CompileStage::CCompile);
            assert!(stages[1].succeeded);
        }
        other => panic!("expected CCompile SizeLimitExceeded, got {other:?}"),
    }
    assert!(!out.exists());

    work.cleanup().expect("cleanup work");
    tc_dir.cleanup().expect("cleanup tc");
}

#[test]
fn compile_host_cleanup_failed_preserves_built_and_artifact_written() {
    let _subprocess_guard = lock_subprocess_tests();
    struct RestoreMode(PathBuf);
    impl Drop for RestoreMode {
        fn drop(&mut self) {
            let _ = fs::set_permissions(&self.0, fs::Permissions::from_mode(0o700));
        }
    }

    let mut tc_dir = HandoffDir::new("mock-tc-cleanup-built").expect("mock tc");
    let bin_dir = tc_dir.path().join("bin");
    let inc_dir = tc_dir.path().join("include").join("lean");
    fs::create_dir_all(&bin_dir).expect("mkdir bin");
    fs::create_dir_all(&inc_dir).expect("mkdir inc");

    let lean_script = b"#!/bin/sh\n\
ofile=\"\"; ifile=\"\"; cfile=\"\"\n\
while [ $# -gt 0 ]; do\n\
  case \"$1\" in\n\
    -o) ofile=\"$2\"; shift 2 ;;\n\
    -i) ifile=\"$2\"; shift 2 ;;\n\
    -c) cfile=\"$2\"; shift 2 ;;\n\
    *) shift ;;\n\
  esac\n\
done\n\
: > \"$ofile\"; : > \"$ifile\"; printf '/* c */\\n' > \"$cfile\"\n";
    let leanc_script = b"#!/bin/sh\n\
mode=\"link\"; ofile=\"\"\n\
if [ \"$1\" = \"-c\" ]; then mode=\"compile\"; fi\n\
while [ $# -gt 0 ]; do\n\
  case \"$1\" in\n\
    -o) ofile=\"$2\"; shift 2 ;;\n\
    *) shift ;;\n\
  esac\n\
done\n\
if [ \"$mode\" = \"compile\" ]; then\n\
  printf 'obj\\n' > \"$ofile\"\n\
else\n\
  printf 'elf\\n' > \"$ofile\"\n\
  chmod 500 \"$PWD/..\"\n\
fi\n";
    fs::write(bin_dir.join("lean"), lean_script).expect("write lean");
    fs::set_permissions(bin_dir.join("lean"), fs::Permissions::from_mode(0o755))
        .expect("chmod lean");
    fs::write(bin_dir.join("leanc"), leanc_script).expect("write leanc");
    fs::set_permissions(bin_dir.join("leanc"), fs::Permissions::from_mode(0o755))
        .expect("chmod leanc");
    for prog in ["clang", "ld.lld"] {
        fs::write(bin_dir.join(prog), format!("stub-{prog}\n")).expect("write stub");
    }
    let cfg_text = "#define LEAN_IS_STAGE0 0\n";
    fs::write(inc_dir.join("config.h"), cfg_text).expect("write config.h");
    let expected = ProgramDigests {
        lean: sha256_hex(lean_script),
        leanc: sha256_hex(leanc_script),
        clang: sha256_hex(b"stub-clang\n"),
        ld_lld: sha256_hex(b"stub-ld.lld\n"),
    };
    let tc = PinnedToolchain::load(
        tc_dir.path(),
        "4.37.1",
        "0".repeat(40),
        Vec::new(),
        "a".repeat(64),
        &expected,
        &sha256_hex(cfg_text.as_bytes()),
    )
    .expect("load mock tc");

    let mut work = HandoffDir::new("compile-cleanup-built").expect("work");
    let parent = work.path().join("parent");
    fs::create_dir(&parent).expect("mkdir parent");
    let restore = RestoreMode(parent.clone());
    let out = work.path().join("built_bin");
    let req = CompileRequest::new(
        "a.lean",
        b"def main : IO Unit := pure ()\n".to_vec(),
        JobBudget::new(1, 500),
        &out,
    );
    let opts = HostCompileOptions {
        cgroup_policy: CgroupPolicy::ForceFallbackNoCgroup,
        scratch_parent: Some(parent.clone()),
        scratch_dir_name: Some("s".to_owned()),
        ..HostCompileOptions::default()
    };
    let res = compile_host(&tc, &req, &opts, ManualClock::new(0));
    fs::set_permissions(&parent, fs::Permissions::from_mode(0o700)).expect("unlock parent");
    match res {
        Err(BuildError::CleanupFailed {
            artifact_written,
            prior,
            ..
        }) => {
            assert!(artifact_written);
            assert!(matches!(*prior, Ok(CompileOutcome::Built { .. })));
        }
        other => panic!("expected CleanupFailed preserving Built, got {other:?}"),
    }
    assert!(out.is_file());
    drop(restore);
    work.cleanup().expect("cleanup work");
    tc_dir.cleanup().expect("cleanup tc");
}

#[test]
fn compile_host_marks_c_compile_and_link_truncated_errors_incomplete() {
    let _subprocess_guard = lock_subprocess_tests();
    let lean_script = b"#!/bin/sh\n\
ofile=\"\"; cfile=\"\"\n\
while [ $# -gt 0 ]; do\n\
  case \"$1\" in\n\
    -o) ofile=\"$2\"; shift 2 ;;\n\
    -c) cfile=\"$2\"; shift 2 ;;\n\
    *) shift ;;\n\
  esac\n\
done\n\
: > \"$ofile\"; printf '/* c */\\n' > \"$cfile\"\n";
    let leanc_fail_c = b"#!/bin/sh\n\
head -c 1024 /dev/zero | tr '\\0' 'x' >&2\n\
printf '\\n' >&2\n\
exit 1\n";
    let leanc_fail_link = b"#!/bin/sh\n\
if [ \"$1\" = \"-c\" ]; then\n\
  while [ $# -gt 0 ]; do\n\
    if [ \"$1\" = \"-o\" ]; then printf 'obj\\n' > \"$2\"; exit 0; fi\n\
    shift\n\
  done\n\
  exit 2\n\
fi\n\
head -c 1024 /dev/zero | tr '\\0' 'y' >&2\n\
printf '\\n' >&2\n\
exit 1\n";

    let cfg_text = "#define LEAN_IS_STAGE0 0\n";
    let opts = HostCompileOptions {
        cgroup_policy: CgroupPolicy::ForceFallbackNoCgroup,
        output_limits: OutputLimits::new(StreamLimit::new(256), 256, 4096, 64, 4096, 100),
        ..HostCompileOptions::default()
    };

    for (tag, leanc_script, expected_stage) in [
        ("c-trunc", leanc_fail_c.as_slice(), CompileStage::CCompile),
        ("link-trunc", leanc_fail_link.as_slice(), CompileStage::Link),
    ] {
        let mut tc_dir = HandoffDir::new(tag).expect("mock tc");
        let bin_dir = tc_dir.path().join("bin");
        let inc_dir = tc_dir.path().join("include").join("lean");
        fs::create_dir_all(&bin_dir).expect("mkdir bin");
        fs::create_dir_all(&inc_dir).expect("mkdir inc");
        fs::write(bin_dir.join("lean"), lean_script).expect("write lean");
        fs::set_permissions(bin_dir.join("lean"), fs::Permissions::from_mode(0o755))
            .expect("chmod lean");
        fs::write(bin_dir.join("leanc"), leanc_script).expect("write leanc");
        fs::set_permissions(bin_dir.join("leanc"), fs::Permissions::from_mode(0o755))
            .expect("chmod leanc");
        for prog in ["clang", "ld.lld"] {
            fs::write(bin_dir.join(prog), format!("stub-{prog}\n")).expect("write stub");
        }
        fs::write(inc_dir.join("config.h"), cfg_text).expect("write config.h");
        let expected = ProgramDigests {
            lean: sha256_hex(lean_script),
            leanc: sha256_hex(leanc_script),
            clang: sha256_hex(b"stub-clang\n"),
            ld_lld: sha256_hex(b"stub-ld.lld\n"),
        };
        let tc = PinnedToolchain::load(
            tc_dir.path(),
            "4.37.1",
            "0".repeat(40),
            Vec::new(),
            "a".repeat(64),
            &expected,
            &sha256_hex(cfg_text.as_bytes()),
        )
        .expect("load mock tc");

        let mut work = HandoffDir::new(tag).expect("work");
        let out = work.path().join("out_bin");
        let req = CompileRequest::new(
            "a.lean",
            b"def main : IO Unit := pure ()\n".to_vec(),
            JobBudget::new(1, 500),
            &out,
        );
        match compile_host(&tc, &req, &opts, ManualClock::new(0)).expect("compile_host result") {
            CompileOutcome::CompileError {
                failed_stage,
                diagnostics_complete,
                attribution_indeterminate,
                ..
            } => {
                assert_eq!(failed_stage, expected_stage);
                assert!(!diagnostics_complete);
                assert!(attribution_indeterminate);
            }
            other => panic!("expected truncated {expected_stage:?} CompileError, got {other:?}"),
        }
        assert!(!out.exists());
        work.cleanup().expect("cleanup work");
        tc_dir.cleanup().expect("cleanup tc");
    }
}

#[test]
#[ignore = "requires pinned Lean toolchain"]
fn all_six_frozen_samples_reproducible_across_different_scratch_lengths_and_run() {
    let tc = load_pinned_toolchain();
    let corpus = corpus_build_dir();
    let cases = load_corpus_cases();
    assert_eq!(cases.len(), 6);
    let mut work = HandoffDir::new("repro-all-six").expect("handoff dir");

    for spec in &cases {
        let src_bytes = fs::read(corpus.join(&spec.file)).expect("read sample");
        let out_a = work.path().join(format!("{}_alpha", spec.tag));
        let out_b = work.path().join(format!("{}_beta", spec.tag));
        let scratch_a_name = format!("build_alpha_{}", spec.tag);
        let scratch_b_name = format!("build_beta_with_a_much_longer_directory_name_{}", spec.tag);

        let req_a = CompileRequest::new(
            &spec.file,
            src_bytes.clone(),
            JobBudget::new(2, 500),
            &out_a,
        );
        let req_b = CompileRequest::new(&spec.file, src_bytes, JobBudget::new(2, 500), &out_b);
        let opts_a = HostCompileOptions {
            scratch_parent: Some(work.path().to_path_buf()),
            scratch_dir_name: Some(scratch_a_name.clone()),
            ..HostCompileOptions::default()
        };
        let opts_b = HostCompileOptions {
            scratch_parent: Some(work.path().to_path_buf()),
            scratch_dir_name: Some(scratch_b_name.clone()),
            ..HostCompileOptions::default()
        };

        let outcome_a = compile_host(&tc, &req_a, &opts_a, ManualClock::new(0))
            .unwrap_or_else(|e| panic!("alpha build failed for {}: {e}", spec.file));
        let outcome_b = compile_host(&tc, &req_b, &opts_b, ManualClock::new(0))
            .unwrap_or_else(|e| panic!("beta build failed for {}: {e}", spec.file));

        assert!(
            !work.path().join(&scratch_a_name).exists(),
            "alpha scratch for {} must be cleaned up",
            spec.file
        );
        assert!(
            !work.path().join(&scratch_b_name).exists(),
            "beta scratch for {} must be cleaned up",
            spec.file
        );

        let (id_a, jcs_a, rec_a) = match outcome_a {
            CompileOutcome::Built {
                identity,
                manifest_jcs,
                record,
            } => (identity, manifest_jcs, record),
            other => panic!("expected Built for {} alpha, got {other:?}", spec.file),
        };
        let (id_b, jcs_b, rec_b) = match outcome_b {
            CompileOutcome::Built {
                identity,
                manifest_jcs,
                record,
            } => (identity, manifest_jcs, record),
            other => panic!("expected Built for {} beta, got {other:?}", spec.file),
        };

        assert_eq!(
            id_a.intermediate_c_sha256, id_b.intermediate_c_sha256,
            ".c SHA-256 mismatch for {}",
            spec.file
        );
        assert!(
            rec_a.intermediate_o_sha256.is_some(),
            "missing .o SHA-256 for {}",
            spec.file
        );
        assert_eq!(
            rec_a.intermediate_o_sha256, rec_b.intermediate_o_sha256,
            ".o SHA-256 mismatch for {}",
            spec.file
        );
        assert_eq!(id_a.artifact_format, ArtifactFormat::ElfExecutable);
        assert_eq!(
            id_a.artifact_sha256, id_b.artifact_sha256,
            "ELF SHA-256 mismatch for {}",
            spec.file
        );
        assert_eq!(
            jcs_a, jcs_b,
            "JCS manifest bytes mismatch for {}",
            spec.file
        );
        assert_eq!(
            fs::read(&out_a).expect("read alpha bin"),
            fs::read(&out_b).expect("read beta bin"),
            "ELF binary bytes mismatch across scratch lengths for {}",
            spec.file
        );

        let mut child = Command::new(&out_a)
            .args(&spec.args)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .expect("spawn sample");
        if let Some(input) = &spec.stdin {
            child
                .stdin
                .as_mut()
                .expect("stdin")
                .write_all(input)
                .expect("write stdin");
        }
        drop(child.stdin.take());
        let output = child.wait_with_output().expect("wait sample");
        assert_eq!(
            output.status.code(),
            Some(spec.exit),
            "sample {} exit mismatch; stderr={}",
            spec.file,
            String::from_utf8_lossy(&output.stderr)
        );
        if let Some(exp_out) = spec.expected_stdout.as_deref() {
            assert_eq!(
                String::from_utf8_lossy(&output.stdout),
                exp_out,
                "sample {} stdout mismatch",
                spec.file
            );
        }
        let stderr_str = String::from_utf8_lossy(&output.stderr);
        if spec.expected_stderr_contains.is_empty() {
            assert!(
                stderr_str.is_empty(),
                "sample {} expected empty stderr, got: {stderr_str}",
                spec.file
            );
        } else {
            for needle in &spec.expected_stderr_contains {
                assert!(
                    stderr_str.contains(needle.as_str()),
                    "sample {} stderr missing '{needle}': {stderr_str}",
                    spec.file
                );
            }
        }
    }

    work.cleanup().expect("cleanup");
}

#[test]
#[ignore = "requires pinned Lean toolchain"]
fn real_toolchain_noncomputable_ir_and_invalid_main_diagnostics() {
    let tc = load_pinned_toolchain();
    let mut work = HandoffDir::new("neg-ir-elab").expect("handoff dir");
    let opts = HostCompileOptions::default();

    // Noncomputable IR lowering failure.
    let nc_out = work.path().join("nc_bin");
    let nc_src_str =
        "noncomputable def nc : Nat := Classical.choice ⟨0⟩\ndef main : IO Unit := IO.println nc\n";
    let nc_req = CompileRequest::new(
        "nc.lean",
        nc_src_str.as_bytes().to_vec(),
        JobBudget::new(2, 500),
        &nc_out,
    );
    let nc_outcome = compile_host(&tc, &nc_req, &opts, ManualClock::new(0)).expect("nc compile");
    match nc_outcome {
        CompileOutcome::CompileError {
            failed_stage,
            error_class,
            diagnostics,
            diagnostics_complete,
            ..
        } => {
            assert_eq!(failed_stage, CompileStage::LowerIr);
            assert_eq!(error_class, CompileErrorClass::Source);
            assert!(diagnostics_complete);
            assert!(!diagnostics.is_empty());
            let range = diagnostics[0].byte_range.expect("nc byte range");
            assert_eq!(&nc_src_str[range.start..range.end], "main");
        }
        other => panic!("expected LowerIr CompileError, got {other:?}"),
    }
    assert!(!nc_out.exists(), "failed build must not create output");

    // Invalid `main` signature rejected in frontend before `.olean` emission.
    let bad_main_out = work.path().join("bad_main_elab_bin");
    let bad_main_src = b"def main (a b : Nat) : IO Unit := pure ()\n";
    let bad_main_req = CompileRequest::new(
        "bad_main_elab.lean",
        bad_main_src.to_vec(),
        JobBudget::new(2, 500),
        &bad_main_out,
    );
    let bad_main_outcome =
        compile_host(&tc, &bad_main_req, &opts, ManualClock::new(0)).expect("bad_main compile");
    match bad_main_outcome {
        CompileOutcome::CompileError {
            failed_stage,
            error_class,
            diagnostics,
            ..
        } => {
            assert_eq!(failed_stage, CompileStage::Elaborate);
            assert_eq!(error_class, CompileErrorClass::Source);
            assert!(!diagnostics.is_empty());
        }
        other => panic!("expected Elaborate CompileError, got {other:?}"),
    }
    assert!(
        !bad_main_out.exists(),
        "frontend main error must not create output"
    );

    work.cleanup().expect("cleanup");
}

#[test]
#[ignore = "requires pinned Lean toolchain"]
fn real_toolchain_post_frontend_emit_c_failure() {
    let tc = load_pinned_toolchain();
    let mut work = HandoffDir::new("neg-emit-c").expect("handoff dir");
    let opts = HostCompileOptions::default();

    // Extern opaque `main` passes frontend and writes `.olean`, then fails in EmitC.
    let emit_out = work.path().join("emit_bin");
    let emit_src = b"@[extern \"krino_extern_main\"]\nopaque main : IO Unit\n";
    let emit_req = CompileRequest::new(
        "bad_main.lean",
        emit_src.to_vec(),
        JobBudget::new(2, 500),
        &emit_out,
    );
    let emit_outcome =
        compile_host(&tc, &emit_req, &opts, ManualClock::new(0)).expect("emit compile");
    match emit_outcome {
        CompileOutcome::CompileError {
            failed_stage,
            error_class,
            diagnostics,
            diagnostics_complete,
            attribution_indeterminate,
            ..
        } => {
            assert_eq!(failed_stage, CompileStage::EmitC);
            assert_eq!(error_class, CompileErrorClass::Source);
            assert!(diagnostics_complete);
            assert!(!attribution_indeterminate);
            assert!(
                diagnostics
                    .iter()
                    .any(|d| d.message.contains("Expected Lean function declaration")),
                "expected EmitC main declaration diagnostic, got {diagnostics:?}"
            );
        }
        other => panic!("expected EmitC CompileError, got {other:?}"),
    }
    assert!(
        !emit_out.exists(),
        "EmitC failure must not write output artifact"
    );

    work.cleanup().expect("cleanup");
}

#[test]
#[ignore = "requires pinned Lean toolchain"]
fn real_toolchain_sorry_warnings_and_truncated_diagnostics() {
    let tc = load_pinned_toolchain();
    let mut work = HandoffDir::new("neg-warnings").expect("handoff dir");
    let opts = HostCompileOptions::default();

    // Successful build with `sorry` retains warning diagnostic outside manifest_jcs.
    let sorry_out = work.path().join("sorry_bin");
    let sorry_src = "theorem unproved : True := sorry\ndef main : IO Unit := IO.println \"ok\"\n";
    let sorry_req = CompileRequest::new(
        "warn_unproved.lean",
        sorry_src.as_bytes().to_vec(),
        JobBudget::new(2, 500),
        &sorry_out,
    );
    let sorry_outcome =
        compile_host(&tc, &sorry_req, &opts, ManualClock::new(0)).expect("sorry compile");
    match sorry_outcome {
        CompileOutcome::Built {
            manifest_jcs,
            record,
            ..
        } => {
            assert!(
                record.diagnostics_complete,
                "untruncated sorry build must mark diagnostics_complete = true"
            );
            let warn = record
                .diagnostics
                .iter()
                .find(|d| d.severity == CompileSeverity::Warning && d.message.contains("sorry"))
                .unwrap_or_else(|| {
                    panic!(
                        "expected sorry warning diagnostic, got {:?}",
                        record.diagnostics
                    )
                });
            assert!(
                warn.byte_range.is_some(),
                "sorry warning must carry source byte range: {warn:?}"
            );
            let jcs_str = String::from_utf8_lossy(&manifest_jcs);
            assert!(
                !jcs_str.contains("sorry") && !jcs_str.contains("diagnostics"),
                "warning text and diagnostics must not enter manifest_jcs: {jcs_str}"
            );
        }
        other => panic!("expected Built for sorry sample, got {other:?}"),
    }
    assert!(sorry_out.is_file());

    // Truncated `lean --json` stdout marks `record.diagnostics_complete == false`.
    let trunc_out = work.path().join("trunc_warn_bin");
    let trunc_src = "\
#check Nat
#check String
#check List
theorem u1 : True := sorry
theorem u2 : True := sorry
theorem u3 : True := sorry
theorem u4 : True := sorry
theorem u5 : True := sorry
def main : IO Unit := IO.println \"ok\"
";
    let trunc_req = CompileRequest::new(
        "trunc_warn.lean",
        trunc_src.as_bytes().to_vec(),
        JobBudget::new(2, 500),
        &trunc_out,
    );
    let trunc_opts = HostCompileOptions {
        output_limits: OutputLimits::new(StreamLimit::new(256), 256, 4096, 64, 4096, 100),
        ..HostCompileOptions::default()
    };
    let trunc_outcome =
        compile_host(&tc, &trunc_req, &trunc_opts, ManualClock::new(0)).expect("trunc compile");
    match trunc_outcome {
        CompileOutcome::Built { record, .. } => {
            assert!(
                !record.diagnostics_complete,
                "truncated lean --json stdout must mark diagnostics_complete = false"
            );
        }
        other => panic!("expected Built for truncated-warning sample, got {other:?}"),
    }
    assert!(trunc_out.is_file());

    work.cleanup().expect("cleanup");
}

#[test]
#[ignore = "requires pinned Lean toolchain"]
fn real_toolchain_missing_extern_link_error() {
    let tc = load_pinned_toolchain();
    let mut work = HandoffDir::new("neg-link").expect("handoff dir");
    let opts = HostCompileOptions::default();

    // Missing @[extern] link symbol reverse-mapped to source declaration.
    let ext_out = work.path().join("ext_bin");
    let ext_src = "\
@[extern \"krino_test_missing_sym\"]
opaque missingExtern : Unit → IO Unit

def main : IO Unit := missingExtern ()
";
    let ext_req = CompileRequest::new(
        "ext.lean",
        ext_src.as_bytes().to_vec(),
        JobBudget::new(2, 500),
        &ext_out,
    );
    let ext_outcome = compile_host(&tc, &ext_req, &opts, ManualClock::new(0)).expect("ext compile");
    match ext_outcome {
        CompileOutcome::CompileError {
            failed_stage,
            error_class,
            diagnostics,
            diagnostics_complete,
            attribution_indeterminate,
            ..
        } => {
            assert_eq!(failed_stage, CompileStage::Link);
            assert_eq!(error_class, CompileErrorClass::Link);
            assert!(diagnostics_complete);
            assert!(!attribution_indeterminate);
            let diag = diagnostics
                .iter()
                .find(|d| d.symbol.as_deref() == Some("krino_test_missing_sym"))
                .expect("diagnostic for krino_test_missing_sym");
            let range = diag.byte_range.expect("extern declaration byte range");
            assert_eq!(
                &ext_src[range.start..range.end],
                "@[extern \"krino_test_missing_sym\"]"
            );
            assert_eq!(diag.line, Some(1));
        }
        other => panic!("expected Link CompileError, got {other:?}"),
    }
    assert!(!ext_out.exists(), "failed link must not create output");

    work.cleanup().expect("cleanup");
}

#[test]
#[ignore = "requires pinned Lean toolchain"]
fn real_toolchain_size_limits_and_needs_exec_right() {
    let tc = load_pinned_toolchain();
    let mut work = HandoffDir::new("neg-limits").expect("handoff dir");
    let opts = HostCompileOptions::default();

    // Artifact size ceiling rejection before writing output binary.
    let lim_out = work.path().join("lim_bin");
    let fib_src = fs::read(corpus_build_dir().join("fib_args.lean")).expect("read fib_args.lean");
    let lim_req = CompileRequest::new(
        "fib_args.lean",
        fib_src.clone(),
        JobBudget::new(2, 500),
        &lim_out,
    )
    .with_size_limits(SizeLimits::default().with_max_artifact_bytes(1024 * 1024));
    let lim_outcome = compile_host(&tc, &lim_req, &opts, ManualClock::new(0)).expect("lim compile");
    match lim_outcome {
        CompileOutcome::SizeLimitExceeded {
            stage,
            actual_bytes,
            limit_bytes,
            ..
        } => {
            assert_eq!(stage, CompileStage::Link);
            assert_eq!(limit_bytes, 1024 * 1024);
            assert!(actual_bytes > limit_bytes);
        }
        other => panic!("expected SizeLimitExceeded, got {other:?}"),
    }
    assert!(
        !lim_out.exists(),
        "oversized artifact must not be written to output path"
    );

    // Intermediate .c size ceiling rejection before C compilation or output.
    let c_lim_out = work.path().join("c_lim_bin");
    let c_lim_req = CompileRequest::new(
        "fib_args.lean",
        fib_src.clone(),
        JobBudget::new(2, 500),
        &c_lim_out,
    )
    .with_size_limits(SizeLimits::default().with_max_intermediate_bytes(1024));
    let c_lim_outcome =
        compile_host(&tc, &c_lim_req, &opts, ManualClock::new(0)).expect("c lim compile");
    match c_lim_outcome {
        CompileOutcome::SizeLimitExceeded {
            stage,
            actual_bytes,
            limit_bytes,
            ..
        } => {
            assert_eq!(stage, CompileStage::EmitC);
            assert_eq!(limit_bytes, 1024);
            assert!(actual_bytes > limit_bytes);
        }
        other => panic!("expected EmitC SizeLimitExceeded, got {other:?}"),
    }
    assert!(
        !c_lim_out.exists(),
        "oversized intermediate must not create output binary"
    );

    // Pre-start NeedsExecRight short-circuit on real host driver.
    let perm_out = work.path().join("perm_bin");
    let perm_req = CompileRequest::new("fib_args.lean", fib_src, JobBudget::new(2, 500), &perm_out)
        .with_requires_plugin_exec(true)
        .with_exec_right(ExecRight::None);
    let perm_outcome =
        compile_host(&tc, &perm_req, &opts, ManualClock::new(0)).expect("perm compile");
    assert_eq!(
        perm_outcome,
        CompileOutcome::NeedsExecRight { stages: Vec::new() }
    );
    assert!(!perm_out.exists());

    work.cleanup().expect("cleanup");
}

#[test]
#[ignore = "requires pinned Lean toolchain"]
fn real_toolchain_truncated_failure_marks_incomplete() {
    let tc = load_pinned_toolchain();
    let mut work = HandoffDir::new("neg-trunc-err").expect("handoff dir");
    let out = work.path().join("trunc_err_bin");
    let src = "\
#check Nat
#check String
#check List
theorem u1 : True := sorry
theorem u2 : True := sorry
theorem u3 : True := sorry
def bad : Nat := \"this string is definitely not a natural number\"
theorem u4 : True := sorry
theorem u5 : True := sorry
def main : IO Unit := IO.println \"ok\"
";
    let req = CompileRequest::new(
        "trunc_err.lean",
        src.as_bytes().to_vec(),
        JobBudget::new(2, 500),
        &out,
    );
    let opts = HostCompileOptions {
        output_limits: OutputLimits::new(StreamLimit::new(256), 256, 4096, 64, 4096, 100),
        ..HostCompileOptions::default()
    };
    let outcome = compile_host(&tc, &req, &opts, ManualClock::new(0)).expect("trunc err compile");
    match outcome {
        CompileOutcome::CompileError {
            failed_stage,
            error_class,
            diagnostics_complete,
            attribution_indeterminate,
            ..
        } => {
            assert_eq!(failed_stage, CompileStage::Elaborate);
            assert_ne!(error_class, CompileErrorClass::Toolchain);
            assert_eq!(error_class, CompileErrorClass::Source);
            assert!(!diagnostics_complete);
            assert!(attribution_indeterminate);
        }
        other => panic!("expected truncated CompileError, got {other:?}"),
    }
    assert!(!out.exists());
    work.cleanup().expect("cleanup");
}

#[test]
#[ignore = "requires pinned Lean toolchain"]
fn different_parallelism_produces_identical_artifact_and_manifest() {
    let tc = load_pinned_toolchain();
    let fib_src = fs::read(corpus_build_dir().join("fib_args.lean")).expect("read fib_args.lean");
    let mut work = HandoffDir::new("repro-parallelism").expect("handoff dir");
    let out_p1 = work.path().join("fib_p1");
    let out_p2 = work.path().join("fib_p2");

    let req_p1 = CompileRequest::new(
        "fib_args.lean",
        fib_src.clone(),
        JobBudget::new(1, 500),
        &out_p1,
    );
    let req_p2 = CompileRequest::new("fib_args.lean", fib_src, JobBudget::new(2, 500), &out_p2);
    let opts = HostCompileOptions::default();

    let (id_p1, jcs_p1, rec_p1) =
        match compile_host(&tc, &req_p1, &opts, ManualClock::new(0)).expect("p1 compile") {
            CompileOutcome::Built {
                identity,
                manifest_jcs,
                record,
            } => (identity, manifest_jcs, record),
            other => panic!("expected Built for p=1, got {other:?}"),
        };
    let (id_p2, jcs_p2, rec_p2) =
        match compile_host(&tc, &req_p2, &opts, ManualClock::new(0)).expect("p2 compile") {
            CompileOutcome::Built {
                identity,
                manifest_jcs,
                record,
            } => (identity, manifest_jcs, record),
            other => panic!("expected Built for p=2, got {other:?}"),
        };

    assert_eq!(id_p1.intermediate_c_sha256, id_p2.intermediate_c_sha256);
    assert_eq!(rec_p1.intermediate_o_sha256, rec_p2.intermediate_o_sha256);
    assert_eq!(id_p1.artifact_sha256, id_p2.artifact_sha256);
    assert_eq!(
        fs::read(&out_p1).expect("p1"),
        fs::read(&out_p2).expect("p2")
    );
    assert_eq!(jcs_p1, jcs_p2);
    assert!(!id_p1.is_stale(&id_p2));
    assert_eq!(
        id_p1.options,
        vec![
            "--json".to_owned(),
            "-O2".to_owned(),
            CANONICAL_PREFIX_MAP_OPTION.to_owned(),
            "-Wl,--build-id=none".to_owned(),
        ]
    );
    assert!(
        rec_p1.stages[0]
            .canonical_args
            .windows(2)
            .any(|w| w[0] == "-j" && w[1] == "1"),
        "p=1 stage 0 must record -j 1: {:?}",
        rec_p1.stages[0].canonical_args
    );
    assert!(
        rec_p1.stages[2]
            .canonical_args
            .contains(&"-Wl,--threads=1".to_owned()),
        "p=1 stage 2 must record -Wl,--threads=1: {:?}",
        rec_p1.stages[2].canonical_args
    );
    assert!(
        rec_p2.stages[0]
            .canonical_args
            .windows(2)
            .any(|w| w[0] == "-j" && w[1] == "2"),
        "p=2 stage 0 must record -j 2: {:?}",
        rec_p2.stages[0].canonical_args
    );
    assert!(
        rec_p2.stages[2]
            .canonical_args
            .contains(&"-Wl,--threads=2".to_owned()),
        "p=2 stage 2 must record -Wl,--threads=2: {:?}",
        rec_p2.stages[2].canonical_args
    );

    work.cleanup().expect("cleanup");
}
