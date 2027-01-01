//! Linux integration tests compiling all six frozen Lean 4.37.1 samples
//! natively through `krino-build` against the pinned Lean release package.

#![cfg(target_os = "linux")]
#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::fs;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

use krino_build::{
    BuildError, CANONICAL_PREFIX_MAP_OPTION, CompileErrorClass, CompileOutcome, CompileRequest,
    CompileSeverity, CompileStage, HostCompileOptions, PinnedToolchain, ProgramDigests, SizeLimits,
    compile_host, sha256_hex,
};
use krino_job::{ExecRight, HandoffDir, JobBudget, ManualClock, OutputLimits, StreamLimit};

fn parse_lean_toml_pins() -> (String, String, String, BTreeMap<String, String>) {
    let lock_path = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../toolchain/lean.toml");
    let text = fs::read_to_string(&lock_path).expect("read toolchain/lean.toml");
    let mut section = String::new();
    let mut version = String::new();
    let mut commit = String::new();
    let mut pkg_sha = String::new();
    let mut programs = BTreeMap::new();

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
    (version, commit, pkg_sha, programs)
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
    let (version, commit, pkg_sha, programs) = parse_lean_toml_pins();
    let expected = ProgramDigests {
        lean: programs["lean"].clone(),
        leanc: programs["leanc"].clone(),
        clang: programs["clang"].clone(),
        ld_lld: programs["ld.lld"].clone(),
    };
    PinnedToolchain::load(&dir, version, commit, Vec::new(), pkg_sha, &expected)
        .expect("load pinned Lean toolchain")
}

fn corpus_build_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../corpus/build")
}

struct SampleSpec<'a> {
    file: &'a str,
    tag: &'a str,
    args: &'a [&'a str],
    stdin: Option<&'a [u8]>,
    expected_exit: i32,
    expected_stdout: Option<&'a str>,
    expected_stderr_substrings: &'a [&'a str],
}

const FROZEN_SAMPLES: [SampleSpec<'static>; 6] = [
    SampleSpec {
        file: "fib_args.lean",
        tag: "fib_args",
        args: &["one", "two"],
        stdin: None,
        expected_exit: 0,
        expected_stdout: Some("fib(10)=55\nargs=[one,two]\n"),
        expected_stderr_substrings: &[],
    },
    SampleSpec {
        file: "exit_code.lean",
        tag: "exit_code",
        args: &[],
        stdin: None,
        expected_exit: 7,
        expected_stdout: Some("exit_seven\n"),
        expected_stderr_substrings: &[],
    },
    SampleSpec {
        file: "unit_io.lean",
        tag: "unit_io",
        args: &[],
        stdin: Some(b"hello\n"),
        expected_exit: 0,
        expected_stdout: Some("stdin:hello\n"),
        expected_stderr_substrings: &[],
    },
    SampleSpec {
        file: "uncaught_io.lean",
        tag: "uncaught_io",
        args: &[],
        stdin: None,
        expected_exit: 1,
        expected_stdout: None,
        expected_stderr_substrings: &["boom_io"],
    },
    SampleSpec {
        file: "mod_private.lean",
        tag: "mod_private",
        args: &["alpha"],
        stdin: None,
        expected_exit: 5,
        expected_stdout: Some("mod_helper=41 args=[alpha]\n"),
        expected_stderr_substrings: &[],
    },
    SampleSpec {
        file: "panic_multi.lean",
        tag: "panic_multi",
        args: &["both", "2"],
        stdin: None,
        expected_exit: 0,
        expected_stdout: Some("step=0 val=0\nstep=1 val=0\noob=0\n"),
        expected_stderr_substrings: &["sample_panic_0", "sample_panic_1", "out of bounds"],
    },
];

#[test]
fn frozen_samples_match_corpus_toml_filenames_and_exits() {
    let manifest = fs::read_to_string(corpus_build_dir().join("corpus.toml"))
        .expect("read corpus/build/corpus.toml");
    let mut from_toml: Vec<(String, i32)> = Vec::new();
    let mut current_name: Option<String> = None;
    let mut current_exit: Option<i32> = None;

    let flush =
        |name: &mut Option<String>, exit: &mut Option<i32>, out: &mut Vec<(String, i32)>| {
            if let Some(n) = name.take() {
                let code = exit
                    .take()
                    .unwrap_or_else(|| panic!("case '{n}' missing exit"));
                out.push((format!("{n}.lean"), code));
            }
        };

    for raw in manifest.lines() {
        let line = raw.trim();
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        if line == "[[case]]" {
            flush(&mut current_name, &mut current_exit, &mut from_toml);
        } else if let Some(rest) = line.strip_prefix("name = ") {
            current_name = Some(rest.trim_matches('"').to_owned());
        } else if let Some(rest) = line.strip_prefix("exit = ") {
            current_exit = Some(rest.parse::<i32>().expect("integer exit"));
        }
    }
    flush(&mut current_name, &mut current_exit, &mut from_toml);

    let from_frozen: Vec<(String, i32)> = FROZEN_SAMPLES
        .iter()
        .map(|s| (s.file.to_owned(), s.expected_exit))
        .collect();
    assert_eq!(
        from_toml, from_frozen,
        "FROZEN_SAMPLES (file, expected_exit) must match corpus/build/corpus.toml"
    );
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
    fs::write(
        inc_dir.join("config.h"),
        "#pragma once\n#define LEAN_IS_STAGE0 0\n",
    )
    .expect("write config.h");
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
#[ignore = "requires pinned Lean toolchain"]
fn all_six_frozen_samples_reproducible_across_different_scratch_lengths_and_run() {
    let tc = load_pinned_toolchain();
    let corpus = corpus_build_dir();
    let mut work = HandoffDir::new("repro-all-six").expect("handoff dir");

    for spec in &FROZEN_SAMPLES {
        let src_bytes = fs::read(corpus.join(spec.file)).expect("read sample");
        let out_a = work.path().join(format!("{}_alpha", spec.tag));
        let out_b = work.path().join(format!("{}_beta", spec.tag));
        let scratch_a_name = format!("build_alpha_{}", spec.tag);
        let scratch_b_name = format!("build_beta_with_a_much_longer_directory_name_{}", spec.tag);

        let req_a =
            CompileRequest::new(spec.file, src_bytes.clone(), JobBudget::new(2, 500), &out_a);
        let req_b = CompileRequest::new(spec.file, src_bytes, JobBudget::new(2, 500), &out_b);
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
            .args(spec.args)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .expect("spawn sample");
        if let Some(input) = spec.stdin {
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
            Some(spec.expected_exit),
            "sample {} exit mismatch; stderr={}",
            spec.file,
            String::from_utf8_lossy(&output.stderr)
        );
        if let Some(exp_out) = spec.expected_stdout {
            assert_eq!(
                String::from_utf8_lossy(&output.stdout),
                exp_out,
                "sample {} stdout mismatch",
                spec.file
            );
        }
        let stderr_str = String::from_utf8_lossy(&output.stderr);
        for needle in spec.expected_stderr_substrings {
            assert!(
                stderr_str.contains(needle),
                "sample {} stderr missing '{needle}': {stderr_str}",
                spec.file
            );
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
    let nc_src = b"noncomputable def nc : Nat := Classical.choice \xe2\x9f\xa80\xe2\x9f\xa9\ndef main : IO Unit := IO.println nc\n";
    let nc_req = CompileRequest::new("nc.lean", nc_src.to_vec(), JobBudget::new(2, 500), &nc_out);
    let nc_outcome = compile_host(&tc, &nc_req, &opts, ManualClock::new(0)).expect("nc compile");
    match nc_outcome {
        CompileOutcome::CompileError {
            failed_stage,
            error_class,
            diagnostics,
            ..
        } => {
            assert_eq!(failed_stage, CompileStage::LowerIr);
            assert_eq!(error_class, CompileErrorClass::Source);
            assert!(!diagnostics.is_empty());
            assert!(diagnostics[0].byte_range.is_some());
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
            ..
        } => {
            assert_eq!(failed_stage, CompileStage::EmitC);
            assert_eq!(error_class, CompileErrorClass::Toolchain);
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
            ..
        } => {
            assert_eq!(failed_stage, CompileStage::Link);
            assert_eq!(error_class, CompileErrorClass::Link);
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
