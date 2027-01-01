//! Portable tests for program/proof label and type isolation, mutually
//! exclusive `ExitReason` classification (including exit-0 counterexamples),
//! `RunAdmissionPolicy`, strict run environment whitelisting, Lean 4.37.1
//! panic prefixes, `PanicCount.complete` EOF semantics, and deterministic
//! deadline-vs-abort races on `ControllableBackend` + `ManualClock`.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::fs;
use std::path::PathBuf;

use krino_build::{
    ArtifactFormat, ArtifactIdentity, BUILD_MANIFEST_SCHEMA, BuildError, CompileDiagnostic,
    CompileErrorClass, CompileOutcome, CompileRecord, CompileSeverity, CompileStage, ExitReason,
    LEAN_PANIC_PREFIXES, PanicCount, PanicPolicy, PinnedToolchain, ProgramDigests,
    RUN_MAIN_DRIVER_SOURCE, RunAdmissionPolicy, RunMode, RunRecord, RunRequest, RunStage,
    SourceEntry, StageRecord, ToolchainIdentity, build_run_env, classify_exit_reason,
    lean_panic_prefix_vecs, sha256_hex, validate_module_name, validate_run_request,
};
use krino_job::{
    BackendEvent, BoundedStreamBuffer, BudgetKind, CancelDetail, CancelReason, CompletedOutcome,
    CompletionKind, ControllableBackend, ExecutionMode, ExhaustionDetail, FailureReason,
    FinishReport, HandoffDir, JobBudget, JobId, JobLayer, JobSpec, MAX_INITIAL_STDIN_BYTES,
    ManualClock, OutputPipeline, RunRoleConfig, SemanticError, SnapshotDigest, StreamKind,
    StreamLimit, TeardownScope, TerminalState, Versions, WorkerRoleConfig,
};

const BANNED_CHECK_PHRASES: &[&str] = &[
    "proof passed",
    "verified",
    "proposition verified",
    "policy met",
    "✓",
];

fn assert_no_banned_check_phrases(label: &str, text: &str) {
    let low = text.to_ascii_lowercase();
    for phrase in BANNED_CHECK_PHRASES {
        assert!(
            !low.contains(phrase),
            "{label} emitted forbidden proof-check phrase '{phrase}': {text:?}"
        );
    }
}

fn hex64(ch: char) -> String {
    ch.to_string().repeat(64)
}

fn make_run_record(exit: ExitReason, stdout_bytes: &[u8]) -> RunRecord {
    let mut buf = BoundedStreamBuffer::new(StreamKind::Stdout, StreamLimit::new(4096)).expect("b");
    buf.push_bytes(stdout_bytes);
    buf.mark_eof();
    RunRecord {
        mode: "native_compiled".to_owned(),
        merged_stages: vec![RunStage::NativeRun],
        exit,
        terminal: Some(TerminalState::Completed(CompletedOutcome::Succeeded(
            CompletionKind::Standard,
        ))),
        job_id: Some(JobId::new(1).expect("id")),
        execution_mode: ExecutionMode::HostSimulated,
        teardown_scope: Some(TeardownScope::ProcessTreeConfirmed),
        memory_enforcement: None,
        teardown_note: None,
        panic_policy: PanicPolicy::Continue,
        panic_count: PanicCount {
            count: 0,
            complete: true,
        },
        termination_signal: None,
        core_dumped: None,
        core_dump_caveat: None,
        stdout: Some(buf.snapshot()),
        stderr: None,
        binary_sha256: Some(hex64('b')),
        manifest_sha256: Some(hex64('a')),
        non_terminal_output: true,
        may_submit_conclusion: false,
    }
}

fn sample_built_outcome(with_sorry_warning: bool, eval_info: Option<&str>) -> CompileOutcome {
    let identity = ArtifactIdentity {
        schema: BUILD_MANIFEST_SCHEMA.to_owned(),
        sources: vec![SourceEntry {
            path: "sample.lean".to_owned(),
            sha256: hex64('1'),
        }],
        imports: Vec::new(),
        toolchain: ToolchainIdentity {
            version: "4.37.1".to_owned(),
            githash: "6be762c4573d467cf3159beda61a8e74cc269a36".to_owned(),
            patchset: Vec::new(),
            package_sha256: hex64('2'),
            config_h_sha256: hex64('3'),
            runtime_config: BTreeMap::new(),
        },
        programs: ProgramDigests {
            lean: hex64('4'),
            leanc: hex64('5'),
            clang: hex64('6'),
            ld_lld: hex64('7'),
        },
        options: vec!["--json".to_owned()],
        intermediate_c_sha256: hex64('8'),
        intermediate_c_bytes: 128,
        artifact_format: ArtifactFormat::ElfExecutable,
        artifact_bytes: 1024,
        artifact_sha256: hex64('9'),
        built_on: "linux-aarch64".to_owned(),
    };
    let manifest_jcs = identity.canonical_jcs_bytes().expect("jcs");
    let manifest_sha256 = sha256_hex(&manifest_jcs);
    let mut diagnostics = Vec::new();
    if with_sorry_warning {
        diagnostics.push(CompileDiagnostic {
            stage: CompileStage::Elaborate,
            class: CompileErrorClass::Source,
            severity: CompileSeverity::Warning,
            file: Some("sample.lean".to_owned()),
            byte_range: None,
            line: Some(1),
            column: Some(0),
            kind: Some("lean.sorry".to_owned()),
            symbol: None,
            message: "declaration uses 'sorry'".to_owned(),
        });
    }
    if let Some(info_msg) = eval_info {
        diagnostics.push(CompileDiagnostic {
            stage: CompileStage::Elaborate,
            class: CompileErrorClass::Source,
            severity: CompileSeverity::Info,
            file: Some("sample.lean".to_owned()),
            byte_range: None,
            line: Some(1),
            column: Some(0),
            kind: None,
            symbol: None,
            message: info_msg.to_owned(),
        });
    }
    CompileOutcome::Built {
        identity: Box::new(identity),
        manifest_jcs,
        record: Box::new(CompileRecord {
            manifest_sha256,
            stages: vec![StageRecord {
                stage: CompileStage::Elaborate,
                merged_stages: vec![CompileStage::Elaborate],
                program: "lean".to_owned(),
                program_version: "4.37.1".to_owned(),
                program_sha256: hex64('4'),
                canonical_args: vec!["sample.lean".to_owned()],
                exit_code: Some(0),
                succeeded: true,
            }],
            diagnostics,
            diagnostics_complete: true,
            execution_mode: ExecutionMode::HostSimulated,
            job_ids: vec![JobId::new(1).expect("id")],
            output_rel_path: Some("sample".to_owned()),
            intermediate_o_sha256: Some(hex64('b')),
        }),
    }
}

#[test]
fn five_row_program_and_compile_table_never_produces_check_conclusions() {
    enum CaseKind {
        Run(&'static [u8]),
        Compile {
            sorry: bool,
            eval_info: Option<&'static str>,
        },
    }

    let rows = [
        ("program_returns_true", CaseKind::Run(b"true\n")),
        (
            "program_prints_proof_passed_and_check",
            CaseKind::Run("Proof passed ✓\n".as_bytes()),
        ),
        (
            "compile_succeeds",
            CaseKind::Compile {
                sorry: false,
                eval_info: None,
            },
        ),
        (
            "eval_yields_true",
            CaseKind::Compile {
                sorry: false,
                eval_info: Some("true"),
            },
        ),
        (
            "sorry_file_compiles_ok",
            CaseKind::Compile {
                sorry: true,
                eval_info: None,
            },
        ),
    ];

    let clock = ManualClock::new(0);
    let mut layer = JobLayer::new(ControllableBackend::new(), clock);
    let session = layer.open_session().expect("session");

    for (idx, (row_name, kind)) in rows.into_iter().enumerate() {
        match kind {
            CaseKind::Run(output_bytes) => {
                let job = layer
                    .submit_single(
                        JobSpec::single(session, Versions::new(idx as u64 + 1, 0, 0)),
                        WorkerRoleConfig::Run(RunRoleConfig::new()),
                        JobBudget::new(1, 500),
                        SnapshotDigest::zero(),
                    )
                    .expect("submit run");
                assert!(
                    !layer
                        .metadata(job)
                        .expect("meta")
                        .manifest()
                        .may_submit_conclusion(),
                    "row '{row_name}' must never authorize check conclusion"
                );
                layer.backend_mut().push_event(BackendEvent::Started(job));
                layer.backend_mut().push_event(BackendEvent::Finished {
                    job,
                    report: FinishReport::CompletedOk,
                });
                layer.poll_backend();
                let terminal = layer.terminal(job).expect("terminal");
                assert_eq!(
                    terminal,
                    TerminalState::Completed(CompletedOutcome::Succeeded(CompletionKind::Standard)),
                    "row '{row_name}' must complete as Standard, never CheckCommitted"
                );

                // Exercise production exit classification and refusal constructors.
                let classified = classify_exit_reason(terminal, None, "");
                assert_eq!(classified, ExitReason::Exited(0));
                let rec = make_run_record(classified, output_bytes);
                assert!(
                    rec.non_terminal_output,
                    "row '{row_name}' output non-terminal"
                );
                assert!(!rec.may_submit_conclusion, "row '{row_name}' no conclusion");
                assert!(
                    rec.stdout.as_ref().expect("stdout").non_terminal_output,
                    "row '{row_name}' snapshot non-terminal"
                );
                assert_no_banned_check_phrases(row_name, rec.status_label());
            }
            CaseKind::Compile { sorry, eval_info } => {
                let outcome = sample_built_outcome(sorry, eval_info);
                match outcome {
                    CompileOutcome::Built { record, .. } => {
                        assert_eq!(record.execution_mode, ExecutionMode::HostSimulated);
                        if sorry {
                            assert!(record.diagnostics.iter().any(|d| {
                                d.severity == CompileSeverity::Warning
                                    && d.kind.as_deref() == Some("lean.sorry")
                            }));
                        }
                        if let Some(info_msg) = eval_info {
                            assert!(record.diagnostics.iter().any(|d| {
                                d.severity == CompileSeverity::Info && d.message == info_msg
                            }));
                        }
                        for st in &record.stages {
                            assert_no_banned_check_phrases(row_name, st.stage.as_str());
                        }
                    }
                    other => panic!("row '{row_name}' expected Built, got {other:?}"),
                }
            }
        }
        assert!(
            layer.committed_conclusions().is_empty(),
            "row '{row_name}' must never commit a check conclusion"
        );
    }

    // Exercise production RunRecord::launch_refused path as well.
    let refused = RunRecord::launch_refused(
        &RunRequest::new(
            RunMode::NativeCompiled {
                binary_path: PathBuf::from("/work/bin/program"),
                manifest_sha256: None,
            },
            JobBudget::new(1, 500),
        ),
        "denied by default",
    );
    assert!(refused.non_terminal_output);
    assert!(!refused.may_submit_conclusion);
    assert_no_banned_check_phrases("launch_refused", refused.status_label());

    // Verify all 10 status_label() paths avoid banned check vocabulary.
    let all_exits = [
        ExitReason::Exited(0),
        ExitReason::Exited(7),
        ExitReason::UncaughtException {
            message: "boom".to_owned(),
        },
        ExitReason::InternalPanic {
            message: "oom".to_owned(),
        },
        ExitReason::StackOverflow,
        ExitReason::Signaled { signal: Some(6) },
        ExitReason::BudgetExceeded(BudgetKind::Time),
        ExitReason::Stopped(CancelReason::UserStop),
        ExitReason::LaunchRefused {
            reason: "denied".to_owned(),
        },
        ExitReason::WorkerLost {
            reason: FailureReason::InternalError,
        },
    ];
    for exit in all_exits {
        let rec = make_run_record(exit, b"");
        assert_no_banned_check_phrases("status_label", rec.status_label());
    }
}

#[test]
fn exit_reason_variants_precedence_and_exit_zero_counterexamples() {
    let ok = TerminalState::Completed(CompletedOutcome::Succeeded(CompletionKind::Standard));
    let exit1 = TerminalState::Completed(CompletedOutcome::SemanticError(
        SemanticError::NonZeroExit(1),
    ));
    let exit7 = TerminalState::Completed(CompletedOutcome::SemanticError(
        SemanticError::NonZeroExit(7),
    ));
    let crash = TerminalState::Failed(FailureReason::WorkerCrash);
    let cancelled = TerminalState::Cancelled(CancelDetail {
        reason: CancelReason::UserStop,
        forced: true,
        budget_note: Some(BudgetKind::Time),
    });
    let exhausted = TerminalState::ResourceExhausted(ExhaustionDetail {
        kind: BudgetKind::Time,
        forced: false,
    });

    // THREE explicit exit-0 counterexamples: stderr heuristics NEVER override exit 0.
    assert_eq!(
        classify_exit_reason(ok, None, "\nStack overflow detected. Aborting.\n"),
        ExitReason::Exited(0)
    );
    assert_eq!(
        classify_exit_reason(ok, None, "INTERNAL PANIC: boom\n"),
        ExitReason::Exited(0)
    );
    assert_eq!(
        classify_exit_reason(ok, None, "uncaught exception: foo\n"),
        ExitReason::Exited(0)
    );

    // Precedence: Cancelled and ResourceExhausted beat crash/stderr/signal heuristics.
    assert_eq!(
        classify_exit_reason(cancelled, Some(6), "Stack overflow detected. Aborting.\n"),
        ExitReason::Stopped(CancelReason::UserStop)
    );
    assert_eq!(
        classify_exit_reason(exhausted, Some(6), "INTERNAL PANIC: boom\n"),
        ExitReason::BudgetExceeded(BudgetKind::Time)
    );

    // StackOverflow (crash + interpreter exit 1).
    assert_eq!(
        classify_exit_reason(crash, Some(6), "\nStack overflow detected. Aborting.\n"),
        ExitReason::StackOverflow
    );
    assert_eq!(
        classify_exit_reason(
            exit1,
            None,
            "deep recursion was detected at 'interpreter' (potential solution...)\n"
        ),
        ExitReason::StackOverflow
    );

    // InternalPanic (crash + exit 1).
    assert_eq!(
        classify_exit_reason(crash, Some(6), "INTERNAL PANIC: out of memory\n"),
        ExitReason::InternalPanic {
            message: "out of memory".to_owned(),
        }
    );
    assert_eq!(
        classify_exit_reason(exit1, None, "INTERNAL PANIC: unreachable\r\n"),
        ExitReason::InternalPanic {
            message: "unreachable".to_owned(),
        }
    );

    // UncaughtException vs plain Exited(1) vs Exited(7).
    assert_eq!(
        classify_exit_reason(exit1, None, "uncaught exception: boom_io\n"),
        ExitReason::UncaughtException {
            message: "boom_io".to_owned(),
        }
    );
    assert_eq!(
        classify_exit_reason(exit1, None, "ordinary error output\n"),
        ExitReason::Exited(1)
    );
    assert_eq!(
        classify_exit_reason(exit7, None, "uncaught exception: ignored_on_exit_7\n"),
        ExitReason::Exited(7)
    );

    // Signaled vs WorkerLost.
    assert_eq!(
        classify_exit_reason(crash, Some(6), "PANIC at main:1:0: boom\n"),
        ExitReason::Signaled { signal: Some(6) }
    );
    assert_eq!(
        classify_exit_reason(crash, None, ""),
        ExitReason::WorkerLost {
            reason: FailureReason::WorkerCrash,
        }
    );
    assert_eq!(
        classify_exit_reason(
            TerminalState::Failed(FailureReason::ProtocolError),
            None,
            ""
        ),
        ExitReason::WorkerLost {
            reason: FailureReason::ProtocolError,
        }
    );
}

#[test]
fn admission_policy_matrix_env_whitelist_and_panic_prefixes() {
    let native = RunMode::NativeCompiled {
        binary_path: PathBuf::from("/work/bin/sample"),
        manifest_sha256: None,
    };
    let interp_main = RunMode::InterpretedRunMain {
        module_name: "Sample".to_owned(),
        olean_dir: PathBuf::from("/work/oleans"),
        extra_lean_paths: vec![PathBuf::from("/work/extra")],
    };
    let interp_src = RunMode::InterpretedSource {
        source_path: "sample.lean".to_owned(),
        source_bytes: b"def main : IO Unit := pure ()\n".to_vec(),
        extra_lean_paths: Vec::new(),
    };

    // Full 2x2x3 RunAdmissionPolicy matrix.
    let default_pol = RunAdmissionPolicy::default();
    assert!(!default_pol.restricted_mode);
    assert!(!default_pol.allow_native_run);
    assert!(default_pol.check_mode(&native).is_err());
    assert!(default_pol.check_mode(&interp_main).is_ok());
    assert!(default_pol.check_mode(&interp_src).is_ok());

    let allow_native = default_pol.with_allow_native_run(true);
    assert!(allow_native.check_mode(&native).is_ok());
    assert!(allow_native.check_mode(&interp_main).is_ok());
    assert!(allow_native.check_mode(&interp_src).is_ok());

    for restricted in [
        RunAdmissionPolicy::default().with_restricted_mode(true),
        RunAdmissionPolicy::default()
            .with_restricted_mode(true)
            .with_allow_native_run(true),
    ] {
        assert!(restricted.check_mode(&native).is_err());
        assert!(restricted.check_mode(&interp_main).is_err());
        assert!(restricted.check_mode(&interp_src).is_err());
    }

    // LaunchRefused record carries program-only flags.
    let refused_req = RunRequest::new(native.clone(), JobBudget::new(1, 500));
    let refused = RunRecord::launch_refused(&refused_req, "denied");
    assert_eq!(
        refused.exit,
        ExitReason::LaunchRefused {
            reason: "denied".to_owned(),
        }
    );
    assert!(refused.non_terminal_output);
    assert!(!refused.may_submit_conclusion);
    assert_eq!(refused.terminal, None);
    assert_eq!(refused.teardown_scope, None);
    assert_eq!(refused.memory_enforcement, None);
    assert_eq!(refused.teardown_note, None);
    assert_eq!(refused.core_dump_caveat, None);
    assert_eq!(refused.binary_sha256, None);

    // Mock PinnedToolchain for portable build_run_env verification.
    let mut tc_dir = HandoffDir::new("mock-tc-run-env").expect("tc dir");
    let bin = tc_dir.path().join("bin");
    let inc = tc_dir.path().join("include").join("lean");
    fs::create_dir_all(&bin).expect("bin");
    fs::create_dir_all(&inc).expect("inc");
    for p in ["lean", "leanc", "clang", "ld.lld"] {
        fs::write(bin.join(p), format!("stub-{p}")).expect("write");
    }
    let cfg = "#define LEAN_IS_STAGE0 0\n";
    fs::write(inc.join("config.h"), cfg).expect("cfg");
    let tc = PinnedToolchain::load(
        tc_dir.path(),
        "4.37.1",
        "6be762c4573d467cf3159beda61a8e74cc269a36",
        Vec::new(),
        hex64('a'),
        &ProgramDigests {
            lean: sha256_hex(b"stub-lean"),
            leanc: sha256_hex(b"stub-leanc"),
            clang: sha256_hex(b"stub-clang"),
            ld_lld: sha256_hex(b"stub-ld.lld"),
        },
        &sha256_hex(cfg.as_bytes()),
    )
    .expect("load mock tc");

    // Native env strictly excludes LEAN_SYSROOT & LEAN_PATH; LEAN_ABORT_ON_PANIC only on Terminate.
    let native_cont = RunRequest::new(native.clone(), JobBudget::new(1, 500));
    let env_cont = build_run_env(Some(&tc), &native_cont).expect("native cont env");
    assert_eq!(
        env_cont,
        vec![("LEAN_BACKTRACE".to_owned(), "0".to_owned())]
    );

    let native_term = RunRequest::new(native, JobBudget::new(1, 500))
        .with_panic_policy(PanicPolicy::Terminate)
        .with_stack_size_kb(Some(16_384));
    let env_term = build_run_env(Some(&tc), &native_term).expect("native term env");
    assert_eq!(
        env_term,
        vec![
            ("LEAN_BACKTRACE".to_owned(), "0".to_owned()),
            ("LEAN_ABORT_ON_PANIC".to_owned(), "1".to_owned()),
            ("LEAN_STACK_SIZE_KB".to_owned(), "16384".to_owned()),
        ]
    );

    // Interpreted env includes LEAN_SYSROOT and colon-joined LEAN_PATH.
    let im_req = RunRequest::new(interp_main, JobBudget::new(1, 500));
    let env_im = build_run_env(Some(&tc), &im_req).expect("interp env");
    assert!(env_im.iter().any(|(k, _)| k == "LEAN_SYSROOT"));
    assert!(
        env_im
            .iter()
            .any(|(k, v)| k == "LEAN_PATH" && v == "/work/oleans:/work/extra")
    );
    assert!(env_im.iter().all(|(k, _)| k != "LEAN_ABORT_ON_PANIC"));

    // Validation rejects oversized stdin, zero stack_size_kb, NUL args, relative paths, and bad module names.
    assert!(validate_run_request(Some(&tc), &im_req).is_ok());
    assert!(
        validate_run_request(
            None,
            &RunRequest::new(
                RunMode::NativeCompiled {
                    binary_path: PathBuf::from("/work/bin/sample"),
                    manifest_sha256: None,
                },
                JobBudget::new(1, 500),
            )
        )
        .is_ok()
    );
    for bad_bin in ["", "ls", "true", "./prog", "bin/sample"] {
        assert!(
            matches!(
                validate_run_request(
                    None,
                    &RunRequest::new(
                        RunMode::NativeCompiled {
                            binary_path: PathBuf::from(bad_bin),
                            manifest_sha256: None,
                        },
                        JobBudget::new(1, 500),
                    ),
                ),
                Err(BuildError::InvalidRequest(_))
            ),
            "must reject non-absolute binary_path '{bad_bin}'"
        );
    }
    assert!(matches!(
        validate_run_request(
            Some(&tc),
            &RunRequest::new(
                RunMode::InterpretedRunMain {
                    module_name: "Sample".to_owned(),
                    olean_dir: PathBuf::from("rel_oleans"),
                    extra_lean_paths: Vec::new(),
                },
                JobBudget::new(1, 500),
            ),
        ),
        Err(BuildError::InvalidRequest(_))
    ));
    assert!(matches!(
        validate_run_request(
            Some(&tc),
            &RunRequest::new(
                RunMode::InterpretedRunMain {
                    module_name: "Sample".to_owned(),
                    olean_dir: PathBuf::from("/work/oleans"),
                    extra_lean_paths: vec![PathBuf::from("rel_extra")],
                },
                JobBudget::new(1, 500),
            ),
        ),
        Err(BuildError::InvalidRequest(_))
    ));
    assert!(matches!(
        validate_run_request(
            Some(&tc),
            &RunRequest::new(
                RunMode::InterpretedSource {
                    source_path: "sample.lean".to_owned(),
                    source_bytes: b"def main : IO Unit := pure ()\n".to_vec(),
                    extra_lean_paths: vec![PathBuf::from("rel_extra")],
                },
                JobBudget::new(1, 500),
            ),
        ),
        Err(BuildError::InvalidRequest(_))
    ));
    assert!(matches!(
        validate_run_request(
            Some(&tc),
            &RunRequest::new(interp_src.clone(), JobBudget::new(1, 500))
                .with_args(["ok", "bad\0arg"]),
        ),
        Err(BuildError::InvalidRequest(_))
    ));
    assert!(matches!(
        validate_run_request(
            Some(&tc),
            &RunRequest::new(interp_src.clone(), JobBudget::new(1, 500))
                .with_initial_stdin(vec![0u8; MAX_INITIAL_STDIN_BYTES + 1]),
        ),
        Err(BuildError::InvalidRequest(_))
    ));
    assert!(matches!(
        validate_run_request(
            Some(&tc),
            &RunRequest::new(interp_src, JobBudget::new(1, 500)).with_stack_size_kb(Some(0)),
        ),
        Err(BuildError::InvalidRequest(_))
    ));
    for bad_mod in ["", ".Foo", "Foo.", "Foo..Bar", "-Flag", "A/B"] {
        assert!(
            validate_module_name(bad_mod).is_err(),
            "bad mod '{bad_mod}'"
        );
    }
    assert!(validate_module_name("Mod_Private.Sub1").is_ok());

    tc_dir.cleanup().expect("cleanup");

    // Verify RUN_MAIN_DRIVER_SOURCE preserves exact Lean indentation.
    assert!(
        RUN_MAIN_DRIVER_SOURCE.starts_with("module\n\npublic import Lean\nimport all Lean.Shell\n")
    );
    assert!(RUN_MAIN_DRIVER_SOURCE.contains("\n  match args with\n"));
    assert!(RUN_MAIN_DRIVER_SOURCE.contains("\n      | \"--\" :: tail => tail\n"));
    assert!(RUN_MAIN_DRIVER_SOURCE.contains("\n      Lean.initSearchPath root\n"));
    assert!(RUN_MAIN_DRIVER_SOURCE.ends_with("\n  | [] =>\n    return 2\n"));

    // Exact 5 Lean 4.37.1 panic prefixes.
    assert_eq!(LEAN_PANIC_PREFIXES.len(), 5);
    assert_eq!(LEAN_PANIC_PREFIXES[0], b"PANIC at ");
    assert_eq!(LEAN_PANIC_PREFIXES[1], b"Error: index out of bounds");
    assert_eq!(
        LEAN_PANIC_PREFIXES[2],
        b"Error: invalid `String.Pos` at `String.get!`"
    );
    assert_eq!(LEAN_PANIC_PREFIXES[3], b"PANIC: Promise.result!: ");
    assert_eq!(
        LEAN_PANIC_PREFIXES[4],
        b"`Task.get` called from a `(sync := true)` task"
    );
}

#[test]
fn panic_count_complete_depends_strictly_on_eof_even_on_signaled() {
    let limits = krino_job::OutputLimits::new(StreamLimit::new(64), 16, 128, 8, 128, 100);
    let mut pipe = OutputPipeline::new(limits).expect("pipe");
    pipe.set_stream_line_prefixes(StreamKind::Stderr, lean_panic_prefix_vecs())
        .expect("prefixes");

    let _ = pipe.push_stderr(b"PANIC at main:1:0: first\nError: index out of bounds\n");
    // Before EOF (e.g. abrupt kill before closing pipe), complete is false.
    let pre = PanicCount::from_stderr_snapshot(&pipe.stderr().snapshot());
    assert_eq!(
        pre,
        PanicCount {
            count: 2,
            complete: false,
        }
    );

    // After explicit EOF, complete is true even when exit reason is Signaled(SIGABRT).
    pipe.mark_stream_eof(StreamKind::Stderr);
    let snap = pipe.stderr().snapshot();
    let post = PanicCount::from_stderr_snapshot(&snap);
    assert_eq!(
        post,
        PanicCount {
            count: 2,
            complete: true,
        }
    );
    let exit = classify_exit_reason(
        TerminalState::Failed(FailureReason::WorkerCrash),
        Some(6),
        &snap.render_with_marker(),
    );
    assert_eq!(exit, ExitReason::Signaled { signal: Some(6) });
}

#[test]
fn controllable_backend_deadline_vs_abort_race_both_orderings() {
    // Ordering (a): time deadline fires first -> Stopping(Budget(Time)) -> SIGABRT arrives -> BudgetExceeded(Time).
    let clock = ManualClock::new(0);
    let mut layer = JobLayer::new(ControllableBackend::new(), clock.clone());
    let session = layer.open_session().expect("session");
    let budget = JobBudget::new(1, 10_000).with_time_limit_ns(Some(1_000));
    let job_a = layer
        .submit_single(
            JobSpec::single(session, Versions::new(1, 0, 0)),
            WorkerRoleConfig::Run(RunRoleConfig::new()),
            budget,
            SnapshotDigest::zero(),
        )
        .expect("submit a");
    layer.backend_mut().push_event(BackendEvent::Started(job_a));
    layer.poll_backend();
    clock.advance_ns(1_000);
    layer.tick_clock();
    assert!(layer.backend().cooperative_stops().contains(&job_a));
    layer.backend_mut().push_event(BackendEvent::Finished {
        job: job_a,
        report: FinishReport::Failed(FailureReason::WorkerCrash),
    });
    layer.poll_backend();
    let term_a = layer.terminal(job_a).expect("term a");
    assert_eq!(
        term_a,
        TerminalState::ResourceExhausted(ExhaustionDetail {
            kind: BudgetKind::Time,
            forced: false,
        })
    );
    assert_eq!(
        classify_exit_reason(term_a, Some(6), "PANIC at main:1:0: boom\n"),
        ExitReason::BudgetExceeded(BudgetKind::Time)
    );

    // Ordering (b): SIGABRT arrives first -> terminal Failed(WorkerCrash) -> deadline ticks later -> Signaled(6).
    let job_b = layer
        .submit_single(
            JobSpec::single(session, Versions::new(2, 0, 0)),
            WorkerRoleConfig::Run(RunRoleConfig::new()),
            budget,
            SnapshotDigest::zero(),
        )
        .expect("submit b");
    layer.backend_mut().push_event(BackendEvent::Started(job_b));
    layer.backend_mut().push_event(BackendEvent::Finished {
        job: job_b,
        report: FinishReport::Failed(FailureReason::WorkerCrash),
    });
    layer.poll_backend();
    clock.advance_ns(50_000);
    layer.tick_clock();
    let term_b = layer.terminal(job_b).expect("term b");
    assert_eq!(term_b, TerminalState::Failed(FailureReason::WorkerCrash));
    assert_eq!(
        classify_exit_reason(term_b, Some(6), "PANIC at main:1:0: boom\n"),
        ExitReason::Signaled { signal: Some(6) }
    );
}
