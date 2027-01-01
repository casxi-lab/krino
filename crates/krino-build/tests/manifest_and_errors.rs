//! Portable tests for build manifest identity vs record separation, staleness
//! sensitivity, all five error attribution classes, `corpus/build/` manifest
//! completeness, `PinnedToolchain` validation, and `NeedsExecRight` pre-start
//! zero-launch short-circuiting.

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::Path;

use krino_build::{
    ArtifactFormat, ArtifactIdentity, BUILD_MANIFEST_SCHEMA, BuildError, CompileDiagnostic,
    CompileErrorClass, CompileOutcome, CompileRecord, CompileRequest, CompileSeverity,
    CompileStage, DEFAULT_MAX_ARTIFACT_BYTES, DEFAULT_MAX_INTERMEDIATE_BYTES, ManifestError,
    PinnedToolchain, ProgramDigests, SizeLimits, SourceEntry, StageRecord, ToolchainIdentity,
    Utf8ByteRange, attribute_c_compile_error, attribute_lean_diagnostics, attribute_link_error,
    check_prestart_exec_right, collect_lean_non_error_diagnostics, line_col_to_byte_offset,
    sha256_hex, validate_compile_request, validate_compile_source_path,
};
use krino_job::{
    ControllableBackend, ExecRight, ExecutionMode, HandoffDir, JobBudget, JobId, JobLayer,
    ManualClock,
};

fn hex64(ch: char) -> String {
    ch.to_string().repeat(64)
}

fn sample_identity() -> ArtifactIdentity {
    let mut runtime_config = BTreeMap::new();
    runtime_config.insert("LEAN_IS_STAGE0".to_owned(), "0".to_owned());
    runtime_config.insert("LEAN_MIMALLOC".to_owned(), "1".to_owned());

    ArtifactIdentity {
        schema: BUILD_MANIFEST_SCHEMA.to_owned(),
        sources: vec![SourceEntry {
            path: "fib_args.lean".to_owned(),
            sha256: hex64('1'),
        }],
        imports: vec![SourceEntry {
            path: "Init.olean".to_owned(),
            sha256: hex64('2'),
        }],
        toolchain: ToolchainIdentity {
            version: "4.37.1".to_owned(),
            githash: "6be762c4573d467cf3159beda61a8e74cc269a36".to_owned(),
            patchset: vec!["0001-base.patch".to_owned()],
            package_sha256: hex64('3'),
            config_h_sha256: hex64('4'),
            runtime_config,
        },
        programs: ProgramDigests {
            lean: hex64('5'),
            leanc: hex64('6'),
            clang: hex64('7'),
            ld_lld: hex64('8'),
        },
        options: vec![
            "--json".to_owned(),
            "-O2".to_owned(),
            "-ffile-prefix-map=<scratch>=.".to_owned(),
            "-Wl,--build-id=none".to_owned(),
        ],
        intermediate_c_sha256: hex64('9'),
        intermediate_c_bytes: 12_345,
        artifact_format: ArtifactFormat::ElfExecutable,
        artifact_bytes: 6_400_000,
        artifact_sha256: hex64('a'),
        built_on: "linux-aarch64".to_owned(),
    }
}

#[test]
fn manifest_identity_staleness_and_record_separation() {
    let base = sample_identity();
    let base_jcs = base.canonical_jcs_bytes().expect("canonical jcs");
    let base_sha = base.manifest_sha256_hex().expect("manifest sha");
    assert!(!base.is_stale(&base));

    // Record-only metadata differs without changing identity or staleness.
    let rec_a = CompileRecord {
        manifest_sha256: base_sha.clone(),
        stages: vec![StageRecord {
            stage: CompileStage::Elaborate,
            merged_stages: vec![CompileStage::Elaborate],
            program: "lean".to_owned(),
            program_version: "4.37.1".to_owned(),
            program_sha256: hex64('5'),
            canonical_args: vec!["fib_args.lean".to_owned()],
            exit_code: Some(0),
            succeeded: true,
        }],
        execution_mode: ExecutionMode::HostSimulated,
        diagnostics: vec![CompileDiagnostic {
            stage: CompileStage::Elaborate,
            class: CompileErrorClass::Source,
            severity: CompileSeverity::Warning,
            file: Some("fib_args.lean".to_owned()),
            byte_range: None,
            line: Some(1),
            column: Some(0),
            kind: None,
            symbol: None,
            message: "declaration uses 'sorry'".to_owned(),
        }],
        diagnostics_complete: true,
        job_ids: vec![JobId::new(1).expect("id")],
        output_rel_path: Some("out_a".to_owned()),
        intermediate_o_sha256: Some(hex64('b')),
    };
    let rec_b = CompileRecord {
        manifest_sha256: base_sha.clone(),
        stages: Vec::new(),
        diagnostics: Vec::new(),
        diagnostics_complete: false,
        execution_mode: ExecutionMode::HostSimulated,
        job_ids: vec![JobId::new(99).expect("id")],
        output_rel_path: Some("out_b".to_owned()),
        intermediate_o_sha256: Some(hex64('c')),
    };
    assert_ne!(rec_a, rec_b);
    assert_eq!(rec_a.manifest_sha256, rec_b.manifest_sha256);
    assert!(!base.is_stale(&base.clone()));

    // Every identity field mutation triggers staleness and changes JCS + SHA-256.
    type IdentityMutator = (&'static str, fn(&mut ArtifactIdentity));
    let mutations: &[IdentityMutator] = &[
        ("sources.path", |m| {
            m.sources[0].path = "other.lean".to_owned()
        }),
        ("sources.sha256", |m| m.sources[0].sha256 = hex64('f')),
        ("imports", |m| m.imports.clear()),
        ("toolchain.version", |m| {
            m.toolchain.version = "4.37.2".to_owned()
        }),
        ("toolchain.githash", |m| {
            m.toolchain.githash = "0".repeat(40)
        }),
        ("toolchain.patchset", |m| {
            m.toolchain.patchset.push("0002.patch".to_owned())
        }),
        ("toolchain.package_sha256", |m| {
            m.toolchain.package_sha256 = hex64('f')
        }),
        ("toolchain.config_h_sha256", |m| {
            m.toolchain.config_h_sha256 = hex64('f')
        }),
        ("toolchain.runtime_config", |m| {
            m.toolchain
                .runtime_config
                .insert("LEAN_IS_STAGE0".to_owned(), "1".to_owned());
        }),
        ("programs.lean", |m| m.programs.lean = hex64('f')),
        ("programs.leanc", |m| m.programs.leanc = hex64('f')),
        ("programs.clang", |m| m.programs.clang = hex64('f')),
        ("programs.ld_lld", |m| m.programs.ld_lld = hex64('f')),
        ("options", |m| m.options.push("-g".to_owned())),
        ("intermediate_c_sha256", |m| {
            m.intermediate_c_sha256 = hex64('f')
        }),
        ("intermediate_c_bytes", |m| m.intermediate_c_bytes += 1),
        ("artifact_format", |m| {
            m.artifact_format = ArtifactFormat::SharedLibrary
        }),
        ("artifact_bytes", |m| m.artifact_bytes += 1),
        ("artifact_sha256", |m| m.artifact_sha256 = hex64('f')),
        ("built_on", |m| m.built_on = "linux-x86_64".to_owned()),
    ];

    for (label, mutate) in mutations {
        let mut altered = base.clone();
        mutate(&mut altered);
        assert!(
            base.is_stale(&altered),
            "mutation '{label}' must mark stale"
        );
        let altered_jcs = altered.canonical_jcs_bytes().expect("altered jcs");
        let altered_sha = altered.manifest_sha256_hex().expect("altered sha");
        assert_ne!(altered_jcs, base_jcs, "JCS must change for '{label}'");
        assert_ne!(altered_sha, base_sha, "SHA must change for '{label}'");
    }

    // Validation rejects absolute paths, parent traversal, empty/dot segments, and bad schemas.
    for bad_rel in [
        "/abs/fib.lean",
        "../escape.olean",
        "a//b.lean",
        "a/./b.lean",
        "./a.lean",
    ] {
        let mut bad_p = base.clone();
        bad_p.sources[0].path = bad_rel.to_owned();
        assert!(
            matches!(bad_p.validate(), Err(ManifestError::InvalidRelativePath(_))),
            "manifest must reject relative path '{bad_rel}'"
        );
    }

    let mut parent_path = base.clone();
    parent_path.imports[0].path = "../escape.olean".to_owned();
    assert!(matches!(
        parent_path.validate(),
        Err(ManifestError::InvalidRelativePath(_))
    ));

    let mut bad_schema = base.clone();
    bad_schema.schema = "krino.build/99".to_owned();
    assert!(matches!(
        bad_schema.validate(),
        Err(ManifestError::InvalidSchema(_))
    ));
    assert!(base.is_stale(&bad_schema));

    // Order-insensitive sources/imports produce identical JCS and are NOT stale.
    let mut multi_a = base.clone();
    multi_a.sources = vec![
        SourceEntry {
            path: "a.lean".to_owned(),
            sha256: hex64('1'),
        },
        SourceEntry {
            path: "b.lean".to_owned(),
            sha256: hex64('2'),
        },
    ];
    multi_a.imports = vec![
        SourceEntry {
            path: "Alpha.olean".to_owned(),
            sha256: hex64('3'),
        },
        SourceEntry {
            path: "Beta.olean".to_owned(),
            sha256: hex64('4'),
        },
    ];
    let mut multi_b = multi_a.clone();
    multi_b.sources.reverse();
    multi_b.imports.reverse();
    assert_eq!(
        multi_a.canonical_jcs_bytes().expect("multi_a jcs"),
        multi_b.canonical_jcs_bytes().expect("multi_b jcs")
    );
    assert!(!multi_a.is_stale(&multi_b));

    // Reject empty sources and empty required identity strings.
    let mut empty_sources = base.clone();
    empty_sources.sources.clear();
    assert_eq!(empty_sources.validate(), Err(ManifestError::EmptySources));
    assert!(base.is_stale(&empty_sources));

    let mut empty_ver = base.clone();
    empty_ver.toolchain.version.clear();
    assert_eq!(
        empty_ver.validate(),
        Err(ManifestError::EmptyField("toolchain.version"))
    );

    let mut empty_git = base.clone();
    empty_git.toolchain.githash.clear();
    assert_eq!(
        empty_git.validate(),
        Err(ManifestError::EmptyField("toolchain.githash"))
    );

    let mut empty_built_on = base;
    empty_built_on.built_on.clear();
    assert_eq!(
        empty_built_on.validate(),
        Err(ManifestError::EmptyField("built_on"))
    );
}

#[test]
fn size_limits_defaults_and_overrides_match_exact_byte_budgets() {
    assert_eq!(SizeLimits::default().max_intermediate_bytes, 16_777_216);
    assert_eq!(SizeLimits::default().max_artifact_bytes, 33_554_432);
    assert_eq!(DEFAULT_MAX_INTERMEDIATE_BYTES, 16_777_216);
    assert_eq!(DEFAULT_MAX_ARTIFACT_BYTES, 33_554_432);
    assert_eq!(
        SizeLimits::default()
            .with_max_artifact_bytes(300_000_000)
            .max_artifact_bytes,
        300_000_000
    );
}

#[test]
fn error_attribution_covers_all_five_classes_utf8_crlf_and_extern_lookup() {
    // 1. Source error with multi-byte UTF-8 and CRLF line endings.
    let utf8_crlf = "-- κρίνω\r\ndef bad : Nat := \"no\"\r\n";
    let ndjson_type = r#"{"caption":"","data":"Type mismatch\n  \"no\"\nhas type\n  String","endPos":{"column":21,"line":2},"fileName":"bad.lean","isSilent":false,"keepFullRange":false,"kind":"[anonymous]","pos":{"column":17,"line":2},"severity":"error"}"#;
    let (stage, class, diags, indet) =
        attribute_lean_diagnostics("bad.lean", utf8_crlf, ndjson_type, "", false, false);
    assert_eq!(stage, CompileStage::Elaborate);
    assert_eq!(class, CompileErrorClass::Source);
    assert!(!indet);
    assert_eq!(diags.len(), 1);
    let range = diags[0].byte_range.expect("byte range");
    assert_eq!(&utf8_crlf[range.start..range.end], "\"no\"");
    assert_eq!(line_col_to_byte_offset(utf8_crlf, 1, 3), Some(3));
    assert_eq!(
        line_col_to_byte_offset(utf8_crlf, 1, 8),
        Some("-- κρίνω".len())
    );

    // 1b. Counterexamples: keyword lookalikes in source errors stay Elaborate/Source;
    // Dependency takes precedence over IR; has_olean with JSON error stays Elaborate/Source.
    let counterexamples = [
        (
            r#"{"data":"Type mismatch \"emit code\" has type String","fileName":"c.lean","kind":"[anonymous]","pos":{"column":0,"line":1},"severity":"error"}"#,
            CompileStage::Elaborate,
            CompileErrorClass::Source,
        ),
        (
            r#"{"data":"Type mismatch \"noncomputable\"","fileName":"c.lean","kind":"[anonymous]","pos":{"column":0,"line":1},"severity":"error"}"#,
            CompileStage::Elaborate,
            CompileErrorClass::Source,
        ),
        (
            r#"{"data":"Unknown identifier `noncomputableHelper`","fileName":"c.lean","kind":"lean.unknownIdentifier","pos":{"column":0,"line":1},"severity":"error"}"#,
            CompileStage::Elaborate,
            CompileErrorClass::Source,
        ),
        (
            r#"{"data":"Type mismatch \"a.olean\"","fileName":"c.lean","kind":"[anonymous]","pos":{"column":0,"line":1},"severity":"error"}"#,
            CompileStage::Elaborate,
            CompileErrorClass::Source,
        ),
        (
            r#"{"data":"Type mismatch \"code generator\"","fileName":"c.lean","kind":"[anonymous]","pos":{"column":0,"line":1},"severity":"error"}"#,
            CompileStage::Elaborate,
            CompileErrorClass::Source,
        ),
        (
            r#"{"data":"Type mismatch \"file 'a.olean'\"","fileName":"c.lean","kind":"[anonymous]","pos":{"column":0,"line":1},"severity":"error"}"#,
            CompileStage::Elaborate,
            CompileErrorClass::Source,
        ),
        (
            r#"{"data":"failed to compile 'partial' definition","fileName":"c.lean","kind":"[anonymous]","pos":{"column":0,"line":1},"severity":"error"}"#,
            CompileStage::Elaborate,
            CompileErrorClass::Source,
        ),
        (
            r#"{"data":"cannot import non-`module` LegacyMod from `module`","fileName":"c.lean","kind":"[anonymous]","pos":{"column":0,"line":1},"severity":"error"}"#,
            CompileStage::Elaborate,
            CompileErrorClass::Source,
        ),
        (
            r#"{"data":"Failed to compile `Foo`\n  internal error","fileName":"c.lean","kind":"[anonymous]","pos":{"column":0,"line":1},"severity":"error"}"#,
            CompileStage::LowerIr,
            CompileErrorClass::Source,
        ),
        (
            r#"{"data":"code generator does not support recursor `Nat.rec` yet, consider using `match ... with` and/or structural recursion","fileName":"c.lean","kind":"[anonymous]","pos":{"column":0,"line":1},"severity":"error"}"#,
            CompileStage::LowerIr,
            CompileErrorClass::Source,
        ),
        (
            r#"{"data":"failed to allocate 1048576 bytes for file '/opt/lean/Foo.olean' after mapping it failed: Cannot allocate memory","fileName":"c.lean","kind":"[anonymous]","pos":{"column":0,"line":1},"severity":"error"}"#,
            CompileStage::Elaborate,
            CompileErrorClass::Toolchain,
        ),
        (
            r#"{"data":"failed to allocate 1048576 bytes for file '/opt/lean/Foo.ir' after mapping it failed: Cannot allocate memory","fileName":"c.lean","kind":"[anonymous]","pos":{"column":0,"line":1},"severity":"error"}"#,
            CompileStage::Elaborate,
            CompileErrorClass::Toolchain,
        ),
        (
            r#"{"data":"failed to allocate 1048576 bytes for file '/opt/lean/Foo.ir'","fileName":"c.lean","kind":"[anonymous]","pos":{"column":0,"line":1},"severity":"error"}"#,
            CompileStage::Elaborate,
            CompileErrorClass::Toolchain,
        ),
        (
            r#"{"data":"failed to open file '/opt/o'brien/lean/Foo.olean': Permission denied","fileName":"c.lean","kind":"[anonymous]","pos":{"column":0,"line":1},"severity":"error"}"#,
            CompileStage::Elaborate,
            CompileErrorClass::Dependency,
        ),
        (
            r#"{"data":"failed to read file '/opt/lean/Foo'.olean', invalid header","fileName":"c.lean","kind":"[anonymous]","pos":{"column":0,"line":1},"severity":"error"}"#,
            CompileStage::Elaborate,
            CompileErrorClass::Dependency,
        ),
        (
            r#"{"data":"failed to open file '/opt/lean/data.txt': expected .olean","fileName":"c.lean","kind":"[anonymous]","pos":{"column":0,"line":1},"severity":"error"}"#,
            CompileStage::Elaborate,
            CompileErrorClass::Source,
        ),
        (
            r#"{"data":"failed to read file 'a.txt' while loading 'b.olean'","fileName":"c.lean","kind":"[anonymous]","pos":{"column":0,"line":1},"severity":"error"}"#,
            CompileStage::Elaborate,
            CompileErrorClass::Source,
        ),
        (
            r#"{"data":"failed to open file '/work/bob's/Foo.olean': No such file","fileName":"c.lean","kind":"[anonymous]","pos":{"column":0,"line":1},"severity":"error"}"#,
            CompileStage::Elaborate,
            CompileErrorClass::Dependency,
        ),
        (
            r#"{"data":"failed to allocate 1048576 bytes for file '/opt/lean/data.txt'","fileName":"c.lean","kind":"[anonymous]","pos":{"column":0,"line":1},"severity":"error"}"#,
            CompileStage::Elaborate,
            CompileErrorClass::Source,
        ),
        (
            r#"{"data":"unknown module prefix 'LCNF'","fileName":"c.lean","kind":"[anonymous]","pos":{"column":0,"line":1},"severity":"error"}"#,
            CompileStage::Elaborate,
            CompileErrorClass::Dependency,
        ),
        (
            r#"{"data":"object file '/opt/lean/Foo.olean' of module Foo does not exist","fileName":"c.lean","kind":"[anonymous]","pos":{"column":0,"line":1},"severity":"error"}"#,
            CompileStage::Elaborate,
            CompileErrorClass::Dependency,
        ),
        (
            r#"{"data":"failed to open file '/opt/lean/Foo.olean': Permission denied","fileName":"c.lean","kind":"[anonymous]","pos":{"column":0,"line":1},"severity":"error"}"#,
            CompileStage::Elaborate,
            CompileErrorClass::Dependency,
        ),
        (
            r#"{"data":"failed to open file '/opt/lean/Foo.ir': No such file or directory","fileName":"c.lean","kind":"[anonymous]","pos":{"column":0,"line":1},"severity":"error"}"#,
            CompileStage::Elaborate,
            CompileErrorClass::Dependency,
        ),
        (
            r#"{"data":"failed to stat file '/opt/lean/Foo.olean': Input/output error","fileName":"c.lean","kind":"[anonymous]","pos":{"column":0,"line":1},"severity":"error"}"#,
            CompileStage::Elaborate,
            CompileErrorClass::Dependency,
        ),
        (
            r#"{"data":"failed to read file '/opt/lean/Foo.olean': Input/output error","fileName":"c.lean","kind":"[anonymous]","pos":{"column":0,"line":1},"severity":"error"}"#,
            CompileStage::Elaborate,
            CompileErrorClass::Dependency,
        ),
        (
            r#"{"data":"failed to read file '/opt/lean/Foo.olean', invalid header","fileName":"c.lean","kind":"[anonymous]","pos":{"column":0,"line":1},"severity":"error"}"#,
            CompileStage::Elaborate,
            CompileErrorClass::Dependency,
        ),
        (
            r#"{"data":"failed to read file '/opt/lean/Foo.olean', incompatible header","fileName":"c.lean","kind":"[anonymous]","pos":{"column":0,"line":1},"severity":"error"}"#,
            CompileStage::Elaborate,
            CompileErrorClass::Dependency,
        ),
        (
            r#"{"data":"failed to read file '/opt/lean/Foo.olean.server', incompatible header","fileName":"c.lean","kind":"[anonymous]","pos":{"column":0,"line":1},"severity":"error"}"#,
            CompileStage::Elaborate,
            CompileErrorClass::Dependency,
        ),
        (
            r#"{"data":"failed to read file '/opt/lean/Foo.olean.private', invalid header","fileName":"c.lean","kind":"[anonymous]","pos":{"column":0,"line":1},"severity":"error"}"#,
            CompileStage::Elaborate,
            CompileErrorClass::Dependency,
        ),
        (
            r#"{"data":"failed to read file '/opt/lean/Foo.ir.sig', invalid header","fileName":"c.lean","kind":"[anonymous]","pos":{"column":0,"line":1},"severity":"error"}"#,
            CompileStage::Elaborate,
            CompileErrorClass::Dependency,
        ),
        (
            r#"{"data":"failed to read file '/opt/lean/Foo.ir.sig', incompatible header","fileName":"c.lean","kind":"[anonymous]","pos":{"column":0,"line":1},"severity":"error"}"#,
            CompileStage::Elaborate,
            CompileErrorClass::Dependency,
        ),
        (
            r#"{"data":"failed to read file '/opt/lean/Foo.olean'","fileName":"c.lean","kind":"[anonymous]","pos":{"column":0,"line":1},"severity":"error"}"#,
            CompileStage::Elaborate,
            CompileErrorClass::Dependency,
        ),
        (
            r#"{"data":"failed to read '/opt/lean/Foo.olean': library required for closure relocation is not loaded in this process: 'foo'","fileName":"c.lean","kind":"[anonymous]","pos":{"column":0,"line":1},"severity":"error"}"#,
            CompileStage::Elaborate,
            CompileErrorClass::Dependency,
        ),
        (
            r#"{"data":"failed to read '/opt/lean/Foo.ir': library required for closure relocation is not loaded in this process: 'foo'","fileName":"c.lean","kind":"[anonymous]","pos":{"column":0,"line":1},"severity":"error"}"#,
            CompileStage::Elaborate,
            CompileErrorClass::Dependency,
        ),
        (
            r#"{"data":"missing data file for module Foo","fileName":"c.lean","kind":"[anonymous]","pos":{"column":0,"line":1},"severity":"error"}"#,
            CompileStage::Elaborate,
            CompileErrorClass::Dependency,
        ),
        (
            r#"{"data":"missing IR data file for module Foo","fileName":"c.lean","kind":"[anonymous]","pos":{"column":0,"line":1},"severity":"error"}"#,
            CompileStage::Elaborate,
            CompileErrorClass::Dependency,
        ),
        (
            r#"{"data":"import Foo failed, environment already contains 'Bar.x' from Bar","fileName":"c.lean","kind":"[anonymous]","pos":{"column":0,"line":1},"severity":"error"}"#,
            CompileStage::Elaborate,
            CompileErrorClass::Dependency,
        ),
    ];
    for (json_line, exp_stage, exp_class) in counterexamples {
        let (st, cls, _, ind) =
            attribute_lean_diagnostics("c.lean", "def x := 1\n", json_line, "", false, false);
        assert_eq!(
            (st, cls, ind),
            (exp_stage, exp_class, false),
            "misclassified: {json_line}"
        );
    }

    // Even if `.olean` exists (e.g. written by `#eval`), an error JSON line stays Elaborate/Source.
    let (st_olean_err, cls_olean_err, _, ind_olean_err) =
        attribute_lean_diagnostics("bad.lean", utf8_crlf, ndjson_type, "", true, false);
    assert_eq!(st_olean_err, CompileStage::Elaborate);
    assert_eq!(cls_olean_err, CompileErrorClass::Source);
    assert!(!ind_olean_err);

    // Truncated stdout that dropped error JSON lines never blames Toolchain or EmitC,
    // regardless of whether `.olean` exists, and marks attribution_indeterminate = true.
    for has_olean in [false, true] {
        let (st_trunc, cls_trunc, diags_trunc, ind_trunc) = attribute_lean_diagnostics(
            "bad.lean",
            utf8_crlf,
            "truncated partial json",
            "",
            has_olean,
            true,
        );
        assert_eq!(st_trunc, CompileStage::Elaborate);
        assert_eq!(cls_trunc, CompileErrorClass::Source);
        assert!(ind_trunc, "has_olean={has_olean} must mark indeterminate");
        assert!(diags_trunc[0].message.contains("truncated"));
    }

    // 2. LowerIr / Source on noncomputable definition (named kind) and plain IR check error (anonymous kind).
    let noncomp_src =
        "noncomputable def nc : Nat := Classical.choice ⟨0⟩\ndef main : IO Unit := IO.println nc\n";
    let ndjson_nc = r#"{"caption":"","data":"failed to compile definition, consider marking it as 'noncomputable' because it depends on 'nc', which is 'noncomputable'","endPos":{"column":8,"line":2},"fileName":"nc.lean","isSilent":false,"keepFullRange":false,"kind":"lean.dependsOnNoncomputable._namedError","pos":{"column":4,"line":2},"severity":"error"}"#;
    let (stage_nc, class_nc, diags_nc, ind_nc) =
        attribute_lean_diagnostics("nc.lean", noncomp_src, ndjson_nc, "", false, false);
    assert_eq!(stage_nc, CompileStage::LowerIr);
    assert_eq!(class_nc, CompileErrorClass::Source);
    assert!(!ind_nc);
    let range_nc = diags_nc[0].byte_range.expect("nc byte range");
    assert_eq!(&noncomp_src[range_nc.start..range_nc.end], "main");

    let ndjson_ir_anon = r#"{"caption":"","data":"failed to compile definition, compiler IR check failed","endPos":{"column":8,"line":2},"fileName":"nc.lean","isSilent":false,"keepFullRange":false,"kind":"[anonymous]","pos":{"column":4,"line":2},"severity":"error"}"#;
    let (stage_ir, class_ir, diags_ir, ind_ir) =
        attribute_lean_diagnostics("nc.lean", noncomp_src, ndjson_ir_anon, "", false, false);
    assert_eq!(stage_ir, CompileStage::LowerIr);
    assert_eq!(class_ir, CompileErrorClass::Source);
    assert!(!ind_ir);
    assert_eq!(diags_ir[0].kind, None);

    // 3. Elaborate / Dependency on missing import (both JSON and plain stderr fallback).
    let ndjson_dep = r#"{"caption":"","data":"unknown module prefix 'MissingMod'\n\nNo directory 'MissingMod' or file 'MissingMod.olean'","endPos":null,"fileName":"dep.lean","isSilent":false,"keepFullRange":false,"kind":"[anonymous]","pos":{"column":0,"line":1},"severity":"error"}"#;
    let (stage_dep, class_dep, _, ind_dep) = attribute_lean_diagnostics(
        "dep.lean",
        "import MissingMod\n",
        ndjson_dep,
        "",
        false,
        false,
    );
    assert_eq!(stage_dep, CompileStage::Elaborate);
    assert_eq!(class_dep, CompileErrorClass::Dependency);
    assert!(!ind_dep);

    // 4. EmitC: unexpected failure -> Toolchain; known user-declaration error -> Source.
    for tc_emit_err in ["invalid jump", "write failed: disk full"] {
        let (stage_emit, class_emit, _, ind_emit) = attribute_lean_diagnostics(
            "ok.lean",
            "def main : IO Unit := pure ()\n",
            "",
            tc_emit_err,
            true,
            false,
        );
        assert_eq!(
            (stage_emit, class_emit, ind_emit),
            (CompileStage::EmitC, CompileErrorClass::Toolchain, false),
            "EmitC toolchain error '{tc_emit_err}' must classify as EmitC/Toolchain"
        );
    }

    for user_emit_err in [
        "Expected Lean function declaration as `main`",
        "invalid main function, incorrect arity when generating code",
        "invalid export name 'bad'",
        "failed to emit extern application 'foo'",
    ] {
        let (st, cls, _, ind) = attribute_lean_diagnostics(
            "ok.lean",
            "opaque main : IO Unit\n",
            "",
            user_emit_err,
            true,
            false,
        );
        assert_eq!(
            (st, cls, ind),
            (CompileStage::EmitC, CompileErrorClass::Source, false),
            "EmitC user error '{user_emit_err}' must classify as EmitC/Source"
        );
    }

    // 5. CCompile: ExternC (error & fatal error) vs Toolchain (generated .c, headers, clang).
    let (cc_ext_class, cc_ext_diags) = attribute_c_compile_error(
        "Mod.c",
        "native/helper.c:12:5: error: use of undeclared identifier 'x'\n",
    );
    assert_eq!(cc_ext_class, CompileErrorClass::ExternC);
    assert_eq!(cc_ext_diags[0].file.as_deref(), Some("native/helper.c"));
    assert_eq!(cc_ext_diags[0].line, Some(12));
    assert_eq!(cc_ext_diags[0].column, Some(4));

    let (cc_fatal_class, cc_fatal_diags) = attribute_c_compile_error(
        "Mod.c",
        "native/h.c:1:10: fatal error: 'foo.h' file not found\n",
    );
    assert_eq!(cc_fatal_class, CompileErrorClass::ExternC);
    assert_eq!(cc_fatal_diags[0].file.as_deref(), Some("native/h.c"));
    assert_eq!(cc_fatal_diags[0].line, Some(1));
    assert_eq!(cc_fatal_diags[0].column, Some(9));

    for tc_c_err in [
        "Mod.c:44:9: error: expected ';' after expression\n",
        "include/lean/lean.h:12:3: error: bad macro\n",
        "include/clang/stddef.h:4:1: fatal error: missing header\n",
        "clang: error: unsupported option '-funknown'\n",
    ] {
        let (cls, _) = attribute_c_compile_error("Mod.c", tc_c_err);
        assert_eq!(
            cls,
            CompileErrorClass::Toolchain,
            "expected Toolchain for C stderr: {tc_c_err}"
        );
    }

    // 6. Link / Link with @[extern "..."] reverse lookup across CRLF + UTF-8, skipping comments & strings.
    let ext_src = "-- κρίνω extern\r\n@[extern \"krino_missing_sym\"]\r\nopaque callMissing : Unit → IO Unit\r\n";
    let lld_err = "ld.lld: error: undefined symbol: krino_missing_sym\n>>> referenced by Ext.c\n>>>               Ext.o:(_init_l_main___closed__0)\nclang: error: linker command failed with exit code 1\n";
    let (link_class, link_diags) = attribute_link_error("ext.lean", ext_src, lld_err);
    assert_eq!(link_class, CompileErrorClass::Link);
    assert_eq!(link_diags.len(), 1);
    assert_eq!(link_diags[0].symbol.as_deref(), Some("krino_missing_sym"));
    assert_eq!(link_diags[0].line, Some(2));
    assert_eq!(link_diags[0].column, Some(0));
    let expected_start = ext_src.find("@[extern").expect("attr start");
    let expected_end = expected_start + "@[extern \"krino_missing_sym\"]".len();
    assert_eq!(
        link_diags[0].byte_range,
        Some(Utf8ByteRange {
            start: expected_start,
            end: expected_end,
        })
    );

    let commented_src = concat!(
        "-- @[extern \"krino_c_sym\"]\n",
        "/- outer /- @[extern \"krino_c_sym\"] -/ -/\n",
        "def s := \"@[extern \\\"krino_c_sym\\\"]\"\n",
        "@[extern \"krino_c_sym\"]\n",
        "opaque realSym : Unit → IO Unit\n",
    );
    let (c_cls, c_diags) = attribute_link_error(
        "c.lean",
        commented_src,
        "ld.lld: error: undefined symbol: krino_c_sym\n",
    );
    assert_eq!(c_cls, CompileErrorClass::Link);
    assert_eq!(c_diags[0].line, Some(4));
    let cr = c_diags[0].byte_range.expect("real extern range");
    assert_eq!(
        &commented_src[cr.start..cr.end],
        "@[extern \"krino_c_sym\"]"
    );

    let tricky_src = concat!(
        "def q := '\"'\n",
        "def raw1 := r\"a\\\"\n",
        "def raw2 := r#\"a\"b@[extern \"krino_c_sym\"]\"#\n",
        "def ident' := 1\n",
        "@[extern \"krino_c_sym\"]\n",
        "opaque trickySym : Unit → IO Unit\n",
    );
    let (t_cls, t_diags) = attribute_link_error(
        "tricky.lean",
        tricky_src,
        "ld.lld: error: undefined symbol: krino_c_sym\n",
    );
    assert_eq!(t_cls, CompileErrorClass::Link);
    assert_eq!(t_diags[0].line, Some(5));
    let tr = t_diags[0].byte_range.expect("tricky extern range");
    assert_eq!(&tricky_src[tr.start..tr.end], "@[extern \"krino_c_sym\"]");

    for (label, prefix_line) in [
        ("greek_prime", "def u1 := f α' '\"'\n"),
        ("subscript_prime", "def u2 := x₁' '\"'\n"),
        ("angle_char_lit", "def u3 := ⟨'\"', x⟩\n"),
        ("lambda_char_lit", "def u4 := λ'\"'\n"),
        ("arrow_char_lit", "def u5 := ←'\"'\n"),
        ("digit_char_lit", "def u6 := f 1'\"'\n"),
        ("bang_char_lit", "def u7 := !'\"'\n"),
        ("adjacent_char_lits", "def u8 := 'a''\"'\n"),
        (
            "ident_ending_in_r_before_string",
            "def u9 := foo_r\"a\\\"@[extern \\\"krino_u_sym\\\"]\"\n",
        ),
        ("escaped_ident_char_lit", "def u10 := «f»'\"'\n"),
    ] {
        let u_src =
            format!("{prefix_line}@[extern \"krino_u_sym\"]\nopaque uSym : Unit → IO Unit\n");
        let (u_cls, u_diags) = attribute_link_error(
            "unicode.lean",
            &u_src,
            "ld.lld: error: undefined symbol: krino_u_sym\n",
        );
        assert_eq!(u_cls, CompileErrorClass::Link, "{label}");
        assert_eq!(u_diags[0].line, Some(2), "{label}");
        let ur = u_diags[0].byte_range.expect("unicode extern range");
        assert_eq!(
            &u_src[ur.start..ur.end],
            "@[extern \"krino_u_sym\"]",
            "{label}"
        );
    }

    // 7. Non-error warning and information diagnostics retained separately from errors.
    let warn_src = "theorem unproved : True := sorry\n#check Nat\n";
    let ndjson_non_err = concat!(
        r#"{"caption":"","data":"declaration uses 'sorry'","endPos":{"column":16,"line":1},"fileName":"warn.lean","isSilent":false,"keepFullRange":false,"kind":"lean.sorry","pos":{"column":8,"line":1},"severity":"warning"}"#,
        "\n",
        r#"{"caption":"","data":"Nat : Type","endPos":{"column":10,"line":2},"fileName":"warn.lean","isSilent":false,"keepFullRange":false,"kind":"[anonymous]","pos":{"column":0,"line":2},"severity":"information"}"#,
        "\n",
        r#"{"caption":"","data":"skipped error line","endPos":null,"fileName":"warn.lean","isSilent":false,"keepFullRange":false,"kind":"[anonymous]","pos":{"column":0,"line":1},"severity":"error"}"#,
    );
    let non_err = collect_lean_non_error_diagnostics("warn.lean", warn_src, ndjson_non_err);
    assert_eq!(non_err.len(), 2);
    assert_eq!(non_err[0].severity, CompileSeverity::Warning);
    assert_eq!(non_err[0].kind.as_deref(), Some("lean.sorry"));
    assert_eq!(non_err[0].message, "declaration uses 'sorry'");
    let wr = non_err[0].byte_range.expect("warning byte range");
    assert_eq!(&warn_src[wr.start..wr.end], "unproved");
    assert_eq!(non_err[1].severity, CompileSeverity::Info);
    assert_eq!(non_err[1].kind, None);
    assert_eq!(non_err[1].message, "Nat : Type");
}

#[test]
fn corpus_build_manifest_matches_all_lean_samples() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../corpus/build");
    let manifest =
        fs::read_to_string(dir.join("corpus.toml")).expect("read corpus/build/corpus.toml");

    let mut listed = BTreeSet::new();
    let mut current_name: Option<String> = None;
    let mut current_exit: Option<i32> = None;
    let mut current_for = false;

    let flush = |name: &mut Option<String>,
                 exit: &mut Option<i32>,
                 has_for: &mut bool,
                 listed: &mut BTreeSet<String>| {
        if let Some(n) = name.take() {
            let code = exit
                .take()
                .unwrap_or_else(|| panic!("case '{n}' missing exit"));
            assert!(
                !(129..=192).contains(&code),
                "case '{n}' exit {code} overlaps POSIX signal range 129..=192"
            );
            assert!(*has_for, "case '{n}' missing non-empty `for`");
            *has_for = false;
            assert!(listed.insert(n.clone()), "duplicate case '{n}'");
            assert!(
                dir.join(format!("{n}.lean")).is_file(),
                "missing corpus/build/{n}.lean"
            );
        }
    };

    for raw in manifest.lines() {
        let line = raw.trim();
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        if line == "[[case]]" {
            flush(
                &mut current_name,
                &mut current_exit,
                &mut current_for,
                &mut listed,
            );
        } else if let Some(rest) = line.strip_prefix("name = ") {
            current_name = Some(rest.trim_matches('"').to_owned());
        } else if let Some(rest) = line.strip_prefix("exit = ") {
            current_exit = Some(rest.parse::<i32>().expect("integer exit"));
        } else if let Some(rest) = line.strip_prefix("for = ") {
            let desc = rest.trim_matches('"').trim();
            current_for = !desc.is_empty();
        }
    }
    flush(
        &mut current_name,
        &mut current_exit,
        &mut current_for,
        &mut listed,
    );

    let mut on_disk = BTreeSet::new();
    for entry in fs::read_dir(&dir).expect("read corpus/build") {
        let path = entry.expect("entry").path();
        if path.extension().and_then(|e| e.to_str()) == Some("lean") {
            let stem = path
                .file_stem()
                .and_then(|s| s.to_str())
                .expect("utf-8 stem")
                .to_owned();
            on_disk.insert(stem);
        }
    }

    assert_eq!(listed.len(), 6, "expected 6 frozen build samples");
    assert_eq!(listed, on_disk, "corpus.toml cases must match *.lean files");
}

#[test]
fn needs_exec_right_prestart_short_circuits_with_zero_launches() {
    let clock = ManualClock::new(0);
    let backend = ControllableBackend::new();
    let mut layer = JobLayer::new(backend, clock);
    let session = layer.open_session().expect("session");

    let req_blocked = CompileRequest::new(
        "plugin.lean",
        b"def main : IO Unit := pure ()\n".to_vec(),
        JobBudget::new(1, 500),
        "out_plugin",
    )
    .with_requires_plugin_exec(true)
    .with_exec_right(ExecRight::None);

    let outcome = check_prestart_exec_right(&mut layer, session, &req_blocked).expect("preflight");
    assert_eq!(
        outcome,
        Some(CompileOutcome::NeedsExecRight { stages: Vec::new() })
    );
    assert!(
        layer.backend().submitted().is_empty(),
        "pre-start NeedsExecRight must launch zero backend jobs"
    );

    let req_granted = req_blocked.with_exec_right(ExecRight::Workspace);
    assert!(
        matches!(
            validate_compile_request(&req_granted),
            Err(BuildError::InvalidRequest(ref m)) if m.contains("plugin compilation is not supported yet")
        ),
        "granted workspace plugin request must be rejected as unsupported"
    );
    assert!(matches!(
        check_prestart_exec_right(&mut layer, session, &req_granted),
        Err(BuildError::InvalidRequest(_))
    ));

    let req_non_utf8 = CompileRequest::new(
        "plain.lean",
        vec![0xff, 0xfe, b'\n'],
        JobBudget::new(1, 500),
        "out_bad_utf8",
    );
    assert!(matches!(
        validate_compile_request(&req_non_utf8),
        Err(BuildError::InvalidRequest(ref m)) if m.contains("UTF-8")
    ));

    let req_plain = CompileRequest::new(
        "plain.lean",
        b"def main : IO Unit := pure ()\n".to_vec(),
        JobBudget::new(1, 500),
        "out_plain",
    );
    assert_eq!(
        check_prestart_exec_right(&mut layer, session, &req_plain).expect("plain"),
        None
    );
    assert!(layer.backend().submitted().is_empty());

    // Invalid source paths fail request validation before any job submission.
    assert_eq!(
        validate_compile_source_path("fib_args.lean").expect("valid stem"),
        "fib_args"
    );
    assert_eq!(
        validate_compile_source_path("sub/mod.lean").expect("nested stem"),
        "sub_mod"
    );
    for bad_path in [
        "--plugin=plugin/x.so",
        "-o",
        "sub/-x.lean",
        "M.c",
        ".lean",
        "sub/.lean",
        "a//b.lean",
        "a/./b.lean",
        "./a.lean",
    ] {
        assert!(
            matches!(
                validate_compile_source_path(bad_path),
                Err(BuildError::InvalidRequest(_))
            ),
            "path '{bad_path}' must be rejected"
        );
        let bad_req = CompileRequest::new(
            bad_path,
            b"def main : IO Unit := pure ()\n".to_vec(),
            JobBudget::new(1, 500),
            "out_bad",
        );
        assert!(
            matches!(
                validate_compile_request(&bad_req),
                Err(BuildError::InvalidRequest(_))
            ),
            "request with path '{bad_path}' must fail validation"
        );
        assert!(
            matches!(
                check_prestart_exec_right(&mut layer, session, &bad_req),
                Err(BuildError::InvalidRequest(_))
            ),
            "preflight with path '{bad_path}' must fail with InvalidRequest"
        );
    }
    assert!(
        layer.backend().submitted().is_empty(),
        "invalid source paths must never submit any job"
    );
}

#[test]
fn pinned_toolchain_loads_config_h_and_rejects_symlinks() {
    let mut dir = HandoffDir::new("mock-toolchain").expect("handoff dir");
    let bin_dir = dir.path().join("bin");
    let inc_dir = dir.path().join("include").join("lean");
    fs::create_dir_all(&bin_dir).expect("mkdir bin");
    fs::create_dir_all(&inc_dir).expect("mkdir include");

    for prog in ["lean", "leanc", "clang", "ld.lld"] {
        fs::write(bin_dir.join(prog), format!("mock-{prog}\n")).expect("write prog");
    }
    let config_h_text = "#pragma once\n#define LEAN_MIMALLOC\n#define LEAN_IS_STAGE0 0\n";
    fs::write(inc_dir.join("config.h"), config_h_text).expect("write config.h");
    let config_h_sha = sha256_hex(config_h_text.as_bytes());

    let expected = ProgramDigests {
        lean: sha256_hex(b"mock-lean\n"),
        leanc: sha256_hex(b"mock-leanc\n"),
        clang: sha256_hex(b"mock-clang\n"),
        ld_lld: sha256_hex(b"mock-ld.lld\n"),
    };

    let githash = "a".repeat(40);
    let tc = PinnedToolchain::load(
        dir.path(),
        "4.37.1",
        &githash,
        vec!["0001.patch".to_owned()],
        hex64('a'),
        &expected,
        &config_h_sha,
    )
    .expect("load mock toolchain");
    assert_eq!(tc.dir(), dir.path());
    assert_eq!(tc.version(), "4.37.1");
    assert_eq!(tc.githash(), githash);
    assert_eq!(tc.patchset(), ["0001.patch"]);
    assert_eq!(tc.package_sha256(), hex64('a'));
    assert_eq!(tc.config_h_sha256(), config_h_sha);
    assert_eq!(tc.programs(), &expected);
    assert_eq!(
        tc.runtime_config().get("LEAN_MIMALLOC").map(String::as_str),
        Some("1")
    );
    assert_eq!(
        tc.runtime_config()
            .get("LEAN_IS_STAGE0")
            .map(String::as_str),
        Some("0")
    );

    // Invalid version, githash, or config.h expected digest / mismatch must be rejected.
    for bad_ver in ["", "4.37", "4.37.1-rc1", "4.37.x", "4.37.1.0"] {
        assert!(
            matches!(
                PinnedToolchain::load(
                    dir.path(),
                    bad_ver,
                    &githash,
                    vec![],
                    hex64('a'),
                    &expected,
                    &config_h_sha
                ),
                Err(BuildError::Toolchain(_))
            ),
            "invalid version '{bad_ver}' must be refused"
        );
    }
    for bad_git in ["abc", &"A".repeat(40), &"g".repeat(40), &"0".repeat(39)] {
        assert!(
            matches!(
                PinnedToolchain::load(
                    dir.path(),
                    "4.37.1",
                    bad_git,
                    vec![],
                    hex64('a'),
                    &expected,
                    &config_h_sha
                ),
                Err(BuildError::Toolchain(_))
            ),
            "invalid githash '{bad_git}' must be refused"
        );
    }
    for bad_cfg_sha in ["not-hex", &hex64('0')] {
        assert!(
            matches!(
                PinnedToolchain::load(
                    dir.path(),
                    "4.37.1",
                    &githash,
                    vec![],
                    hex64('a'),
                    &expected,
                    bad_cfg_sha
                ),
                Err(BuildError::Toolchain(_))
            ),
            "bad config.h digest '{bad_cfg_sha}' must be refused"
        );
    }

    // Tampering with any of the 4 expected program digests must fail loudly.
    type DigestTamper = (&'static str, fn(&mut ProgramDigests));
    let tampers: &[DigestTamper] = &[
        ("lean", |p| p.lean = hex64('0')),
        ("leanc", |p| p.leanc = hex64('0')),
        ("clang", |p| p.clang = hex64('0')),
        ("ld.lld", |p| p.ld_lld = hex64('0')),
        ("malformed_hex", |p| p.lean = "not-a-digest".to_owned()),
    ];
    for (label, tamper) in tampers {
        let mut wrong = expected.clone();
        tamper(&mut wrong);
        assert!(
            matches!(
                PinnedToolchain::load(
                    dir.path(),
                    "4.37.1",
                    &githash,
                    vec![],
                    hex64('a'),
                    &wrong,
                    &config_h_sha
                ),
                Err(BuildError::Toolchain(_))
            ),
            "tampered {label} digest must be refused"
        );
    }

    #[cfg(unix)]
    {
        use std::ffi::OsString;
        use std::os::unix::ffi::OsStringExt;
        use std::path::PathBuf;

        let non_utf8_dir = PathBuf::from(OsString::from_vec(vec![b't', b'c', 0xff]));
        let err = PinnedToolchain::load(
            non_utf8_dir,
            "4.37.1",
            &githash,
            vec![],
            hex64('a'),
            &expected,
            &config_h_sha,
        )
        .expect_err("non-UTF-8 toolchain dir must be rejected");
        assert!(
            matches!(err, BuildError::Toolchain(ref msg) if msg.contains("UTF-8")),
            "expected UTF-8 toolchain error, got {err:?}"
        );

        // Symlinked config.h and missing config.h must both be rejected.
        let real_cfg = dir.path().join("real-config.h");
        fs::write(&real_cfg, config_h_text).expect("write real config.h");
        fs::remove_file(inc_dir.join("config.h")).expect("rm config.h");
        assert!(matches!(
            PinnedToolchain::load(
                dir.path(),
                "4.37.1",
                &githash,
                vec![],
                hex64('a'),
                &expected,
                &config_h_sha
            ),
            Err(BuildError::Toolchain(_))
        ));
        std::os::unix::fs::symlink(&real_cfg, inc_dir.join("config.h")).expect("symlink config.h");
        assert!(matches!(
            PinnedToolchain::load(
                dir.path(),
                "4.37.1",
                &githash,
                vec![],
                hex64('a'),
                &expected,
                &config_h_sha
            ),
            Err(BuildError::Toolchain(_))
        ));
        fs::remove_file(inc_dir.join("config.h")).expect("rm symlink config.h");
        fs::write(inc_dir.join("config.h"), config_h_text).expect("restore config.h");

        let real = dir.path().join("real-lean");
        fs::write(&real, b"mock-lean\n").expect("write real");
        fs::remove_file(bin_dir.join("lean")).expect("rm lean");
        std::os::unix::fs::symlink(&real, bin_dir.join("lean")).expect("symlink lean");
        let err = PinnedToolchain::load(
            dir.path(),
            "4.37.1",
            &githash,
            vec![],
            hex64('a'),
            &expected,
            &config_h_sha,
        )
        .expect_err("symlinked bin/lean must fail");
        assert!(matches!(err, BuildError::Toolchain(_)));
    }

    dir.cleanup().expect("cleanup");
}
