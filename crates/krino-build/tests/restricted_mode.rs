//! Portable tests for restricted-mode entry inventory parity (JSON vs.
//! Markdown), workspace symbol verification for `enforced_by`, `LfToRawByteMap`
//! CRLF/UTF-8 raw byte-range mapping, compile/plugin restricted-mode admission
//! refusal, and `CheckRoleConfig` allowance without execution rights.

#![forbid(unsafe_code)]

use std::collections::BTreeSet;
use std::fs;
use std::path::{Path, PathBuf};

use krino_build::{
    BuildError, CompileOutcome, CompileRequest, DISALLOWED_EVAL_KINDS, ExecRightBlockStatus,
    LfToRawByteMap, RESTRICTED_ENTRIES_SCHEMA, RestrictedDisposition, RestrictedEntryCategory,
    SKIPPED_QUOTATION_KINDS, Utf8ByteRange, check_prestart_exec_right,
    load_embedded_restricted_entries, parse_restricted_entries_json,
    parse_restricted_entries_markdown_table, verify_inventory_matches_markdown,
};
use krino_job::{
    CheckRoleConfig, ControllableBackend, ExecRight, JobBudget, JobLayer, ManualClock,
    RawRoleDeclaration, RoleDeclarationError, WorkerRoleConfig, validate_role_declaration,
};

fn collect_rust_sources(dir: &Path, out: &mut Vec<String>) {
    let entries = fs::read_dir(dir).unwrap_or_else(|e| panic!("read_dir {}: {e}", dir.display()));
    for entry in entries {
        let path = entry.expect("dir entry").path();
        if path.is_dir() {
            collect_rust_sources(&path, out);
        } else if path.extension().and_then(|e| e.to_str()) == Some("rs") {
            let text = fs::read_to_string(&path)
                .unwrap_or_else(|e| panic!("read {}: {e}", path.display()));
            out.push(text);
        }
    }
}

fn extract_backtick_spans(text: &str) -> Vec<&str> {
    let mut spans = Vec::new();
    let mut rest = text;
    while let Some((_, after_open)) = rest.split_once('`') {
        if let Some((inside, after_close)) = after_open.split_once('`') {
            if !inside.is_empty() {
                spans.push(inside);
            }
            rest = after_close;
        } else {
            break;
        }
    }
    spans
}

fn has_rust_definition(sources: &[String], ident: &str) -> bool {
    let patterns = [
        format!("fn {ident}("),
        format!("fn {ident}<"),
        format!("struct {ident}"),
        format!("enum {ident}"),
        format!("const {ident}:"),
        format!("trait {ident}"),
    ];
    sources
        .iter()
        .any(|src| patterns.iter().any(|pat| src.contains(pat)))
}

#[test]
fn restricted_entries_json_matches_markdown_and_workspace_symbols() {
    let manifest_dir = Path::new(env!("CARGO_MANIFEST_DIR"));
    let json_path = manifest_dir.join("data/restricted-entries.json");
    let md_path = manifest_dir.join("../../docs/features/build/restricted-mode.md");

    let json_text = fs::read_to_string(&json_path).expect("read restricted-entries.json");
    let md_text = fs::read_to_string(&md_path).expect("read restricted-mode.md");

    let embedded = load_embedded_restricted_entries().expect("load embedded inventory");
    let parsed = parse_restricted_entries_json(&json_text).expect("parse JSON file");
    assert_eq!(embedded, parsed);
    assert_eq!(parsed.schema, RESTRICTED_ENTRIES_SCHEMA);

    verify_inventory_matches_markdown(&parsed, &md_text)
        .expect("JSON and Markdown inventory tables must match 1-to-1");
    let md_rows = parse_restricted_entries_markdown_table(&md_text).expect("parse markdown table");
    assert_eq!(md_rows, parsed.entries);

    // Negative check: mutating a Markdown cell causes parity verification to fail.
    let broken_md = md_text.replace(
        "Compiled native ELF executable launched via RunMode::NativeCompiled",
        "Mutated description",
    );
    assert!(matches!(
        verify_inventory_matches_markdown(&parsed, &broken_md),
        Err(BuildError::InvalidRequest(_))
    ));

    // Verify all 16 required entry IDs exist with zero duplicates.
    let required_ids = [
        "run_native",
        "run_interpreted",
        "native_compile",
        "plugins_cli_flag",
        "plugins_load_dynlib",
        "plugins_precompile_modules",
        "lake_scripts",
        "check_job",
        "elab_run_tac",
        "elab_by_elab",
        "elab_include_str",
        "elab_native_decide",
        "elab_bv_decide",
        "elab_initialize",
        "elab_builtin_initialize",
        "elab_user_tactics_macros",
    ];
    let seen: BTreeSet<&str> = parsed.entries.iter().map(|e| e.id.as_str()).collect();
    assert_eq!(
        seen.len(),
        parsed.entries.len(),
        "duplicate entry IDs in restricted-entries.json"
    );
    for id in required_ids {
        assert!(seen.contains(id), "missing required entry ID '{id}'");
    }
    assert_eq!(parsed.entries.len(), required_ids.len());

    let closed = parsed
        .entries
        .iter()
        .filter(|e| e.category == RestrictedEntryCategory::ClosedEntry)
        .count();
    let allowed = parsed
        .entries
        .iter()
        .filter(|e| e.category == RestrictedEntryCategory::AllowedEntry)
        .count();
    let unclosable = parsed
        .entries
        .iter()
        .filter(|e| e.category == RestrictedEntryCategory::UnclosableElaboration)
        .count();
    assert_eq!((closed, allowed, unclosable), (7, 1, 8));

    // Verify category <-> disposition consistency and include_str citation.
    for entry in &parsed.entries {
        assert!(!entry.enforced_by.trim().is_empty());
        match entry.category {
            RestrictedEntryCategory::ClosedEntry => {
                assert_eq!(
                    entry.restricted_mode_disposition,
                    RestrictedDisposition::Refused
                );
            }
            RestrictedEntryCategory::AllowedEntry => {
                assert_eq!(
                    entry.restricted_mode_disposition,
                    RestrictedDisposition::Allowed
                );
            }
            RestrictedEntryCategory::UnclosableElaboration => {
                assert_eq!(
                    entry.restricted_mode_disposition,
                    RestrictedDisposition::UnclosableDeclared
                );
                assert_eq!(
                    entry.blocked_by_revoking_exec_right,
                    ExecRightBlockStatus::No
                );
            }
        }
    }
    let include_str = parsed
        .entries
        .iter()
        .find(|e| e.id == "elab_include_str")
        .expect("elab_include_str");
    assert!(
        include_str
            .executes
            .contains("src/Lean/Elab/BuiltinTerm.lean:432,437-446"),
        "include_str entry must cite Lean 4.37.1 BuiltinTerm.lean lines"
    );

    // Verify every unimplemented entry explicitly states it is not exposed yet.
    for planned_id in [
        "plugins_load_dynlib",
        "plugins_precompile_modules",
        "lake_scripts",
    ] {
        let entry = parsed
            .entries
            .iter()
            .find(|e| e.id == planned_id)
            .expect(planned_id);
        assert_eq!(
            entry.enforced_by,
            "not exposed in krino yet (specification / planned entry only)"
        );
    }

    // Scan workspace Rust sources and verify every backticked identifier cited in `enforced_by`.
    let mut sources = Vec::new();
    collect_rust_sources(&manifest_dir.join("src"), &mut sources);
    collect_rust_sources(&manifest_dir.join("tests"), &mut sources);
    collect_rust_sources(&manifest_dir.join("../krino-job/src"), &mut sources);

    let mut checked_symbols = 0usize;
    for entry in &parsed.entries {
        for token in extract_backtick_spans(&entry.enforced_by) {
            for part in token.split("::") {
                assert!(
                    has_rust_definition(&sources, part),
                    "entry '{}' cites `{token}` in enforced_by, but definition for '{part}' was not found in workspace Rust sources",
                    entry.id
                );
                checked_symbols += 1;
            }
        }
    }
    assert!(
        checked_symbols >= 10,
        "expected at least 10 verified symbol references in enforced_by, got {checked_symbols}"
    );

    // Verify syntax-kind constant tables.
    assert_eq!(SKIPPED_QUOTATION_KINDS.len(), 6);
    assert_eq!(DISALLOWED_EVAL_KINDS.len(), 7);
    assert_eq!(
        SKIPPED_QUOTATION_KINDS
            .iter()
            .collect::<BTreeSet<_>>()
            .len(),
        6
    );
    assert_eq!(
        DISALLOWED_EVAL_KINDS.iter().collect::<BTreeSet<_>>().len(),
        7
    );
}

#[test]
fn lf_to_raw_byte_map_handles_lf_crlf_mixed_lone_cr_utf8_and_bounds() {
    // 1. Empty input.
    let empty = LfToRawByteMap::from_raw_bytes(b"").expect("empty");
    assert_eq!(empty.lf_len(), 0);
    assert_eq!(empty.raw_len(), 0);
    assert_eq!(empty.map_offset(0).expect("eof"), 0);
    assert_eq!(
        empty.map_range(0, 0).expect("empty range"),
        Utf8ByteRange { start: 0, end: 0 }
    );
    assert!(empty.map_offset(1).is_err());

    // 2. LF-only input: identity map.
    let lf_src = b"def a := 1\n#eval a\n";
    let lf_map = LfToRawByteMap::from_raw_bytes(lf_src).expect("lf");
    assert_eq!(lf_map.lf_len(), lf_src.len());
    assert_eq!(lf_map.raw_len(), lf_src.len());
    let r = lf_map.map_range(11, 18).expect("range");
    assert_eq!(&lf_src[r.start..r.end], b"#eval a");
    assert_eq!(lf_map.map_offset(lf_src.len()).expect("eof"), lf_src.len());
    assert!(lf_map.map_offset(lf_src.len() + 1).is_err());

    // 3. CRLF + multi-byte UTF-8 (2-byte Greek, 3-byte symbols, 4-byte math symbol).
    let raw_str =
        "-- α✓∀\u{1D54A}\r\ndef before := 1\r\n#eval 1 + 1\r\ndef after := before + 1\r\n";
    let raw = raw_str.as_bytes();
    let lf_norm = raw_str.replace("\r\n", "\n");
    let map = LfToRawByteMap::from_raw_bytes(raw).expect("crlf utf8");
    assert_eq!(map.lf_len(), lf_norm.len());
    assert_eq!(map.raw_len(), raw.len());

    let lf_eval_start = lf_norm.find("#eval 1 + 1").expect("find eval");
    let lf_eval_end = lf_eval_start + "#eval 1 + 1".len();
    let eval_range = map
        .map_range(lf_eval_start, lf_eval_end)
        .expect("eval range");
    assert_eq!(&raw[eval_range.start..eval_range.end], b"#eval 1 + 1");

    let lf_after_start = lf_norm.find("def after").expect("find after");
    let lf_after_end = lf_after_start + "def after := before + 1".len();
    let after_range = map
        .map_range(lf_after_start, lf_after_end)
        .expect("after range");
    assert_eq!(
        &raw[after_range.start..after_range.end],
        b"def after := before + 1"
    );

    // Mid-character UTF-8 offset inside 'α' (bytes 3..5) must be rejected.
    assert!(map.map_offset(4).is_err());
    assert!(map.map_range(4, lf_eval_end).is_err());
    // Reversed range must be rejected.
    assert!(map.map_range(lf_eval_end, lf_eval_start).is_err());
    // Out-of-bounds offset must be rejected.
    assert!(map.map_offset(lf_norm.len() + 1).is_err());

    // 4. Mixed CRLF/LF and lone CR (including "\r\r\n").
    let mixed_str = "a\r\nb\nc\rd\r\r\ne";
    let mixed = mixed_str.as_bytes();
    let mixed_lf = mixed_str.replace("\r\n", "\n");
    let mixed_map = LfToRawByteMap::from_raw_bytes(mixed).expect("mixed");
    assert_eq!(mixed_map.lf_len(), mixed_lf.len());
    assert_eq!(mixed_map.raw_len(), mixed.len());
    for needle in ["a", "b", "c", "d", "e"] {
        let s = mixed_lf.find(needle).expect(needle);
        let mapped = mixed_map.map_range(s, s + needle.len()).expect(needle);
        assert_eq!(&mixed[mapped.start..mapped.end], needle.as_bytes());
    }
    // Lone CR between 'c' and 'd' stays 1 byte.
    let lf_c = mixed_lf.find("c\rd").expect("c\\rd");
    let raw_cd = mixed_map.map_range(lf_c, lf_c + 3).expect("c\\rd");
    assert_eq!(&mixed[raw_cd.start..raw_cd.end], b"c\rd");

    // 5. Invalid UTF-8 rejected.
    assert!(LfToRawByteMap::from_raw_bytes(&[0xFF, 0xFE]).is_err());
}

#[test]
fn restricted_mode_refuses_compile_and_plugin_requests_without_launching() {
    let mut layer = JobLayer::new(ControllableBackend::new(), ManualClock::new(0));
    let session = layer.open_session().expect("session");
    let budget = JobBudget::new(1, 500);
    let src = b"def main : IO Unit := pure ()\n".to_vec();

    // 1. Plain compile request refused when restricted_mode = true.
    let plain = CompileRequest::new("main.lean", src.clone(), budget, PathBuf::from("out_bin"))
        .with_restricted_mode(true);
    let res_plain = check_prestart_exec_right(&mut layer, session, &plain).expect("plain");
    assert!(matches!(
        res_plain,
        Some(CompileOutcome::RestrictedModeRefused { .. })
    ));

    // 2. Plugin request with ExecRight::None returns RestrictedModeRefused (before NeedsExecRight).
    let plugin_none =
        CompileRequest::new("main.lean", src.clone(), budget, PathBuf::from("out_bin"))
            .with_requires_plugin_exec(true)
            .with_exec_right(ExecRight::None)
            .with_restricted_mode(true);
    let res_none = check_prestart_exec_right(&mut layer, session, &plugin_none).expect("none");
    assert!(matches!(
        res_none,
        Some(CompileOutcome::RestrictedModeRefused { .. })
    ));

    // 3. Plugin request with ExecRight::Workspace ALSO returns RestrictedModeRefused (not InvalidRequest).
    let plugin_ws = CompileRequest::new("main.lean", src, budget, PathBuf::from("out_bin"))
        .with_requires_plugin_exec(true)
        .with_exec_right(ExecRight::Workspace)
        .with_restricted_mode(true);
    let res_ws = check_prestart_exec_right(&mut layer, session, &plugin_ws).expect("ws");
    assert!(matches!(
        res_ws,
        Some(CompileOutcome::RestrictedModeRefused { .. })
    ));

    // Zero backend jobs were ever submitted.
    assert!(layer.backend().submitted().is_empty());
}

#[test]
fn check_role_remains_allowed_without_exec_right() {
    let cfg = CheckRoleConfig::new();
    assert!(cfg.strict_clean_env());
    let role = WorkerRoleConfig::Check(cfg);
    assert_eq!(role.exec_right(), None);
    assert!(role.may_submit_conclusion());
    assert!(!role.needs_exec_right_before_start());

    let ok = validate_role_declaration(&RawRoleDeclaration {
        role: "check".to_owned(),
        exec_right: None,
        requires_exec_right: false,
        may_submit_conclusion: Some(true),
    });
    assert_eq!(ok, Ok(WorkerRoleConfig::Check(CheckRoleConfig::new())));

    let forbidden = validate_role_declaration(&RawRoleDeclaration {
        role: "check".to_owned(),
        exec_right: Some("workspace".to_owned()),
        requires_exec_right: false,
        may_submit_conclusion: Some(true),
    });
    assert_eq!(
        forbidden,
        Err(RoleDeclarationError::CheckExecRightForbidden)
    );
}
