//! Portable tests for restricted-mode entry inventory parity (JSON vs.
//! Markdown), real Rust item-definition verification for `enforced_by`,
//! `LfToRawByteMap` CRLF/UTF-8 raw byte-range mapping, strict restricted-check
//! report validation (never treating broken reports as `Clean`), compile/plugin
//! restricted-mode admission refusal, and `CheckRoleConfig` allowance without
//! execution rights.

#![forbid(unsafe_code)]

use std::collections::BTreeSet;
use std::fs;
use std::path::{Path, PathBuf};

use krino_build::{
    BuildError, CompileOutcome, CompileRequest, CompileSeverity, DISALLOWED_EVAL_KINDS,
    ExecRightBlockStatus, LfToRawByteMap, RESTRICTED_CHECK_HELPER_SOURCE,
    RESTRICTED_CHECK_REPORT_SCHEMA, RESTRICTED_ENTRIES_SCHEMA, RestrictedCheckStatus,
    RestrictedDisposition, RestrictedEntryCategory, SKIPPED_QUOTATION_KINDS, Utf8ByteRange,
    check_prestart_exec_right, load_embedded_restricted_entries,
    parse_and_validate_restricted_report, parse_restricted_check_report,
    parse_restricted_entries_json, parse_restricted_entries_markdown_table,
    read_and_parse_restricted_report, verify_inventory_matches_markdown,
};
use krino_job::{
    CheckRoleConfig, ControllableBackend, ExecRight, HandoffDir, JobBudget, JobLayer, ManualClock,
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

fn try_skip_rust_raw_string(bytes: &[u8], start: usize, out: &mut String) -> Option<usize> {
    let mut j = start + 1;
    let mut hashes = 0usize;
    while j < bytes.len() && bytes[j] == b'#' {
        hashes += 1;
        j += 1;
    }
    if j >= bytes.len() || bytes[j] != b'"' {
        return None;
    }
    j += 1;
    while j < bytes.len() {
        if bytes[j] == b'\n' {
            out.push('\n');
            j += 1;
        } else if bytes[j] == b'"' {
            let mut k = j + 1;
            let mut seen = 0usize;
            while seen < hashes && k < bytes.len() && bytes[k] == b'#' {
                seen += 1;
                k += 1;
            }
            if seen == hashes {
                out.push_str("\"\"");
                return Some(k);
            }
            j += 1;
        } else {
            j += 1;
        }
    }
    Some(bytes.len())
}

fn strip_rust_comments_and_strings(src: &str) -> String {
    let b = src.as_bytes();
    let mut out = String::with_capacity(src.len());
    let mut i = 0usize;
    while i < b.len() {
        if b[i..].starts_with(b"//") {
            i += 2;
            while i < b.len() && b[i] != b'\n' {
                i += 1;
            }
        } else if b[i..].starts_with(b"/*") {
            let mut depth = 1usize;
            i += 2;
            while i < b.len() && depth > 0 {
                if b[i..].starts_with(b"/*") {
                    depth += 1;
                    i += 2;
                } else if b[i..].starts_with(b"*/") {
                    depth -= 1;
                    i += 2;
                } else {
                    if b[i] == b'\n' {
                        out.push('\n');
                    }
                    i += 1;
                }
            }
        } else if b[i] == b'r'
            && (i == 0 || !(b[i - 1].is_ascii_alphanumeric() || b[i - 1] == b'_'))
            && let Some(next) = try_skip_rust_raw_string(b, i, &mut out)
        {
            i = next;
        } else if b[i] == b'"' {
            out.push_str("\"\"");
            i += 1;
            while i < b.len() {
                if b[i] == b'\\' {
                    i = (i + 2).min(b.len());
                } else if b[i] == b'"' {
                    i += 1;
                    break;
                } else {
                    if b[i] == b'\n' {
                        out.push('\n');
                    }
                    i += 1;
                }
            }
        } else if b[i] == b'\'' {
            // Skip char literals like `'x'` or `'\n'` without eating lifetimes like `'a`.
            let mut j = i + 1;
            let is_char = if j < b.len() && b[j] == b'\\' {
                j += 2;
                while j < b.len() && b[j] != b'\'' && b[j] != b'\n' && j <= i + 10 {
                    j += 1;
                }
                j < b.len() && b[j] == b'\''
            } else if j < b.len() && b[j] != b'\n' && b[j] != b'\'' {
                let ch = src[j..].chars().next().expect("utf8");
                j += ch.len_utf8();
                j < b.len() && b[j] == b'\''
            } else {
                false
            };
            if is_char {
                out.push_str("''");
                i = j + 1;
            } else {
                out.push('\'');
                i += 1;
            }
        } else {
            let ch = src[i..].chars().next().expect("utf8");
            out.push(ch);
            i += ch.len_utf8();
        }
    }
    out
}

fn take_rust_ident(s: &str) -> Option<(&str, &str)> {
    let mut end = 0usize;
    for (idx, ch) in s.char_indices() {
        if idx == 0 {
            if !(ch.is_ascii_alphabetic() || ch == '_') {
                return None;
            }
        } else if !(ch.is_ascii_alphanumeric() || ch == '_') {
            break;
        }
        end = idx + ch.len_utf8();
    }
    (end > 0).then(|| (&s[..end], &s[end..]))
}

/// Extracts real line-level Rust item definitions (`type_defs`, `fn_defs`)
/// after stripping all comments and string/char literals.
fn collect_rust_definitions(src: &str) -> (BTreeSet<String>, BTreeSet<String>) {
    let stripped = strip_rust_comments_and_strings(src);
    let mut type_defs = BTreeSet::new();
    let mut fn_defs = BTreeSet::new();

    for raw_line in stripped.lines() {
        let mut s = raw_line.trim_start();
        if let Some(after_pub) = s.strip_prefix("pub(") {
            if let Some((_, rest)) = after_pub.split_once(')') {
                s = rest.trim_start();
            } else {
                continue;
            }
        } else if let Some(rest) = s.strip_prefix("pub ").or_else(|| s.strip_prefix("pub\t")) {
            s = rest.trim_start();
        }

        loop {
            if let Some(rest) = s
                .strip_prefix("async ")
                .or_else(|| s.strip_prefix("unsafe "))
                .or_else(|| s.strip_prefix("default "))
            {
                s = rest.trim_start();
            } else if let Some(rest) = s.strip_prefix("const ")
                && (rest.trim_start().starts_with("fn ")
                    || rest.trim_start().starts_with("unsafe "))
            {
                s = rest.trim_start();
            } else if let Some(rest) = s.strip_prefix("extern ") {
                let r = rest.trim_start();
                s = r.strip_prefix("\"\"").unwrap_or(r).trim_start();
            } else {
                break;
            }
        }

        if let Some(rest) = s.strip_prefix("fn ") {
            if let Some((ident, after)) = take_rust_ident(rest.trim_start())
                && after.trim_start().starts_with(['(', '<'])
            {
                fn_defs.insert(ident.to_owned());
            }
        } else {
            for kw in ["struct ", "enum ", "trait ", "type ", "const ", "static "] {
                if let Some(rest) = s.strip_prefix(kw) {
                    if let Some((ident, _)) = take_rust_ident(rest.trim_start()) {
                        type_defs.insert(ident.to_owned());
                    }
                    break;
                }
            }
        }
    }
    (type_defs, fn_defs)
}

#[test]
fn restricted_entries_json_matches_markdown_and_workspace_symbols() {
    // Self-test: comments and string literals must NEVER count as Rust definitions.
    let fake_src = concat!(
        "// pub fn comment_only_fn() {}\n",
        "/* pub struct BlockCommentType; */\n",
        "fn helper_for_test() {\n",
        "    let _a = \"pub fn string_only_fn() {}\";\n",
        "    let _b = r#\"pub enum RawStringEnum {}\"#;\n",
        "}\n",
        "pub struct RealType;\n",
        "impl RealType {\n",
        "    pub const fn real_method() {}\n",
        "}\n",
    );
    let (fake_types, fake_fns) = collect_rust_definitions(fake_src);
    assert!(!fake_fns.contains("comment_only_fn"));
    assert!(!fake_types.contains("BlockCommentType"));
    assert!(!fake_fns.contains("string_only_fn"));
    assert!(!fake_types.contains("RawStringEnum"));
    assert!(fake_types.contains("RealType"));
    assert!(fake_fns.contains("real_method"));
    assert!(fake_fns.contains("helper_for_test"));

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

    // Scan workspace Rust sources (comments/strings stripped) and verify real item definitions.
    let mut sources = Vec::new();
    collect_rust_sources(&manifest_dir.join("src"), &mut sources);
    collect_rust_sources(&manifest_dir.join("tests"), &mut sources);
    collect_rust_sources(&manifest_dir.join("../krino-job/src"), &mut sources);
    collect_rust_sources(&manifest_dir.join("../krino-job/tests"), &mut sources);

    let mut all_types = BTreeSet::new();
    let mut all_fns = BTreeSet::new();
    for src in &sources {
        let (ts, fs) = collect_rust_definitions(src);
        all_types.extend(ts);
        all_fns.extend(fs);
    }

    // Compile-time checked table for qualified `Type::method` tokens cited in `enforced_by`.
    let _verified_run_admission_check_mode: fn(
        &krino_build::RunAdmissionPolicy,
        &krino_build::RunMode,
    ) -> Result<(), String> = krino_build::RunAdmissionPolicy::check_mode;
    let verified_qualified_methods: BTreeSet<&str> =
        ["RunAdmissionPolicy::check_mode"].into_iter().collect();

    let mut checked_symbols = 0usize;
    for entry in &parsed.entries {
        for token in extract_backtick_spans(&entry.enforced_by) {
            if token.contains("::") {
                assert!(
                    verified_qualified_methods.contains(token),
                    "entry '{}' cites qualified `{token}` in enforced_by, which is not in verified_qualified_methods",
                    entry.id
                );
                checked_symbols += 1;
            } else {
                assert!(
                    all_types.contains(token) || all_fns.contains(token),
                    "entry '{}' cites `{token}` in enforced_by, but no real Rust item definition for '{token}' exists",
                    entry.id
                );
                checked_symbols += 1;
            }
        }
    }
    assert!(
        checked_symbols >= 10,
        "expected at least 10 verified symbol definitions in enforced_by, got {checked_symbols}"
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

#[test]
fn parse_restricted_check_report_maps_crlf_spans_and_status() {
    // Embedded Lean helper contains all 6 quotation kinds and all 7 disallowed eval kinds.
    for kind in SKIPPED_QUOTATION_KINDS
        .iter()
        .chain(DISALLOWED_EVAL_KINDS.iter())
    {
        assert!(
            RESTRICTED_CHECK_HELPER_SOURCE.contains(kind),
            "restricted_check.lean missing syntax kind '{kind}'"
        );
    }

    let raw_str = "-- α✓\r\ndef before := 1\r\n#eval 1 + 1\r\ndef after := before + 1\r\n";
    let lf_str = raw_str.replace("\r\n", "\n");
    let lf_start = lf_str.find("#eval 1 + 1").expect("find eval");
    let lf_end = lf_start + "#eval 1 + 1".len();

    let json = format!(
        r#"{{
            "schema": "{RESTRICTED_CHECK_REPORT_SCHEMA}",
            "header_failed": false,
            "skipped_commands": 1,
            "skipped": [
                {{
                    "command_index": 1,
                    "kind": "Lean.Parser.Command.eval",
                    "wrapper_kind": "Lean.Parser.Command.in",
                    "lf_start": {lf_start},
                    "lf_end": {lf_end},
                    "line": 3,
                    "column": 0
                }}
            ],
            "messages": [
                {{
                    "severity": "warning",
                    "line": 2,
                    "column": 0,
                    "message": "declaration uses 'sorry'"
                }}
            ],
            "declarations": ["before", "after"]
        }}"#
    );
    let parsed =
        parse_and_validate_restricted_report(json.as_bytes(), raw_str.as_bytes()).expect("parse");
    assert_eq!(
        RestrictedCheckStatus::from_report(&parsed),
        RestrictedCheckStatus::CompletedWithSkipped { skipped_count: 1 }
    );
    assert!(!parsed.header_failed);
    assert_eq!(parsed.skipped_commands, 1);
    assert_eq!(parsed.skipped_diagnostics.len(), 1);
    let hit = &parsed.skipped_diagnostics[0];
    assert_eq!(hit.command_index, 1);
    assert_eq!(hit.kind, "Lean.Parser.Command.eval");
    assert_eq!(hit.wrapper_kind.as_deref(), Some("Lean.Parser.Command.in"));
    assert_eq!(
        &raw_str.as_bytes()[hit.span.start..hit.span.end],
        b"#eval 1 + 1"
    );
    assert_eq!(parsed.elaboration_messages.len(), 1);
    assert_eq!(
        parsed.elaboration_messages[0].severity,
        CompileSeverity::Warning
    );
    assert_eq!(parsed.elaborated_declarations, vec!["before", "after"]);
}

#[test]
fn restricted_report_missing_file_returns_err_never_clean() {
    let mut work = HandoffDir::new("restricted-report-missing").expect("handoff");
    let missing = work.path().join("does_not_exist.json");
    let res = read_and_parse_restricted_report(&missing, 4096, b"def x := 1\n");
    assert!(
        res.is_err(),
        "missing report file must return Err, never Clean: {res:?}"
    );
    work.cleanup().expect("cleanup");
}

#[test]
fn restricted_report_oversized_or_symlink_returns_err_never_clean() {
    let mut work = HandoffDir::new("restricted-report-bounds").expect("handoff");
    let valid_json = format!(
        r#"{{"schema":"{RESTRICTED_CHECK_REPORT_SCHEMA}","header_failed":false,"skipped_commands":0,"skipped":[],"messages":[],"declarations":[]}}"#
    );
    let report_path = work.path().join("report.json");
    fs::write(&report_path, valid_json.as_bytes()).expect("write report");

    // 1. Oversized report (max_bytes smaller than file size) rejected.
    let too_small = (valid_json.len() as u64) - 1;
    let over = read_and_parse_restricted_report(&report_path, too_small, b"def x := 1\n");
    assert!(
        over.is_err(),
        "oversized report must return Err, never Clean: {over:?}"
    );

    // 2. Zero max_bytes rejected.
    let zero_lim = read_and_parse_restricted_report(&report_path, 0, b"def x := 1\n");
    assert!(zero_lim.is_err());

    // 3. Symlinked report rejected on Unix.
    #[cfg(unix)]
    {
        let sym_path = work.path().join("report_sym.json");
        std::os::unix::fs::symlink(&report_path, &sym_path).expect("symlink");
        let sym_res = read_and_parse_restricted_report(&sym_path, 4096, b"def x := 1\n");
        assert!(
            sym_res.is_err(),
            "symlinked report must return Err, never Clean: {sym_res:?}"
        );
    }

    work.cleanup().expect("cleanup");
}

#[test]
fn restricted_report_unparseable_or_bad_spans_returns_err_never_clean() {
    let raw_src = b"-- \xce\xb1\r\n#eval 1\r\n"; // "-- α\r\n#eval 1\r\n"
    let map = LfToRawByteMap::from_raw_bytes(raw_src).expect("map");

    // 1. Invalid UTF-8 bytes.
    assert!(parse_and_validate_restricted_report(&[0xFF, 0xFE], raw_src).is_err());
    // 2. Truncated / unparseable JSON.
    assert!(parse_and_validate_restricted_report(b"{not valid json", raw_src).is_err());
    assert!(parse_and_validate_restricted_report(b"", raw_src).is_err());
    // 3. Unknown schema.
    let bad_schema = r#"{"schema":"krino.restricted-check/99","header_failed":false,"skipped_commands":0,"skipped":[],"messages":[],"declarations":[]}"#;
    assert!(parse_and_validate_restricted_report(bad_schema.as_bytes(), raw_src).is_err());
    // 4. Missing required fields (`skipped`, `messages`, `declarations`, `header_failed`, `command_index`).
    let missing_skipped = format!(
        r#"{{"schema":"{RESTRICTED_CHECK_REPORT_SCHEMA}","header_failed":false,"skipped_commands":0,"messages":[],"declarations":[]}}"#
    );
    assert!(parse_and_validate_restricted_report(missing_skipped.as_bytes(), raw_src).is_err());
    let missing_cmd_idx = format!(
        r#"{{"schema":"{RESTRICTED_CHECK_REPORT_SCHEMA}","header_failed":false,"skipped_commands":1,"skipped":[{{"kind":"Lean.Parser.Command.eval","wrapper_kind":null,"lf_start":6,"lf_end":13,"line":2,"column":0}}],"messages":[],"declarations":[]}}"#
    );
    assert!(parse_and_validate_restricted_report(missing_cmd_idx.as_bytes(), raw_src).is_err());
    // 5. Out-of-bounds span, mid-UTF-8-char span, and reversed span.
    let oob_span = format!(
        r#"{{"schema":"{RESTRICTED_CHECK_REPORT_SCHEMA}","header_failed":false,"skipped_commands":1,"skipped":[{{"command_index":0,"kind":"Lean.Parser.Command.eval","wrapper_kind":null,"lf_start":6,"lf_end":999,"line":2,"column":0}}],"messages":[],"declarations":[]}}"#
    );
    assert!(parse_restricted_check_report(&oob_span, &map).is_err());
    let mid_utf8 = format!(
        r#"{{"schema":"{RESTRICTED_CHECK_REPORT_SCHEMA}","header_failed":false,"skipped_commands":1,"skipped":[{{"command_index":0,"kind":"Lean.Parser.Command.eval","wrapper_kind":null,"lf_start":4,"lf_end":13,"line":1,"column":0}}],"messages":[],"declarations":[]}}"#
    );
    assert!(parse_restricted_check_report(&mid_utf8, &map).is_err());
    let reversed_span = format!(
        r#"{{"schema":"{RESTRICTED_CHECK_REPORT_SCHEMA}","header_failed":false,"skipped_commands":1,"skipped":[{{"command_index":0,"kind":"Lean.Parser.Command.eval","wrapper_kind":null,"lf_start":13,"lf_end":6,"line":2,"column":0}}],"messages":[],"declarations":[]}}"#
    );
    assert!(parse_restricted_check_report(&reversed_span, &map).is_err());

    // 6. Unknown disallowed eval kind rejected.
    let unknown_kind = format!(
        r#"{{"schema":"{RESTRICTED_CHECK_REPORT_SCHEMA}","header_failed":false,"skipped_commands":1,"skipped":[{{"command_index":0,"kind":"Lean.Parser.Command.unknownEval","wrapper_kind":null,"lf_start":6,"lf_end":13,"line":2,"column":0}}],"messages":[],"declarations":[]}}"#
    );
    assert!(parse_restricted_check_report(&unknown_kind, &map).is_err());

    // 7. Missing or malformed `wrapper_kind` (missing key, empty string, integer) rejected.
    let missing_wrapper = format!(
        r#"{{"schema":"{RESTRICTED_CHECK_REPORT_SCHEMA}","header_failed":false,"skipped_commands":1,"skipped":[{{"command_index":0,"kind":"Lean.Parser.Command.eval","lf_start":6,"lf_end":13,"line":2,"column":0}}],"messages":[],"declarations":[]}}"#
    );
    assert!(parse_restricted_check_report(&missing_wrapper, &map).is_err());
    let empty_wrapper = format!(
        r#"{{"schema":"{RESTRICTED_CHECK_REPORT_SCHEMA}","header_failed":false,"skipped_commands":1,"skipped":[{{"command_index":0,"kind":"Lean.Parser.Command.eval","wrapper_kind":"","lf_start":6,"lf_end":13,"line":2,"column":0}}],"messages":[],"declarations":[]}}"#
    );
    assert!(parse_restricted_check_report(&empty_wrapper, &map).is_err());
    let int_wrapper = format!(
        r#"{{"schema":"{RESTRICTED_CHECK_REPORT_SCHEMA}","header_failed":false,"skipped_commands":1,"skipped":[{{"command_index":0,"kind":"Lean.Parser.Command.eval","wrapper_kind":42,"lf_start":6,"lf_end":13,"line":2,"column":0}}],"messages":[],"declarations":[]}}"#
    );
    assert!(parse_restricted_check_report(&int_wrapper, &map).is_err());

    // 8. Zero 1-based line number rejected.
    let zero_line = format!(
        r#"{{"schema":"{RESTRICTED_CHECK_REPORT_SCHEMA}","header_failed":false,"skipped_commands":1,"skipped":[{{"command_index":0,"kind":"Lean.Parser.Command.eval","wrapper_kind":null,"lf_start":6,"lf_end":13,"line":0,"column":0}}],"messages":[],"declarations":[]}}"#
    );
    assert!(parse_restricted_check_report(&zero_line, &map).is_err());

    // 9. Duplicate JSON keys rejected (prevents shadowing `skipped_commands`).
    let dup_keys = format!(
        r#"{{"schema":"{RESTRICTED_CHECK_REPORT_SCHEMA}","header_failed":false,"skipped_commands":1,"skipped_commands":0,"skipped":[],"messages":[],"declarations":[]}}"#
    );
    assert!(parse_restricted_check_report(&dup_keys, &map).is_err());

    // 10. Unknown message severity rejected.
    let unknown_sev = format!(
        r#"{{"schema":"{RESTRICTED_CHECK_REPORT_SCHEMA}","header_failed":false,"skipped_commands":0,"skipped":[],"messages":[{{"severity":"fatal","line":1,"column":0,"message":"bad"}}],"declarations":[]}}"#
    );
    assert!(parse_restricted_check_report(&unknown_sev, &map).is_err());

    // 11. `header_failed = true` with empty messages still classifies as ElaborationErrors(1, 0).
    let header_fail_empty = format!(
        r#"{{"schema":"{RESTRICTED_CHECK_REPORT_SCHEMA}","header_failed":true,"skipped_commands":0,"skipped":[],"messages":[],"declarations":[]}}"#
    );
    let parsed_hf =
        parse_and_validate_restricted_report(header_fail_empty.as_bytes(), raw_src).expect("hf");
    assert!(parsed_hf.header_failed);
    assert_eq!(
        RestrictedCheckStatus::from_report(&parsed_hf),
        RestrictedCheckStatus::ElaborationErrors {
            error_count: 1,
            skipped_count: 0,
        }
    );
}

#[test]
fn restricted_report_skipped_count_mismatch_returns_err_never_clean() {
    let raw_src = b"#eval 1\n#eval 2\n";
    let hit0 = r#"{"command_index":0,"kind":"Lean.Parser.Command.eval","wrapper_kind":null,"lf_start":0,"lf_end":7,"line":1,"column":0}"#;
    let hit0_second = r#"{"command_index":0,"kind":"Lean.Parser.Command.eval","wrapper_kind":null,"lf_start":8,"lf_end":15,"line":2,"column":0}"#;
    let hit1 = r#"{"command_index":1,"kind":"Lean.Parser.Command.eval","wrapper_kind":null,"lf_start":8,"lf_end":15,"line":2,"column":0}"#;

    let make = |skipped_commands: usize, hits: &[&str]| {
        format!(
            r#"{{"schema":"{RESTRICTED_CHECK_REPORT_SCHEMA}","header_failed":false,"skipped_commands":{skipped_commands},"skipped":[{}],"messages":[],"declarations":[]}}"#,
            hits.join(",")
        )
    };

    // (a) skipped_commands == 0 with non-empty skipped_diagnostics -> Err.
    assert!(
        parse_and_validate_restricted_report(make(0, &[hit0]).as_bytes(), raw_src).is_err(),
        "skipped_commands=0 with hits must fail"
    );
    // (b) skipped_commands > 0 with empty skipped_diagnostics -> Err.
    assert!(
        parse_and_validate_restricted_report(make(1, &[]).as_bytes(), raw_src).is_err(),
        "skipped_commands=1 with empty hits must fail"
    );
    // (c) skipped_commands > skipped_diagnostics.len() -> Err.
    assert!(
        parse_and_validate_restricted_report(make(2, &[hit0]).as_bytes(), raw_src).is_err(),
        "skipped_commands=2 with 1 hit must fail"
    );
    // (d) skipped_commands == 2 when two hits share the SAME command_index=0 -> Err.
    assert!(
        parse_and_validate_restricted_report(make(2, &[hit0, hit0_second]).as_bytes(), raw_src)
            .is_err(),
        "skipped_commands must equal distinct command_index count"
    );
    // (e) skipped_commands == 1 when two hits have DIFFERENT command_index (0 and 1) -> Err.
    assert!(
        parse_and_validate_restricted_report(make(1, &[hit0, hit1]).as_bytes(), raw_src).is_err(),
        "skipped_commands=1 with two distinct command indices must fail"
    );
    // (f) Non-monotonic command_index [1, 0] -> Err.
    assert!(
        parse_and_validate_restricted_report(make(2, &[hit1, hit0]).as_bytes(), raw_src).is_err(),
        "non-monotonic command_index must fail"
    );
    // (g) Positive check: two hits inside one wrapper command (same command_index=0) with skipped_commands=1 succeeds!
    let ok_multi_hit =
        parse_and_validate_restricted_report(make(1, &[hit0, hit0_second]).as_bytes(), raw_src)
            .expect("2 hits in 1 command with skipped_commands=1 is valid");
    assert_eq!(ok_multi_hit.skipped_commands, 1);
    assert_eq!(ok_multi_hit.skipped_diagnostics.len(), 2);
    assert_eq!(
        RestrictedCheckStatus::from_report(&ok_multi_hit),
        RestrictedCheckStatus::CompletedWithSkipped { skipped_count: 1 }
    );
}
