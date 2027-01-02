//! Portable tests for problem directories, strict-subset `problem.toml` parsing,
//! option whitelisting, symlink rejection, deterministic virtual-module assembly,
//! synthetic diagnostic attribution, and bounded JSON/LSP framing.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::fs;
use std::io::{self, BufReader, Cursor, Read};
#[cfg(unix)]
use std::os::unix::fs::symlink;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use krino_source::{
    ByteRange, DiagnosticBucket, DiagnosticOwner, FileProgressKind, HEADER_PREAMBLE_SENTINEL,
    HEADER_SENTINEL, JsonError, JsonLimits, JsonValue, LeanOption, LeanOptionValue,
    LenientAdjustment, LspError, LspPosition, LspRange, MAX_DIAGNOSTICS_PER_UNIT,
    MAX_JSON_STRING_BYTES, MAX_LINE_BYTES, MAX_LSP_HEADER_LINE_BYTES, MAX_LSP_HEADER_LINES,
    MAX_MANIFEST_BYTES, MAX_PROBLEM_BYTES, MAX_PROBLEM_UNITS, MAX_UNIT_BYTES, NormalizedSource,
    ProblemError, ProblemHeader, ProblemSnapshot, ProblemUnit, PublishDiagnosticsNotification,
    RawLspDiagnostic, SyntheticAttribution, UNIT_SEPARATOR, UnitId, assemble_problem,
    attribute_diagnostics, parse_file_progress, parse_json_bytes, parse_json_bytes_with_limits,
    parse_problem_manifest, parse_publish_diagnostics, read_lsp_frame, read_lsp_frame_with_limits,
    write_lsp_frame,
};

static TMP_SEQ: AtomicU64 = AtomicU64::new(1);

struct TempDir(PathBuf);

impl TempDir {
    fn new(label: &str) -> Self {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let path =
            std::env::temp_dir().join(format!("krino-src-4a-{label}-{}-{seq}", std::process::id()));
        let _ = fs::remove_dir_all(&path);
        fs::create_dir_all(&path).expect("create temp dir");
        Self(path)
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn jobj(entries: Vec<(&str, JsonValue)>) -> JsonValue {
    let mut map = BTreeMap::new();
    for (k, v) in entries {
        map.insert(k.to_owned(), v);
    }
    JsonValue::Object(map)
}

#[test]
fn manifest_valid_full_crlf_and_byte_exact_assembly() {
    let dir = TempDir::new("valid-full");
    fs::create_dir_all(dir.0.join("parts")).unwrap();
    let manifest = concat!(
        "# Problem manifest comment\r\n",
        "schema_version = 1 # inline comment\r\n",
        "\r\n",
        "[header]\r\n",
        "imports = [\"Init\", \"Init.Data.Nat.Basic\"]\r\n",
        "options = [\"autoImplicit=false\", \"maxHeartbeats=200000\"]\r\n",
        "preamble = \"\"\"\r\n",
        "universe u\r\n",
        "open Nat\r\n",
        "\"\"\"\r\n",
        "\r\n",
        "[[units]]\r\n",
        "id = \"u1\"\r\n",
        "file = \"parts/u1.lean\"\r\n",
        "\r\n",
        "[[units]]\r\n",
        "id = \"u2\"\r\n",
        "file = \"u2.lean\"\r\n",
    );
    fs::write(dir.0.join("problem.toml"), manifest).unwrap();
    fs::write(dir.0.join("parts/u1.lean"), "theorem t1 : True := trivial").unwrap();
    fs::write(dir.0.join("u2.lean"), "theorem t2 : 1 + 1 = 2 := rfl").unwrap();

    let snap = ProblemSnapshot::load_dir(&dir.0).expect("load_dir");
    assert_eq!(snap.header().imports(), &["Init", "Init.Data.Nat.Basic"]);
    assert_eq!(snap.header().options().len(), 2);
    assert_eq!(snap.header().options()[0].name(), "autoImplicit");
    assert_eq!(
        snap.header().options()[0].value(),
        LeanOptionValue::Bool(false)
    );
    assert_eq!(snap.header().options()[1].name(), "maxHeartbeats");
    assert_eq!(
        snap.header().options()[1].value(),
        LeanOptionValue::Nat(200_000)
    );

    let asm = assemble_problem(&snap).expect("assemble");
    let expected = concat!(
        "import Init\n",
        "import Init.Data.Nat.Basic\n",
        "section _krino_pre\n",
        "end _krino_pre\n",
        "set_option autoImplicit false\n",
        "set_option maxHeartbeats 200000\n",
        "universe u\n",
        "open Nat\n",
        "section _krino_hdr\n",
        "end _krino_hdr\n",
        "theorem t1 : True := trivial\n",
        "section _krino_sep\n",
        "end _krino_sep\n",
        "theorem t2 : 1 + 1 = 2 := rfl\n",
    );
    assert_eq!(asm.text(), expected);
    assert_eq!(
        asm.header_sentinel_end_line_start(),
        expected.find("end _krino_hdr\n").unwrap()
    );
    assert_eq!(
        asm.header_sentinel_range(),
        ByteRange::new(
            expected.find(HEADER_SENTINEL).unwrap(),
            expected.find(HEADER_SENTINEL).unwrap() + HEADER_SENTINEL.len(),
        )
        .unwrap()
    );
    // Preamble sentinel falls strictly inside header ownership before header_sentinel_range.
    let pre_pos = expected.find(HEADER_PREAMBLE_SENTINEL).unwrap();
    assert!(matches!(
        asm.attribute_virtual_range(ByteRange::new(pre_pos, pre_pos + 7).unwrap())
            .unwrap(),
        DiagnosticOwner::Header { .. }
    ));

    let b0 = &asm.unit_bounds()[0];
    let b1 = &asm.unit_bounds()[1];
    assert_eq!(b0.id.as_str(), "u1");
    assert_eq!(
        b0.unit_virtual_range.slice(asm.text()).unwrap(),
        "theorem t1 : True := trivial"
    );
    assert_eq!(
        b0.leading_ws_boundary_byte,
        expected.find("end _krino_hdr\n").unwrap()
    );
    assert_eq!(b1.id.as_str(), "u2");
    assert_eq!(
        b1.unit_virtual_range.slice(asm.text()).unwrap(),
        "theorem t2 : 1 + 1 = 2 := rfl"
    );
    assert_eq!(
        b1.leading_ws_boundary_byte,
        expected.find("end _krino_sep\n").unwrap()
    );

    // Empty header + empty middle unit + last unit without trailing newline.
    let empty_hdr_snap = ProblemSnapshot::from_parts(
        ProblemHeader::default(),
        vec![
            ProblemUnit::new(
                "a",
                None,
                NormalizedSource::ingest_unit_bytes(b"def a := 1\n").unwrap(),
            )
            .unwrap(),
            ProblemUnit::new(
                "empty",
                None,
                NormalizedSource::ingest_unit_bytes(b"").unwrap(),
            )
            .unwrap(),
            ProblemUnit::new(
                "c",
                None,
                NormalizedSource::ingest_unit_bytes(b"def c := 3").unwrap(),
            )
            .unwrap(),
        ],
    )
    .unwrap();
    let empty_asm = assemble_problem(&empty_hdr_snap).unwrap();
    let expected_empty = concat!(
        "section _krino_hdr\n",
        "end _krino_hdr\n",
        "def a := 1\n",
        "section _krino_sep\n",
        "end _krino_sep\n",
        "section _krino_sep\n",
        "end _krino_sep\n",
        "def c := 3\n",
    );
    assert_eq!(empty_asm.text(), expected_empty);
    assert_eq!(empty_asm.unit_bounds()[1].unit_byte_len, 0);
    assert_eq!(
        empty_asm.unit_bounds()[2]
            .unit_virtual_range
            .slice(empty_asm.text())
            .unwrap(),
        "def c := 3"
    );

    let single =
        ProblemSnapshot::load_single_file(&dir.0.join("u2.lean"), ProblemHeader::default())
            .expect("load_single_file");
    assert_eq!(single.units().len(), 1);
    assert_eq!(single.units()[0].id().as_str(), "main");

    // Standalone file without `.lean` extension is rejected.
    fs::write(dir.0.join("notes.txt"), "def x := 1\n").unwrap();
    assert!(matches!(
        ProblemSnapshot::load_single_file(&dir.0.join("notes.txt"), ProblemHeader::default()),
        Err(ProblemError::InvalidField {
            field: "unit path",
            ..
        })
    ));

    // Options only (no preamble) -> MUST NOT emit `section _krino_pre`.
    let opts_only_hdr = ProblemHeader::new(
        vec![],
        vec![LeanOption::parse_whitelisted("autoImplicit=false").unwrap()],
        None,
    )
    .unwrap();
    let opts_only_snap = ProblemSnapshot::from_parts(
        opts_only_hdr,
        vec![
            ProblemUnit::new(
                "u1",
                None,
                NormalizedSource::ingest_unit_bytes(b"def x := 1\n").unwrap(),
            )
            .unwrap(),
        ],
    )
    .unwrap();
    let opts_only_asm = assemble_problem(&opts_only_snap).unwrap();
    assert_eq!(
        opts_only_asm.text(),
        concat!(
            "set_option autoImplicit false\n",
            "section _krino_hdr\n",
            "end _krino_hdr\n",
            "def x := 1\n",
        )
    );

    // Preamble only (no imports, no options) -> `section _krino_pre` MUST appear at byte 0
    // before `preamble = "import Lean\n"`.
    let pre_only_hdr = ProblemHeader::new(vec![], vec![], Some(b"import Lean\n")).unwrap();
    let pre_only_snap = ProblemSnapshot::from_parts(
        pre_only_hdr,
        vec![
            ProblemUnit::new(
                "u1",
                None,
                NormalizedSource::ingest_unit_bytes(b"def x := 1\n").unwrap(),
            )
            .unwrap(),
        ],
    )
    .unwrap();
    let pre_only_asm = assemble_problem(&pre_only_snap).unwrap();
    assert_eq!(
        pre_only_asm.text(),
        concat!(
            "section _krino_pre\n",
            "end _krino_pre\n",
            "import Lean\n",
            "section _krino_hdr\n",
            "end _krino_hdr\n",
            "def x := 1\n",
        )
    );
}

#[test]
fn manifest_and_constructors_reject_with_exact_error_variants() {
    assert!(matches!(
        parse_problem_manifest(b"[[units]]\nid = \"a\"\nfile = \"a.lean\"\n"),
        Err(ProblemError::KeyError { ref key, detail: "missing required key", .. }) if key == "schema_version"
    ));
    assert!(matches!(
        parse_problem_manifest(b"schema_version = 2\n[[units]]\nid = \"a\"\nfile = \"a.lean\"\n"),
        Err(ProblemError::UnsupportedSchemaVersion {
            found: 2,
            expected: 1
        })
    ));
    assert!(matches!(
        parse_problem_manifest(
            b"schema_version = 1\nschema_version = 1\n[[units]]\nid = \"a\"\nfile = \"a.lean\"\n"
        ),
        Err(ProblemError::KeyError {
            detail: "duplicate key",
            ..
        })
    ));
    assert!(matches!(
        parse_problem_manifest(
            b"schema_version = 1\nextra = 1\n[[units]]\nid = \"a\"\nfile = \"a.lean\"\n"
        ),
        Err(ProblemError::KeyError {
            detail: "unknown key",
            ..
        })
    ));
    assert!(matches!(
        parse_problem_manifest(
            b"schema_version = 1\n[other]\n[[units]]\nid = \"a\"\nfile = \"a.lean\"\n"
        ),
        Err(ProblemError::ManifestSyntax { .. })
    ));
    assert!(matches!(
        parse_problem_manifest(
            b"schema_version = 1\n[[other]]\n[[units]]\nid = \"a\"\nfile = \"a.lean\"\n"
        ),
        Err(ProblemError::ManifestSyntax { .. })
    ));
    assert!(matches!(
        parse_problem_manifest(
            b"schema_version = 1\n[header]\n[header]\n[[units]]\nid = \"a\"\nfile = \"a.lean\"\n"
        ),
        Err(ProblemError::KeyError {
            detail: "duplicate table",
            ..
        })
    ));
    assert!(matches!(
        parse_problem_manifest(b"schema_version = 1\n[header]\nprelude = \"open Nat\"\n[[units]]\nid = \"a\"\nfile = \"a.lean\"\n"),
        Err(ProblemError::KeyError { ref key, detail: "unknown key", .. }) if key == "prelude"
    ));
    assert!(matches!(
        parse_problem_manifest(b"schema_version = 1\n[header]\nfoo.bar = \"x\"\n[[units]]\nid = \"a\"\nfile = \"a.lean\"\n"),
        Err(ProblemError::ManifestSyntax { .. })
    ));
    assert!(matches!(
        parse_problem_manifest(b"schema_version = 1\n[header]\nimports = { a = 1 }\n[[units]]\nid = \"a\"\nfile = \"a.lean\"\n"),
        Err(ProblemError::ManifestSyntax { .. })
    ));
    assert!(matches!(
        parse_problem_manifest(b"schema_version = 1\n[[units]]\nid = 'a'\nfile = \"a.lean\"\n"),
        Err(ProblemError::ManifestSyntax { .. })
    ));
    assert!(matches!(
        parse_problem_manifest(
            b"schema_version = 1\n[[units]]\nid = \"a\"\nfile = \"a.lean\" trailing\n"
        ),
        Err(ProblemError::ManifestSyntax { .. })
    ));
    assert!(matches!(
        parse_problem_manifest(b"schema_version = 1\n[[units]]\nid = \"a\"\nfile = \"a.lean\"\r"),
        Err(ProblemError::SourceText { .. })
    ));
    assert!(matches!(
        parse_problem_manifest(
            b"# bad \x07 comment\nschema_version = 1\n[[units]]\nid = \"a\"\nfile = \"a.lean\"\n"
        ),
        Err(ProblemError::ManifestSyntax { .. })
    ));
    assert!(matches!(
        parse_problem_manifest(b"schema_version = 1\n[[units]]\nid = \"a\"\nfile = \"a.lean\"\n[[units]]\nid = \"a\"\nfile = \"b.lean\"\n"),
        Err(ProblemError::InvalidField { field: "unit id", .. })
    ));
    assert!(matches!(
        parse_problem_manifest(b"schema_version = 1\n[header]\nimports = [\"Init\", \"Init\"]\n[[units]]\nid = \"a\"\nfile = \"a.lean\"\n"),
        Err(ProblemError::InvalidField { field: "import", .. })
    ));
    assert!(matches!(
        parse_problem_manifest(b"schema_version = 1\n[header]\noptions = [\"autoImplicit=false\", \"autoImplicit=true\"]\n[[units]]\nid = \"a\"\nfile = \"a.lean\"\n"),
        Err(ProblemError::InvalidOption { .. })
    ));
    assert!(matches!(
        parse_problem_manifest(b"schema_version = 1\0"),
        Err(ProblemError::ManifestSyntax { .. })
    ));
    assert!(matches!(
        parse_problem_manifest(&vec![b' '; MAX_MANIFEST_BYTES + 1]),
        Err(ProblemError::LimitExceeded {
            what: "problem.toml bytes",
            ..
        })
    ));

    // Disallowed options & invalid bounds
    assert!(matches!(
        LeanOption::parse_whitelisted("debug.skipKernelTC=true"),
        Err(ProblemError::DisallowedOption { .. })
    ));
    assert!(matches!(
        LeanOption::parse_whitelisted("sat.solver=cadical"),
        Err(ProblemError::DisallowedOption { .. })
    ));
    assert!(matches!(
        LeanOption::parse_whitelisted("maxHeartbeats=0"),
        Err(ProblemError::InvalidOption { .. })
    ));
    assert!(matches!(
        LeanOption::parse_whitelisted("maxHeartbeats=10000001"),
        Err(ProblemError::InvalidOption { .. })
    ));
    assert!(matches!(
        LeanOption::parse_whitelisted("autoImplicit=yes"),
        Err(ProblemError::InvalidOption { .. })
    ));

    // Validated ProblemUnit::new rejects bad id & bad path
    let ok_src = NormalizedSource::ingest_unit_bytes(b"def x := 1\n").unwrap();
    assert!(matches!(
        ProblemUnit::new("bad/id", None, ok_src.clone()),
        Err(ProblemError::InvalidField {
            field: "unit id",
            ..
        })
    ));
    assert!(matches!(
        ProblemUnit::new("ok", Some("a/./b.lean".into()), ok_src.clone()),
        Err(ProblemError::InvalidField {
            field: "unit path",
            ..
        })
    ));
    assert!(matches!(
        ProblemUnit::new("ok", Some("a//b.lean".into()), ok_src),
        Err(ProblemError::InvalidField {
            field: "unit path",
            ..
        })
    ));

    // Forbidden paths in manifest including normalized `.` and empty segments
    // (backslash escaped in TOML as `\\` so it reaches path validation).
    for bad_path in [
        "../escape.lean",
        "/abs/path.lean",
        "plain.txt",
        "sub\\\\win.lean",
        "./dot.lean",
        "a/./b.lean",
        "a//b.lean",
        "",
    ] {
        let toml = format!("schema_version = 1\n[[units]]\nid = \"u\"\nfile = \"{bad_path}\"\n");
        assert!(
            matches!(
                parse_problem_manifest(toml.as_bytes()),
                Err(ProblemError::InvalidField {
                    field: "unit path",
                    ..
                })
            ),
            "expected InvalidField(unit path) for '{bad_path}'"
        );
    }

    let mut many = String::from("schema_version = 1\n");
    for i in 0..=MAX_PROBLEM_UNITS {
        many.push_str(&format!("[[units]]\nid = \"u{i}\"\nfile = \"u{i}.lean\"\n"));
    }
    assert!(matches!(
        parse_problem_manifest(many.as_bytes()),
        Err(ProblemError::LimitExceeded {
            what: "problem units",
            ..
        })
    ));
}

#[cfg(unix)]
#[test]
fn load_dir_rejects_symlinks_including_trailing_slash_root() {
    let dir = TempDir::new("symlinks");
    let target = TempDir::new("symlink-target");
    fs::write(target.0.join("real.lean"), "def x := 1\n").unwrap();

    let d1 = dir.0.join("d1");
    fs::create_dir(&d1).unwrap();
    fs::write(
        d1.join("problem.toml"),
        "schema_version = 1\n[[units]]\nid = \"u1\"\nfile = \"link.lean\"\n",
    )
    .unwrap();
    symlink(target.0.join("real.lean"), d1.join("link.lean")).unwrap();
    assert!(matches!(
        ProblemSnapshot::load_dir(&d1),
        Err(ProblemError::Io { .. })
    ));

    let d2 = dir.0.join("d2");
    fs::create_dir(&d2).unwrap();
    fs::write(
        d2.join("problem.toml"),
        "schema_version = 1\n[[units]]\nid = \"u1\"\nfile = \"sub/real.lean\"\n",
    )
    .unwrap();
    symlink(&target.0, d2.join("sub")).unwrap();
    assert!(matches!(
        ProblemSnapshot::load_dir(&d2),
        Err(ProblemError::Io { .. })
    ));

    let d3 = dir.0.join("d3");
    fs::create_dir(&d3).unwrap();
    fs::write(
        target.0.join("real.toml"),
        "schema_version = 1\n[[units]]\nid = \"u1\"\nfile = \"u1.lean\"\n",
    )
    .unwrap();
    fs::write(d3.join("u1.lean"), "def y := 2\n").unwrap();
    symlink(target.0.join("real.toml"), d3.join("problem.toml")).unwrap();
    assert!(matches!(
        ProblemSnapshot::load_dir(&d3),
        Err(ProblemError::Io { .. })
    ));

    let link_root = dir.0.join("root-link");
    symlink(&d3, &link_root).unwrap();
    assert!(matches!(
        ProblemSnapshot::load_dir(&link_root),
        Err(ProblemError::Io { .. })
    ));
    let trailing = PathBuf::from(format!("{}/", link_root.display()));
    assert!(matches!(
        ProblemSnapshot::load_dir(&trailing),
        Err(ProblemError::Io { .. })
    ));
    let trailing_dot = PathBuf::from(format!("{}/.", link_root.display()));
    assert!(matches!(
        ProblemSnapshot::load_dir(&trailing_dot),
        Err(ProblemError::Io { .. })
    ));
}

#[test]
fn size_limits_enforced_at_exact_boundaries() {
    assert!(NormalizedSource::ingest_unit_bytes(&vec![b'a'; MAX_LINE_BYTES]).is_ok());
    assert!(NormalizedSource::ingest_unit_bytes(&vec![b'a'; MAX_LINE_BYTES + 1]).is_err());

    let mut one_mib = Vec::with_capacity(MAX_UNIT_BYTES);
    let line_chunk = [b'x'; 1023];
    for _ in 0..(MAX_UNIT_BYTES / 1024) {
        one_mib.extend_from_slice(&line_chunk);
        one_mib.push(b'\n');
    }
    assert_eq!(one_mib.len(), MAX_UNIT_BYTES);
    let u_src = NormalizedSource::ingest_unit_bytes(&one_mib).expect("exact 1 MiB unit");
    let mut over_one_mib = one_mib.clone();
    over_one_mib.push(b'a');
    assert!(NormalizedSource::ingest_unit_bytes(&over_one_mib).is_err());

    let make_units = |extra: bool| {
        let mut units: Vec<ProblemUnit> = (0..4)
            .map(|i| ProblemUnit::new(&format!("u{i}"), None, u_src.clone()).unwrap())
            .collect();
        if extra {
            units.push(
                ProblemUnit::new(
                    "u4",
                    None,
                    NormalizedSource::ingest_unit_bytes(b"a").unwrap(),
                )
                .unwrap(),
            );
        }
        units
    };
    assert!(ProblemSnapshot::from_parts(ProblemHeader::default(), make_units(false)).is_ok());
    assert!(matches!(
        ProblemSnapshot::from_parts(ProblemHeader::default(), make_units(true)),
        Err(ProblemError::LimitExceeded { found, max, .. }) if found == MAX_PROBLEM_BYTES + 1 && max == MAX_PROBLEM_BYTES
    ));
}

#[test]
fn diagnostic_attribution_full_range_adjustments_and_typed_buckets() {
    // Deliberately name unit 1 "_header" to prove DiagnosticBucket::Unit("_header")
    // cannot collide with DiagnosticBucket::Header.
    let header = ProblemHeader::new(vec!["Init".into()], vec![], None).unwrap();
    let snap = ProblemSnapshot::from_parts(
        header,
        vec![
            ProblemUnit::new(
                "_header",
                None,
                NormalizedSource::ingest_unit_bytes(b"theorem a : True := by\n").unwrap(),
            )
            .unwrap(),
            ProblemUnit::new(
                "u2",
                None,
                NormalizedSource::ingest_unit_bytes(b"theorem b : True := trivial\n").unwrap(),
            )
            .unwrap(),
        ],
    )
    .unwrap();
    let asm = assemble_problem(&snap).unwrap();
    assert!(asm.text().contains(UNIT_SEPARATOR));

    let u1_start = asm.unit_bounds()[0].unit_virtual_range.start();
    let u2_start = asm.unit_bounds()[1].unit_virtual_range.start();
    let sep_pos = asm.text().find("section _krino_sep").unwrap();
    let u1_lsp = asm
        .index()
        .source()
        .utf8_range_to_lsp_strict(ByteRange::new(u1_start, u1_start + 7).unwrap())
        .unwrap();
    let cross_lsp = asm
        .index()
        .source()
        .utf8_range_to_lsp_strict(ByteRange::new(u1_start, u2_start + 5).unwrap())
        .unwrap();
    let sep_lsp = asm
        .index()
        .source()
        .utf8_range_to_lsp_strict(ByteRange::new(sep_pos, sep_pos + 7).unwrap())
        .unwrap();

    // 1. When `full_range` is present and spans across units while `range` is truncated to u1,
    //    attribution MUST use `full_range` (-> CrossBoundary).
    let notif_full = PublishDiagnosticsNotification {
        uri: "file:///p.lean".into(),
        version: Some(1),
        diagnostics: vec![
            RawLspDiagnostic {
                range: u1_lsp,
                full_range: Some(cross_lsp),
                severity: Some(1),
                message: "multiline".into(),
                is_silent: None,
                lean_tags: vec![],
            },
            RawLspDiagnostic {
                range: sep_lsp,
                full_range: None,
                severity: Some(1),
                message: "unexpected token 'section'".into(),
                is_silent: None,
                lean_tags: vec![],
            },
            // Out-of-bounds column -> adjustments recorded on AttributedDiagnostic.
            RawLspDiagnostic {
                range: LspRange::new(
                    LspPosition::new(u1_lsp.start.line, 999),
                    LspPosition::new(u1_lsp.start.line, 999),
                ),
                full_range: None,
                severity: Some(2),
                message: "oob".into(),
                is_silent: None,
                lean_tags: vec![],
            },
        ],
    };
    let batch = attribute_diagnostics(&asm, &notif_full).unwrap();
    assert!(matches!(
        &batch.diagnostics[0].owner,
        DiagnosticOwner::CrossBoundary { touched_units, .. } if touched_units.len() == 2
    ));
    assert!(matches!(
        &batch.diagnostics[1].owner,
        DiagnosticOwner::Unit {
            range,
            attribution: SyntheticAttribution::AttachedToPrecedingUnitEnd
        } if range.unit.as_str() == "_header"
    ));
    assert!(
        batch.diagnostics[2]
            .adjustments
            .iter()
            .any(|a| matches!(a, LenientAdjustment::ColumnClampedToLineEnd { .. }))
    );

    // 2. Typed bucket overflow on unit "_header" stays distinct from DiagnosticBucket::Header.
    let total_diags = MAX_DIAGNOSTICS_PER_UNIT + 5;
    let mut diags: Vec<RawLspDiagnostic> = (0..total_diags)
        .map(|i| RawLspDiagnostic {
            range: u1_lsp,
            full_range: None,
            severity: Some(1),
            message: format!("u1-{i}"),
            is_silent: None,
            lean_tags: vec![],
        })
        .collect();
    diags.push(RawLspDiagnostic {
        range: LspRange::new(LspPosition::new(0, 0), LspPosition::new(0, 6)),
        full_range: None,
        severity: Some(1),
        message: "hdr".into(),
        is_silent: None,
        lean_tags: vec![],
    });
    let batch2 = attribute_diagnostics(
        &asm,
        &PublishDiagnosticsNotification {
            uri: "file:///p.lean".into(),
            version: Some(2),
            diagnostics: diags,
        },
    )
    .unwrap();
    assert_eq!(batch2.diagnostics.len(), MAX_DIAGNOSTICS_PER_UNIT + 1);
    assert_eq!(
        batch2
            .truncated_buckets
            .get(&DiagnosticBucket::Unit(UnitId::new("_header").unwrap())),
        Some(&total_diags)
    );
    assert_eq!(
        batch2.truncated_buckets.get(&DiagnosticBucket::Header),
        None
    );
}

#[test]
fn bounded_json_and_lsp_framing_enforce_all_frozen_caps() {
    // Surrogate pair round-trip & multibyte \uXXXX safety (no panic).
    let val = parse_json_bytes(br#"{"emoji":"\uD83D\uDE00","n":-42,"ok":true}"#).unwrap();
    assert_eq!(val.get("emoji").and_then(JsonValue::as_str), Some("😀"));
    assert_eq!(val.get("n").and_then(JsonValue::as_i64), Some(-42));
    assert_eq!(
        parse_json_bytes(val.to_json_string().as_bytes()).unwrap(),
        val
    );
    assert!(matches!(
        parse_json_bytes("\"\\u000é\"".as_bytes()),
        Err(JsonError::Syntax { .. })
    ));
    assert!(matches!(
        parse_json_bytes("\"\\uD83D\\u000é\"".as_bytes()),
        Err(JsonError::Syntax { .. })
    ));

    // Duplicate key rejected & long duplicate key truncated in error payload.
    let long_key = "k".repeat(200);
    let dup_json = format!(r#"{{"{long_key}":1,"{long_key}":2}}"#);
    match parse_json_bytes(dup_json.as_bytes()) {
        Err(JsonError::DuplicateKey { key }) => assert!(key.len() <= 67),
        other => panic!("expected DuplicateKey, got {other:?}"),
    }

    // Depth cap: 64 ok, 65 rejected.
    let ok64 = format!("{}{}", "[".repeat(64), "]".repeat(64));
    assert!(parse_json_bytes(ok64.as_bytes()).is_ok());
    let bad65 = format!("{}{}", "[".repeat(65), "]".repeat(65));
    assert!(matches!(
        parse_json_bytes(bad65.as_bytes()),
        Err(JsonError::DepthExceeded { max_depth: 64 })
    ));

    // Production 1 MiB single-string boundary: exact ok, +1 rejected.
    let mut ok_str = Vec::with_capacity(MAX_JSON_STRING_BYTES + 2);
    ok_str.push(b'"');
    ok_str.resize(MAX_JSON_STRING_BYTES + 1, b'a');
    ok_str.push(b'"');
    assert!(parse_json_bytes(&ok_str).is_ok());
    ok_str.insert(1, b'a');
    assert!(matches!(
        parse_json_bytes(&ok_str),
        Err(JsonError::StringTooLong { .. })
    ));

    // Node count cap blocks adversarial array amplification.
    let tiny = JsonLimits {
        max_bytes: 1024,
        max_depth: 8,
        max_string_bytes: 64,
        max_nodes: 5,
    };
    assert!(parse_json_bytes_with_limits(b"[1,2,3,4]", tiny).is_ok());
    assert!(matches!(
        parse_json_bytes_with_limits(b"[1,2,3,4,5]", tiny),
        Err(JsonError::TooManyNodes { max_nodes: 5 })
    ));

    // LSP framing round-trip + Interrupted retry.
    let msg1 = jobj(vec![
        ("jsonrpc", JsonValue::String("2.0".into())),
        ("id", JsonValue::int(1)),
    ]);
    let mut wire = Vec::new();
    write_lsp_frame(&mut wire, &msg1).unwrap();
    struct InterruptOnce {
        data: Vec<u8>,
        pos: usize,
        interrupted: bool,
    }
    impl Read for InterruptOnce {
        fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
            if !self.interrupted {
                self.interrupted = true;
                return Err(io::Error::new(io::ErrorKind::Interrupted, "EINTR"));
            }
            let n = (&self.data[self.pos..]).read(buf)?;
            self.pos += n;
            Ok(n)
        }
    }
    let mut br = BufReader::new(InterruptOnce {
        data: wire,
        pos: 0,
        interrupted: false,
    });
    assert_eq!(read_lsp_frame(&mut br).unwrap().unwrap(), msg1);
    assert_eq!(read_lsp_frame(&mut br).unwrap(), None);

    // Exact 8 KiB header line boundary: exact ok, +1 rejected.
    let exact_hdr_val = "x".repeat(MAX_LSP_HEADER_LINE_BYTES - "X-Pad: \r\n".len());
    let ok_hdr_frame = format!("X-Pad: {exact_hdr_val}\r\nContent-Length: 2\r\n\r\n{{}}");
    assert!(read_lsp_frame(&mut Cursor::new(ok_hdr_frame.as_bytes())).is_ok());
    let over_hdr_frame = format!("X-Pad: {exact_hdr_val}x\r\nContent-Length: 2\r\n\r\n{{}}");
    assert!(matches!(
        read_lsp_frame(&mut Cursor::new(over_hdr_frame.as_bytes())),
        Err(LspError::HeaderTooLong { .. })
    ));

    // Exact 32 header lines boundary: 32 ok, 33 rejected.
    let mut h32 = String::new();
    for i in 0..(MAX_LSP_HEADER_LINES - 1) {
        h32.push_str(&format!("X-H{i}: v\r\n"));
    }
    let ok32 = format!("{h32}Content-Length: 2\r\n\r\n{{}}");
    assert!(read_lsp_frame(&mut Cursor::new(ok32.as_bytes())).is_ok());
    let bad33 = format!("{h32}X-Extra: v\r\nContent-Length: 2\r\n\r\n{{}}");
    assert!(matches!(
        read_lsp_frame(&mut Cursor::new(bad33.as_bytes())),
        Err(LspError::TooManyHeaders { .. })
    ));

    // Missing Content-Length, mid-frame EOF, duplicate Content-Length, oversized frame.
    assert!(matches!(
        read_lsp_frame(&mut Cursor::new(b"X-Other: 1\r\n\r\n{}")),
        Err(LspError::MissingContentLength)
    ));
    assert!(matches!(
        read_lsp_frame(&mut Cursor::new(b"Content-Length: 10\r\n\r\n{}")),
        Err(LspError::UnexpectedEof)
    ));
    assert!(matches!(
        read_lsp_frame(&mut Cursor::new(
            b"Content-Length: 2\r\nContent-Length: 2\r\n\r\n{}"
        )),
        Err(LspError::DuplicateContentLength)
    ));
    assert!(matches!(
        read_lsp_frame_with_limits(&mut Cursor::new(b"Content-Length: 2000\r\n\r\n"), tiny),
        Err(LspError::FrameTooLarge { .. })
    ));

    // publishDiagnostics: version preserved, isIncremental=true rejected.
    let diag_no_ver = parse_publish_diagnostics(&jobj(vec![
        ("uri", JsonValue::String("file:///a.lean".into())),
        ("diagnostics", JsonValue::Array(vec![])),
    ]))
    .unwrap();
    assert_eq!(diag_no_ver.version, None);
    assert!(matches!(
        parse_publish_diagnostics(&jobj(vec![
            ("uri", JsonValue::String("file:///a.lean".into())),
            ("isIncremental", JsonValue::Bool(true)),
            ("diagnostics", JsonValue::Array(vec![])),
        ])),
        Err(LspError::Protocol(_))
    ));

    // $/lean/fileProgress: kind 1/2 accepted, unknown kind rejected.
    let prog_ok = parse_file_progress(&jobj(vec![
        (
            "textDocument",
            jobj(vec![("uri", JsonValue::String("file:///a.lean".into()))]),
        ),
        (
            "processing",
            JsonValue::Array(vec![jobj(vec![
                (
                    "range",
                    jobj(vec![
                        (
                            "start",
                            jobj(vec![
                                ("line", JsonValue::uint(0)),
                                ("character", JsonValue::uint(0)),
                            ]),
                        ),
                        (
                            "end",
                            jobj(vec![
                                ("line", JsonValue::uint(0)),
                                ("character", JsonValue::uint(1)),
                            ]),
                        ),
                    ]),
                ),
                ("kind", JsonValue::uint(2)),
            ])]),
        ),
    ]))
    .unwrap();
    assert_eq!(prog_ok.version, None);
    assert_eq!(prog_ok.processing[0].kind, FileProgressKind::FatalError);

    assert!(matches!(
        parse_file_progress(&jobj(vec![
            (
                "textDocument",
                jobj(vec![("uri", JsonValue::String("file:///a.lean".into()))])
            ),
            (
                "processing",
                JsonValue::Array(vec![jobj(vec![
                    (
                        "range",
                        jobj(vec![
                            (
                                "start",
                                jobj(vec![
                                    ("line", JsonValue::uint(0)),
                                    ("character", JsonValue::uint(0))
                                ])
                            ),
                            (
                                "end",
                                jobj(vec![
                                    ("line", JsonValue::uint(0)),
                                    ("character", JsonValue::uint(1))
                                ])
                            ),
                        ]),
                    ),
                    ("kind", JsonValue::uint(99)),
                ])]),
            ),
        ])),
        Err(LspError::Protocol(_))
    ));
}
