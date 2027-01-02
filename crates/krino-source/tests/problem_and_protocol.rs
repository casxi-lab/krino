//! Portable tests for problem directories, strict-subset `problem.toml` parsing,
//! option whitelisting, symlink rejection, deterministic virtual-module assembly,
//! synthetic diagnostic attribution, and bounded JSON/LSP framing.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::fs;
use std::io::Cursor;
#[cfg(unix)]
use std::os::unix::fs::symlink;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use krino_source::{
    ByteRange, DiagnosticOwner, HEADER_SENTINEL, JsonError, JsonLimits, JsonValue, LeanOption,
    LeanOptionValue, LspError, MAX_DIAGNOSTICS_PER_UNIT, MAX_LINE_BYTES, MAX_MANIFEST_BYTES,
    MAX_PROBLEM_BYTES, MAX_PROBLEM_UNITS, MAX_UNIT_BYTES, NormalizedSource, ProblemError,
    ProblemHeader, ProblemSnapshot, ProblemUnit, PublishDiagnosticsNotification, RawLspDiagnostic,
    SyntheticAttribution, UNIT_SEPARATOR, UnitId, assemble_problem, attribute_diagnostics,
    parse_file_progress, parse_json_bytes, parse_json_bytes_with_limits, parse_problem_manifest,
    parse_publish_diagnostics, read_lsp_frame, read_lsp_frame_with_limits, write_lsp_frame,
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
fn manifest_valid_full_crlf_and_deterministic_assembly() {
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
    fs::write(dir.0.join("u2.lean"), "theorem t2 : 1 + 1 = 2 := rfl\n").unwrap();

    let snap1 = ProblemSnapshot::load_dir(&dir.0).expect("load_dir 1");
    let snap2 = ProblemSnapshot::load_dir(&dir.0).expect("load_dir 2");
    assert_eq!(snap1, snap2);
    assert_eq!(snap1.problem_sha256(), snap2.problem_sha256());
    assert_eq!(snap1.header.imports, vec!["Init", "Init.Data.Nat.Basic"]);
    assert_eq!(
        snap1.header.options,
        vec![
            LeanOption {
                name: "autoImplicit".into(),
                value: LeanOptionValue::Bool(false),
            },
            LeanOption {
                name: "maxHeartbeats".into(),
                value: LeanOptionValue::Nat(200_000),
            },
        ]
    );

    let asm1 = assemble_problem(&snap1).expect("asm1");
    let asm2 = assemble_problem(&snap2).expect("asm2");
    assert_eq!(asm1.text(), asm2.text());
    assert_eq!(asm1.virtual_sha256(), asm2.virtual_sha256());
    assert!(asm1.text().contains(HEADER_SENTINEL));
    assert!(asm1.text().contains(UNIT_SEPARATOR));
    assert!(
        asm1.text()
            .contains("theorem t1 : True := trivial\nsection _krino_sep\nend _krino_sep\n")
    );

    let single =
        ProblemSnapshot::load_single_file(&dir.0.join("u2.lean"), ProblemHeader::default())
            .expect("load_single_file");
    assert_eq!(single.units.len(), 1);
    assert_eq!(single.units[0].id.as_str(), "main");
}

#[test]
fn manifest_rejects_disallowed_syntax_options_paths_and_limits() {
    assert!(matches!(
        parse_problem_manifest(b"[[units]]\nid = \"a\"\nfile = \"a.lean\"\n"),
        Err(ProblemError::KeyError { .. })
    ));
    assert!(matches!(
        parse_problem_manifest(b"schema_version = 2\n[[units]]\nid = \"a\"\nfile = \"a.lean\"\n"),
        Err(ProblemError::UnsupportedSchemaVersion {
            found: 2,
            expected: 1
        })
    ));
    for bad in [
        "schema_version = 1\nschema_version = 1\n[[units]]\nid = \"a\"\nfile = \"a.lean\"\n",
        "schema_version = 1\nextra = 1\n[[units]]\nid = \"a\"\nfile = \"a.lean\"\n",
        "schema_version = 1\n[other]\n[[units]]\nid = \"a\"\nfile = \"a.lean\"\n",
        "schema_version = 1\n[[other]]\n[[units]]\nid = \"a\"\nfile = \"a.lean\"\n",
        "schema_version = 1\n[header]\n[header]\n[[units]]\nid = \"a\"\nfile = \"a.lean\"\n",
        "schema_version = 1\n[header]\nprelude = \"open Nat\"\n[[units]]\nid = \"a\"\nfile = \"a.lean\"\n",
        "schema_version = 1\n[header]\nfoo.bar = \"x\"\n[[units]]\nid = \"a\"\nfile = \"a.lean\"\n",
        "schema_version = 1\n[header]\nimports = { a = 1 }\n[[units]]\nid = \"a\"\nfile = \"a.lean\"\n",
        "schema_version = 1\n[[units]]\nid = 'a'\nfile = \"a.lean\"\n",
        "schema_version = 1\n[[units]]\nid = \"a\"\nfile = \"a.lean\" trailing\n",
        "schema_version = 1\n[[units]]\nid = \"a\"\nfile = \"a.lean\"\r",
        "schema_version = 1\n[[units]]\nid = \"a\"\nfile = \"a.lean\"\n[[units]]\nid = \"a\"\nfile = \"b.lean\"\n",
    ] {
        assert!(
            parse_problem_manifest(bad.as_bytes()).is_err(),
            "expected rejection for:\n{bad}"
        );
    }
    assert!(parse_problem_manifest(b"schema_version = 1\0").is_err());
    assert!(matches!(
        parse_problem_manifest(&vec![b' '; MAX_MANIFEST_BYTES + 1]),
        Err(ProblemError::LimitExceeded { .. })
    ));

    for opt in [
        "debug.skipKernelTC=true",
        "sat.solver=cadical",
        "unknown.option=true",
        "maxHeartbeats=0",
        "maxHeartbeats=10000001",
        "autoImplicit=yes",
        "noequals",
    ] {
        assert!(
            LeanOption::parse_whitelisted(opt).is_err(),
            "expected option '{opt}' rejected"
        );
    }

    for bad_path in [
        "../escape.lean",
        "/abs/path.lean",
        "plain.txt",
        "sub\\win.lean",
        "./dot.lean",
        "",
    ] {
        let toml = format!("schema_version = 1\n[[units]]\nid = \"u\"\nfile = \"{bad_path}\"\n");
        assert!(
            parse_problem_manifest(toml.as_bytes()).is_err(),
            "expected path '{bad_path}' rejected"
        );
    }

    let mut many = String::from("schema_version = 1\n");
    for i in 0..=MAX_PROBLEM_UNITS {
        many.push_str(&format!("[[units]]\nid = \"u{i}\"\nfile = \"u{i}.lean\"\n"));
    }
    assert!(matches!(
        parse_problem_manifest(many.as_bytes()),
        Err(ProblemError::LimitExceeded { .. })
    ));
}

#[cfg(unix)]
#[test]
fn load_dir_rejects_symlinks_at_every_level() {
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
    assert!(ProblemSnapshot::load_dir(&d1).is_err());

    let d2 = dir.0.join("d2");
    fs::create_dir(&d2).unwrap();
    fs::write(
        d2.join("problem.toml"),
        "schema_version = 1\n[[units]]\nid = \"u1\"\nfile = \"sub/real.lean\"\n",
    )
    .unwrap();
    symlink(&target.0, d2.join("sub")).unwrap();
    assert!(ProblemSnapshot::load_dir(&d2).is_err());

    let d3 = dir.0.join("d3");
    fs::create_dir(&d3).unwrap();
    fs::write(
        target.0.join("real.toml"),
        "schema_version = 1\n[[units]]\nid = \"u1\"\nfile = \"u1.lean\"\n",
    )
    .unwrap();
    fs::write(d3.join("u1.lean"), "def y := 2\n").unwrap();
    symlink(target.0.join("real.toml"), d3.join("problem.toml")).unwrap();
    assert!(ProblemSnapshot::load_dir(&d3).is_err());

    let link_root = dir.0.join("root-link");
    symlink(&d3, &link_root).unwrap();
    assert!(ProblemSnapshot::load_dir(&link_root).is_err());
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
            .map(|i| ProblemUnit {
                id: UnitId::new(format!("u{i}")).unwrap(),
                relative_path: None,
                source: u_src.clone(),
            })
            .collect();
        if extra {
            units.push(ProblemUnit {
                id: UnitId::new("u4").unwrap(),
                relative_path: None,
                source: NormalizedSource::ingest_unit_bytes(b"a").unwrap(),
            });
        }
        units
    };
    assert!(ProblemSnapshot::from_parts(ProblemHeader::default(), make_units(false)).is_ok());
    assert!(matches!(
        ProblemSnapshot::from_parts(ProblemHeader::default(), make_units(true)),
        Err(ProblemError::LimitExceeded {
            found,
            max,
            ..
        }) if found == MAX_PROBLEM_BYTES + 1 && max == MAX_PROBLEM_BYTES
    ));
}

#[test]
fn synthetic_diagnostic_attribution_and_truncation_cap() {
    let header = ProblemHeader::new(vec!["Init".into()], vec![], None).unwrap();
    let snap = ProblemSnapshot::from_parts(
        header,
        vec![
            ProblemUnit {
                id: UnitId::new("u1").unwrap(),
                relative_path: None,
                source: NormalizedSource::ingest_unit_bytes(b"theorem a : True := by\n").unwrap(),
            },
            ProblemUnit {
                id: UnitId::new("u2").unwrap(),
                relative_path: None,
                source: NormalizedSource::ingest_unit_bytes(b"theorem b : True := trivial\n")
                    .unwrap(),
            },
        ],
    )
    .unwrap();
    let asm = assemble_problem(&snap).unwrap();

    let hdr_range = ByteRange::new(
        asm.header_sentinel_range().start(),
        asm.header_sentinel_range().start() + 7,
    )
    .unwrap();
    assert!(matches!(
        asm.attribute_virtual_range(hdr_range).unwrap(),
        DiagnosticOwner::Header { .. }
    ));

    let sep_pos = asm.text().find("section _krino_sep").unwrap();
    let sep_range = ByteRange::new(sep_pos, sep_pos + 7).unwrap();
    match asm.attribute_virtual_range(sep_range).unwrap() {
        DiagnosticOwner::Unit { range, attribution } => {
            assert_eq!(range.unit.as_str(), "u1");
            assert_eq!(
                range.range,
                ByteRange::point(asm.unit_bounds()[0].unit_byte_len)
            );
            assert_eq!(
                attribution,
                SyntheticAttribution::AttachedToPrecedingUnitEnd
            );
        }
        other => panic!("expected AttachedToPrecedingUnitEnd, got {other:?}"),
    }

    let u2_bounds = &asm.unit_bounds()[1];
    let u2_range = ByteRange::new(
        u2_bounds.unit_virtual_range.start(),
        u2_bounds.unit_virtual_range.start() + 7,
    )
    .unwrap();
    assert!(matches!(
        asm.attribute_virtual_range(u2_range).unwrap(),
        DiagnosticOwner::Unit {
            attribution: SyntheticAttribution::Exact,
            ..
        }
    ));

    let cross = ByteRange::new(
        asm.unit_bounds()[0].unit_virtual_range.start(),
        u2_bounds.unit_virtual_range.start() + 5,
    )
    .unwrap();
    assert!(matches!(
        asm.attribute_virtual_range(cross).unwrap(),
        DiagnosticOwner::CrossBoundary { touched_units, .. } if touched_units.len() == 2
    ));

    let u1_lsp = asm
        .index()
        .source()
        .utf8_range_to_lsp_strict(
            ByteRange::new(
                asm.unit_bounds()[0].unit_virtual_range.start(),
                asm.unit_bounds()[0].unit_virtual_range.start() + 7,
            )
            .unwrap(),
        )
        .unwrap();
    let total_diags = MAX_DIAGNOSTICS_PER_UNIT + 26;
    let notif = PublishDiagnosticsNotification {
        uri: "file:///p.lean".into(),
        version: Some(3),
        diagnostics: (0..total_diags)
            .map(|i| RawLspDiagnostic {
                range: u1_lsp,
                full_range: None,
                severity: Some(1),
                message: format!("err {i}"),
                is_silent: None,
                lean_tags: vec![],
            })
            .collect(),
    };
    let batch = attribute_diagnostics(&asm, &notif);
    assert_eq!(batch.version, Some(3));
    assert_eq!(batch.diagnostics.len(), MAX_DIAGNOSTICS_PER_UNIT);
    assert_eq!(batch.truncated_units.get("u1"), Some(&total_diags));
}

#[test]
fn bounded_json_and_lsp_framing_enforce_caps() {
    let val = parse_json_bytes(br#"{"emoji":"\uD83D\uDE00","n":-42,"ok":true}"#).unwrap();
    assert_eq!(val.get("emoji").and_then(JsonValue::as_str), Some("😀"));
    assert_eq!(val.get("n").and_then(JsonValue::as_i64), Some(-42));
    assert_eq!(
        parse_json_bytes(val.to_json_string().as_bytes()).unwrap(),
        val
    );

    assert!(matches!(
        parse_json_bytes(br#"{"version":1,"version":2}"#),
        Err(JsonError::DuplicateKey { key }) if key == "version"
    ));

    let ok64 = format!("{}{}", "[".repeat(64), "]".repeat(64));
    assert!(parse_json_bytes(ok64.as_bytes()).is_ok());
    let bad65 = format!("{}{}", "[".repeat(65), "]".repeat(65));
    assert!(matches!(
        parse_json_bytes(bad65.as_bytes()),
        Err(JsonError::DepthExceeded { max_depth: 64 })
    ));

    let tiny = JsonLimits {
        max_bytes: 1024,
        max_depth: 8,
        max_string_bytes: 8,
    };
    assert!(parse_json_bytes_with_limits(br#""12345678""#, tiny).is_ok());
    assert!(matches!(
        parse_json_bytes_with_limits(br#""123456789""#, tiny),
        Err(JsonError::StringTooLong { .. })
    ));

    let msg1 = jobj(vec![
        ("jsonrpc", JsonValue::String("2.0".into())),
        ("id", JsonValue::int(1)),
    ]);
    let msg2 = jobj(vec![
        ("jsonrpc", JsonValue::String("2.0".into())),
        ("method", JsonValue::String("initialized".into())),
    ]);
    let mut wire = Vec::new();
    write_lsp_frame(&mut wire, &msg1).unwrap();
    write_lsp_frame(&mut wire, &msg2).unwrap();
    let mut cur = Cursor::new(wire);
    assert_eq!(read_lsp_frame(&mut cur).unwrap().unwrap(), msg1);
    assert_eq!(read_lsp_frame(&mut cur).unwrap().unwrap(), msg2);
    assert_eq!(read_lsp_frame(&mut cur).unwrap(), None);

    let mut big = Cursor::new(b"Content-Length: 2000\r\n\r\n".to_vec());
    assert!(matches!(
        read_lsp_frame_with_limits(&mut big, tiny),
        Err(LspError::FrameTooLarge { .. })
    ));
    let mut dup = Cursor::new(b"Content-Length: 2\r\nContent-Length: 2\r\n\r\n{}".to_vec());
    assert!(matches!(
        read_lsp_frame(&mut dup),
        Err(LspError::DuplicateContentLength)
    ));

    let diag_no_ver = parse_publish_diagnostics(&jobj(vec![
        ("uri", JsonValue::String("file:///a.lean".into())),
        ("diagnostics", JsonValue::Array(vec![])),
    ]))
    .unwrap();
    assert_eq!(diag_no_ver.version, None);
    let prog_no_ver = parse_file_progress(&jobj(vec![
        (
            "textDocument",
            jobj(vec![("uri", JsonValue::String("file:///a.lean".into()))]),
        ),
        ("processing", JsonValue::Array(vec![])),
    ]))
    .unwrap();
    assert_eq!(prog_no_ver.version, None);
}
