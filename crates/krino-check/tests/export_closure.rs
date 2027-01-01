#![forbid(unsafe_code)]

//! Streaming export format 3.1.0 body and dependency-closure validation tests.

use std::collections::BTreeSet;
use std::io::{self, BufRead, BufReader, Cursor, Read};

use krino_check::export::{
    ALL_EXPORT_ERROR_KINDS, ExportError, ExportErrorKind, ExportLimits, ValidatedExport,
    parse_export_stream, validate_export_stream,
};
use krino_check::header::{HeaderErrorKind, parse_and_verify_header_line};
use krino_check::sha256::sha256;
use krino_check::whitelist::{
    EXPORTER_NAME, EXPORTER_VERSION, ExportHeader, FORMAT_VERSION, LEAN_GITHASH, LEAN_VERSION,
};

fn header_line() -> String {
    format!(
        "{{\"meta\":{{\"exporter\":{{\"name\":\"{EXPORTER_NAME}\",\"version\":\"{EXPORTER_VERSION}\"}},\
         \"format\":{{\"version\":\"{FORMAT_VERSION}\"}},\
         \"lean\":{{\"version\":\"{LEAN_VERSION}\",\"githash\":\"{LEAN_GITHASH}\"}}}}}}\n"
    )
}

fn export_with(lines: &[&str]) -> String {
    let mut out = header_line();
    for line in lines {
        out.push_str(line);
        out.push('\n');
    }
    out
}

fn run_both_modes(
    data: &[u8],
    targets: &[&str],
    limits: ExportLimits,
) -> Result<ValidatedExport, ExportError> {
    let mut r_val = BufReader::new(Cursor::new(data));
    let validated = validate_export_stream(&mut r_val, targets, limits);
    let mut r_parse = BufReader::new(Cursor::new(data));
    let parsed = parse_export_stream(&mut r_parse, targets, limits);
    match (validated, parsed) {
        (Ok(v), Ok(p)) => {
            assert_eq!(p.summary(), &v, "validate vs parse summary mismatch");
            Ok(v)
        }
        (Err(e1), Err(e2)) => {
            assert_eq!(e1, e2, "validate vs parse error mismatch");
            Err(e1)
        }
        (v, p) => panic!(
            "validate vs parse mode divergence: {v:?} / {:?}",
            p.map(|x| x.summary().clone())
        ),
    }
}

fn run(data: &[u8], targets: &[&str]) -> Result<ValidatedExport, ExportErrorKind> {
    run_both_modes(data, targets, ExportLimits::default()).map_err(|e| e.kind())
}

#[test]
fn validates_all_format_3_1_0_record_and_declaration_kinds() {
    let data = export_with(&[
        // Names: 1=u, 2=Nat, 3=Nat.zero, 4=Nat.rec, 5=Char, 6=Char.ofNat,
        // 7=String, 8=String.ofList, 9=Quot, 10=Quot.mk, 11=Quot.lift, 12=Quot.ind,
        // 13=Ax, 14=Def1, 15=Def2, 16=Def3, 17=Opq, 18=_private, 19=_private.M,
        // 20=_private.M.0, 21=_private.M.0.Thm, 22=Box, 23=Box.mk
        r#"{"in":1,"str":{"pre":0,"str":"u"}}"#,
        r#"{"in":2,"str":{"pre":0,"str":"Nat"}}"#,
        r#"{"in":3,"str":{"pre":2,"str":"zero"}}"#,
        r#"{"in":4,"str":{"pre":2,"str":"rec"}}"#,
        r#"{"in":5,"str":{"pre":0,"str":"Char"}}"#,
        r#"{"in":6,"str":{"pre":5,"str":"ofNat"}}"#,
        r#"{"in":7,"str":{"pre":0,"str":"String"}}"#,
        r#"{"in":8,"str":{"pre":7,"str":"ofList"}}"#,
        r#"{"in":9,"str":{"pre":0,"str":"Quot"}}"#,
        r#"{"in":10,"str":{"pre":9,"str":"mk"}}"#,
        r#"{"in":11,"str":{"pre":9,"str":"lift"}}"#,
        r#"{"in":12,"str":{"pre":9,"str":"ind"}}"#,
        r#"{"in":13,"str":{"pre":0,"str":"Ax"}}"#,
        r#"{"in":14,"str":{"pre":0,"str":"Def1"}}"#,
        r#"{"in":15,"str":{"pre":0,"str":"Def2"}}"#,
        r#"{"in":16,"str":{"pre":0,"str":"Def3"}}"#,
        r#"{"in":17,"str":{"pre":0,"str":"Opq"}}"#,
        r#"{"in":18,"str":{"pre":0,"str":"_private"}}"#,
        r#"{"in":19,"str":{"pre":18,"str":"M"}}"#,
        r#"{"in":20,"num":{"pre":19,"i":0}}"#,
        r#"{"in":21,"str":{"pre":20,"str":"Thm"}}"#,
        r#"{"in":22,"str":{"pre":0,"str":"Box"}}"#,
        r#"{"in":23,"str":{"pre":22,"str":"mk"}}"#,
        // Levels: 1=succ(0), 2=param(u), 3=max(1,2), 4=imax(0,2)
        r#"{"il":1,"succ":0}"#,
        r#"{"il":2,"param":1}"#,
        r#"{"il":3,"max":[1,2]}"#,
        r#"{"il":4,"imax":[0,2]}"#,
        // Expressions exercising every valid kind and binderInfo
        r#"{"ie":0,"sort":0}"#,
        r#"{"ie":1,"sort":1}"#,
        r#"{"ie":2,"bvar":0}"#,
        r#"{"ie":3,"const":{"name":2,"us":[]}}"#,
        r#"{"ie":4,"const":{"name":3,"us":[]}}"#,
        r#"{"ie":5,"app":{"fn":3,"arg":4}}"#,
        r#"{"ie":6,"lam":{"name":0,"type":0,"body":2,"binderInfo":"default"}}"#,
        r#"{"ie":7,"forallE":{"name":1,"type":1,"body":0,"binderInfo":"implicit"}}"#,
        r#"{"ie":8,"forallE":{"name":0,"type":0,"body":0,"binderInfo":"strictImplicit"}}"#,
        r#"{"ie":9,"lam":{"name":1,"type":0,"body":2,"binderInfo":"instImplicit"}}"#,
        r#"{"ie":10,"letE":{"name":0,"type":0,"value":2,"body":2,"nondep":false}}"#,
        r#"{"ie":11,"letE":{"name":1,"type":0,"value":2,"body":2,"nondep":true}}"#,
        r#"{"ie":12,"natVal":"0"}"#,
        r#"{"ie":13,"natVal":"147573952589676412927"}"#,
        r#"{"ie":14,"strVal":"hello"}"#,
        r#"{"ie":15,"const":{"name":22,"us":[2]}}"#,
        r#"{"ie":16,"proj":{"typeName":22,"idx":0,"struct":2}}"#,
        // Inductive Nat with forward self/ctor/rec refs inside block
        r#"{"inductive":{"types":[{"name":2,"levelParams":[],"type":1,"numParams":0,"numIndices":0,"all":[2],"ctors":[3],"numNested":0,"isRec":false,"isReflexive":false,"isUnsafe":false}],"ctors":[{"name":3,"levelParams":[],"type":3,"induct":2,"cidx":0,"numParams":0,"numFields":0,"isUnsafe":false}],"recs":[{"name":4,"levelParams":[1],"type":5,"all":[2],"numParams":0,"numIndices":0,"numMotives":1,"numMinors":1,"rules":[{"ctor":3,"nfields":0,"rhs":4}],"k":false,"isUnsafe":false}]}}"#,
        // Inductive Box (for proj.typeName)
        r#"{"inductive":{"types":[{"name":22,"levelParams":[1],"type":1,"numParams":0,"numIndices":0,"all":[22],"ctors":[23],"numNested":0,"isRec":false,"isReflexive":false,"isUnsafe":false}],"ctors":[{"name":23,"levelParams":[1],"type":15,"induct":22,"cidx":0,"numParams":0,"numFields":0,"isUnsafe":false}],"recs":[]}}"#,
        // Char.ofNat and String.ofList declarations for strVal
        r#"{"axiom":{"name":6,"levelParams":[],"type":0,"isUnsafe":false}}"#,
        r#"{"axiom":{"name":8,"levelParams":[],"type":0,"isUnsafe":false}}"#,
        // Quot package kinds
        r#"{"quot":{"name":9,"levelParams":[1],"type":0,"kind":"type"}}"#,
        r#"{"quot":{"name":10,"levelParams":[1],"type":0,"kind":"ctor"}}"#,
        r#"{"quot":{"name":11,"levelParams":[1],"type":0,"kind":"lift"}}"#,
        r#"{"quot":{"name":12,"levelParams":[1],"type":0,"kind":"ind"}}"#,
        // Axiom
        r#"{"axiom":{"name":13,"levelParams":[],"type":7,"isUnsafe":false}}"#,
        // Defs exercising all hints variants and `all` pointing to not-yet-declared sibling Def2
        r#"{"def":{"name":14,"levelParams":[],"type":0,"value":12,"hints":"opaque","safety":"safe","all":[14,15]}}"#,
        r#"{"def":{"name":15,"levelParams":[],"type":0,"value":13,"hints":"abbrev","safety":"safe","all":[14,15]}}"#,
        r#"{"def":{"name":16,"levelParams":[],"type":0,"value":14,"hints":{"regular":42},"safety":"safe","all":[16]}}"#,
        // Opaque referencing proj
        r#"{"opaque":{"name":17,"levelParams":[],"type":0,"value":16,"all":[17],"isUnsafe":false}}"#,
        // Theorem with numeric name segment referencing letE and lambdas
        r#"{"thm":{"name":21,"levelParams":[1],"type":8,"value":10,"all":[21]}}"#,
    ]);

    let res = run(data.as_bytes(), &["_private.M.0.Thm", "Def3", "Opq"]).unwrap();
    assert_eq!(res.header, ExportHeader::expected());
    assert_eq!(res.bytes, data.len() as u64);
    assert_eq!(res.sha256, sha256(data.as_bytes()));
    assert_eq!(res.name_count, 23);
    assert_eq!(res.level_count, 4);
    assert_eq!(res.expr_count, 17);
    assert_eq!(res.declaration_count, 14);
    assert_eq!(
        res.lines,
        1 + res.name_count + res.level_count + res.expr_count + res.declaration_count
    );
}

#[test]
fn enforces_implicit_nat_and_string_literal_dependencies_and_rejects_spoofed_names() {
    // 1. natVal declared mid-stream before the declaration line is accepted.
    let nat_ok = export_with(&[
        r#"{"in":1,"str":{"pre":0,"str":"Nat"}}"#,
        r#"{"in":2,"str":{"pre":0,"str":"T"}}"#,
        r#"{"ie":0,"sort":0}"#,
        r#"{"ie":1,"natVal":"42"}"#,
        r#"{"axiom":{"name":1,"levelParams":[],"type":0,"isUnsafe":false}}"#,
        r#"{"thm":{"name":2,"levelParams":[],"type":0,"value":1,"all":[2]}}"#,
    ]);
    assert!(run(nat_ok.as_bytes(), &["T"]).is_ok());

    // 2. natVal without Nat declared fails UndeclaredConstant.
    let nat_missing = export_with(&[
        r#"{"in":1,"str":{"pre":0,"str":"Foo"}}"#,
        r#"{"in":2,"str":{"pre":1,"str":"Nat"}}"#,
        r#"{"in":3,"str":{"pre":0,"str":"T"}}"#,
        r#"{"ie":0,"sort":0}"#,
        r#"{"ie":1,"natVal":"42"}"#,
        // Declaring Foo.Nat does NOT satisfy root Nat!
        r#"{"axiom":{"name":2,"levelParams":[],"type":0,"isUnsafe":false}}"#,
        r#"{"thm":{"name":3,"levelParams":[],"type":0,"value":1,"all":[3]}}"#,
    ]);
    assert_eq!(
        run(nat_missing.as_bytes(), &["T"]),
        Err(ExportErrorKind::UndeclaredConstant)
    );

    // 3. strVal requires BOTH Char.ofNat and String.ofList structurally.
    let str_ok = export_with(&[
        r#"{"in":1,"str":{"pre":0,"str":"Char"}}"#,
        r#"{"in":2,"str":{"pre":1,"str":"ofNat"}}"#,
        r#"{"in":3,"str":{"pre":0,"str":"String"}}"#,
        r#"{"in":4,"str":{"pre":3,"str":"ofList"}}"#,
        r#"{"in":5,"str":{"pre":0,"str":"T"}}"#,
        r#"{"ie":0,"sort":0}"#,
        r#"{"ie":1,"strVal":"hi"}"#,
        r#"{"axiom":{"name":2,"levelParams":[],"type":0,"isUnsafe":false}}"#,
        r#"{"axiom":{"name":4,"levelParams":[],"type":0,"isUnsafe":false}}"#,
        r#"{"thm":{"name":5,"levelParams":[],"type":0,"value":1,"all":[5]}}"#,
    ]);
    assert!(run(str_ok.as_bytes(), &["T"]).is_ok());

    // Missing Char.ofNat.
    let str_no_char = export_with(&[
        r#"{"in":1,"str":{"pre":0,"str":"String"}}"#,
        r#"{"in":2,"str":{"pre":1,"str":"ofList"}}"#,
        r#"{"in":3,"str":{"pre":0,"str":"T"}}"#,
        r#"{"ie":0,"sort":0}"#,
        r#"{"ie":1,"strVal":"hi"}"#,
        r#"{"axiom":{"name":2,"levelParams":[],"type":0,"isUnsafe":false}}"#,
        r#"{"thm":{"name":3,"levelParams":[],"type":0,"value":1,"all":[3]}}"#,
    ]);
    assert_eq!(
        run(str_no_char.as_bytes(), &["T"]),
        Err(ExportErrorKind::UndeclaredConstant)
    );

    // Missing String.ofList.
    let str_no_list = export_with(&[
        r#"{"in":1,"str":{"pre":0,"str":"Char"}}"#,
        r#"{"in":2,"str":{"pre":1,"str":"ofNat"}}"#,
        r#"{"in":3,"str":{"pre":0,"str":"T"}}"#,
        r#"{"ie":0,"sort":0}"#,
        r#"{"ie":1,"strVal":"hi"}"#,
        r#"{"axiom":{"name":2,"levelParams":[],"type":0,"isUnsafe":false}}"#,
        r#"{"thm":{"name":3,"levelParams":[],"type":0,"value":1,"all":[3]}}"#,
    ]);
    assert_eq!(
        run(str_no_list.as_bytes(), &["T"]),
        Err(ExportErrorKind::UndeclaredConstant)
    );

    // Spoofed single-segment "Char.ofNat" and "String.ofList" rejected!
    let str_spoof = export_with(&[
        r#"{"in":1,"str":{"pre":0,"str":"Char.ofNat"}}"#,
        r#"{"in":2,"str":{"pre":0,"str":"String.ofList"}}"#,
        r#"{"in":3,"str":{"pre":0,"str":"T"}}"#,
        r#"{"ie":0,"sort":0}"#,
        r#"{"ie":1,"strVal":"hi"}"#,
        r#"{"axiom":{"name":1,"levelParams":[],"type":0,"isUnsafe":false}}"#,
        r#"{"axiom":{"name":2,"levelParams":[],"type":0,"isUnsafe":false}}"#,
        r#"{"thm":{"name":3,"levelParams":[],"type":0,"value":1,"all":[3]}}"#,
    ]);
    assert_eq!(
        run(str_spoof.as_bytes(), &["T"]),
        Err(ExportErrorKind::UndeclaredConstant)
    );

    // Spoofed single-segment target "Foo.Bar" does not match dotted target "Foo.Bar".
    let target_spoof = export_with(&[
        r#"{"in":1,"str":{"pre":0,"str":"Foo.Bar"}}"#,
        r#"{"ie":0,"sort":0}"#,
        r#"{"axiom":{"name":1,"levelParams":[],"type":0,"isUnsafe":false}}"#,
    ]);
    assert_eq!(
        run(target_spoof.as_bytes(), &["Foo.Bar"]),
        Err(ExportErrorKind::MissingTarget)
    );
}

#[test]
fn enforces_proj_typename_inductive_external_deps_and_exponential_dag_linearity() {
    // proj.typeName must be declared.
    let proj_undeclared = export_with(&[
        r#"{"in":1,"str":{"pre":0,"str":"MissingStruct"}}"#,
        r#"{"in":2,"str":{"pre":0,"str":"T"}}"#,
        r#"{"ie":0,"sort":0}"#,
        r#"{"ie":1,"bvar":0}"#,
        r#"{"ie":2,"proj":{"typeName":1,"idx":0,"struct":1}}"#,
        r#"{"thm":{"name":2,"levelParams":[],"type":0,"value":2,"all":[2]}}"#,
    ]);
    assert_eq!(
        run(proj_undeclared.as_bytes(), &["T"]),
        Err(ExportErrorKind::UndeclaredConstant)
    );

    // Inductive block with missing external constant in constructor type rejected.
    let ind_missing_ext = export_with(&[
        r#"{"in":1,"str":{"pre":0,"str":"Ext"}}"#,
        r#"{"in":2,"str":{"pre":0,"str":"MyInd"}}"#,
        r#"{"in":3,"str":{"pre":2,"str":"mk"}}"#,
        r#"{"ie":0,"sort":0}"#,
        r#"{"ie":1,"const":{"name":1,"us":[]}}"#,
        r#"{"inductive":{"types":[{"name":2,"levelParams":[],"type":0,"numParams":0,"numIndices":0,"all":[2],"ctors":[3],"numNested":0,"isRec":false,"isReflexive":false,"isUnsafe":false}],"ctors":[{"name":3,"levelParams":[],"type":1,"induct":2,"cidx":0,"numParams":0,"numFields":0,"isUnsafe":false}],"recs":[]}}"#,
    ]);
    assert_eq!(
        run(ind_missing_ext.as_bytes(), &["MyInd"]),
        Err(ExportErrorKind::UndeclaredConstant)
    );

    // Exponential DAG (200 shared app levels -> 2^200 tree paths) validates linearly.
    let mut dag = header_line();
    dag.push_str("{\"in\":1,\"str\":{\"pre\":0,\"str\":\"A\"}}\n");
    dag.push_str("{\"in\":2,\"str\":{\"pre\":0,\"str\":\"T\"}}\n");
    dag.push_str("{\"ie\":0,\"sort\":0}\n");
    dag.push_str("{\"axiom\":{\"name\":1,\"levelParams\":[],\"type\":0,\"isUnsafe\":false}}\n");
    dag.push_str("{\"ie\":1,\"const\":{\"name\":1,\"us\":[]}}\n");
    for i in 2..=200u64 {
        let prev = i - 1;
        dag.push_str(&format!(
            "{{\"ie\":{i},\"app\":{{\"fn\":{prev},\"arg\":{prev}}}}}\n"
        ));
    }
    dag.push_str(
        "{\"thm\":{\"name\":2,\"levelParams\":[],\"type\":0,\"value\":200,\"all\":[2]}}\n",
    );
    assert!(run(dag.as_bytes(), &["T"]).is_ok());
}

#[test]
fn rejects_all_body_framing_schema_index_safety_and_target_negatives() {
    let mut hit = BTreeSet::new();
    let mut expect_err = |res: Result<_, ExportErrorKind>, expected: ExportErrorKind, ctx: &str| {
        let err = res.expect_err(ctx);
        assert_eq!(err, expected, "{ctx}");
        hit.insert(err);
    };

    let minimal = export_with(&[
        r#"{"in":1,"str":{"pre":0,"str":"T"}}"#,
        r#"{"ie":0,"sort":0}"#,
        r#"{"axiom":{"name":1,"levelParams":[],"type":0,"isUnsafe":false}}"#,
    ]);

    // Exact max_total_bytes boundary is accepted in both modes.
    let ok = run_both_modes(
        minimal.as_bytes(),
        &["T"],
        ExportLimits {
            max_line_bytes: 4096,
            max_total_bytes: minimal.len() as u64,
        },
    )
    .expect("exact max_total_bytes must be accepted");
    assert_eq!(ok.bytes, minimal.len() as u64);

    // Target errors.
    expect_err(
        run(minimal.as_bytes(), &[]),
        ExportErrorKind::EmptyTargets,
        "empty targets",
    );
    for bad_t in ["", ".T", "T.", "A..B"] {
        expect_err(
            run(minimal.as_bytes(), &[bad_t]),
            ExportErrorKind::InvalidTarget,
            bad_t,
        );
    }
    expect_err(
        run(minimal.as_bytes(), &["T", "T"]),
        ExportErrorKind::DuplicateTarget,
        "dup target",
    );
    expect_err(
        run(minimal.as_bytes(), &["Other"]),
        ExportErrorKind::MissingTarget,
        "missing target",
    );

    // Header errors map cleanly.
    assert_eq!(
        run(b"", &["T"]),
        Err(ExportErrorKind::InvalidHeader(HeaderErrorKind::EmptyInput))
    );

    // Empty export (header only, and header + table records without declarations).
    expect_err(
        run(header_line().as_bytes(), &["T"]),
        ExportErrorKind::EmptyExport,
        "header only",
    );
    let no_decls = export_with(&[
        r#"{"in":1,"str":{"pre":0,"str":"T"}}"#,
        r#"{"ie":0,"sort":0}"#,
    ]);
    expect_err(
        run(no_decls.as_bytes(), &["T"]),
        ExportErrorKind::EmptyExport,
        "no decls",
    );

    // Framing and limits.
    let missing_nl = minimal.trim_end_matches('\n');
    expect_err(
        run(missing_nl.as_bytes(), &["T"]),
        ExportErrorKind::MissingNewline,
        "missing newline",
    );
    let with_cr = format!(
        "{}{}\r\n",
        header_line(),
        r#"{"in":1,"str":{"pre":0,"str":"T"}}"#
    );
    expect_err(
        run(with_cr.as_bytes(), &["T"]),
        ExportErrorKind::CarriageReturn,
        "cr in body",
    );
    let mut bad_utf8 = header_line().into_bytes();
    bad_utf8.extend_from_slice(b"\xff\xfe\n");
    expect_err(
        run(&bad_utf8, &["T"]),
        ExportErrorKind::InvalidUtf8,
        "invalid utf8",
    );
    let blank_line = format!(
        "{}\n{}",
        header_line(),
        "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"T\"}}\n"
    );
    expect_err(
        run(blank_line.as_bytes(), &["T"]),
        ExportErrorKind::EmptyLine,
        "blank line",
    );

    expect_err(
        run_both_modes(
            minimal.as_bytes(),
            &["T"],
            ExportLimits {
                max_line_bytes: 10,
                max_total_bytes: 1024 * 1024,
            },
        )
        .map_err(|e| e.kind()),
        ExportErrorKind::LineTooLong,
        "line too long",
    );

    for cap in [10u64, (minimal.len() - 1) as u64] {
        expect_err(
            run_both_modes(
                minimal.as_bytes(),
                &["T"],
                ExportLimits {
                    max_line_bytes: 4096,
                    max_total_bytes: cap,
                },
            )
            .map_err(|e| e.kind()),
            ExportErrorKind::TotalSizeExceeded,
            "total cap",
        );
    }

    // Second-line meta, JSON errors, schema, indices, mdata, safety, duplicates, inductive edges.
    let cases: &[(&[&str], ExportErrorKind)] = &[
        (&[r#"{"meta":{}}"#], ExportErrorKind::UnexpectedMeta),
        (&[r#"{"in":1,}"#], ExportErrorKind::MalformedJson),
        (
            &[r#"{"in":1,"str":{"pre":0,"str":"\x41"}}"#],
            ExportErrorKind::InvalidEscape,
        ),
        (
            &[r#"{"in":1,"str":{"pre":0,"str":"\uD800"}}"#],
            ExportErrorKind::LoneSurrogate,
        ),
        (&[r#"{"in":1} {}"#], ExportErrorKind::TrailingContent),
        (&[r#"[]"#], ExportErrorKind::NotAnObject),
        (&[r#"{"in":1,"in":1}"#], ExportErrorKind::DuplicateKey),
        (&[r#"{"unknown":{}}"#], ExportErrorKind::UnknownRecordKind),
        (
            &[r#"{"in":0,"str":{"pre":0,"str":"A"}}"#],
            ExportErrorKind::DuplicateIndex,
        ),
        (
            &[
                r#"{"in":1,"str":{"pre":0,"str":"A"}}"#,
                r#"{"in":1,"str":{"pre":0,"str":"B"}}"#,
            ],
            ExportErrorKind::DuplicateIndex,
        ),
        (
            &[r#"{"in":2,"str":{"pre":0,"str":"A"}}"#],
            ExportErrorKind::NonSequentialIndex,
        ),
        (
            &[r#"{"in":1,"str":{"pre":1,"str":"A"}}"#],
            ExportErrorKind::DanglingIndex,
        ),
        (&[r#"{"il":0,"succ":0}"#], ExportErrorKind::DuplicateIndex),
        (
            &[r#"{"il":2,"succ":0}"#],
            ExportErrorKind::NonSequentialIndex,
        ),
        (&[r#"{"il":1,"succ":1}"#], ExportErrorKind::DanglingIndex),
        // il max/imax wrong array lengths & anonymous param
        (&[r#"{"il":1,"max":[0]}"#], ExportErrorKind::InvalidSchema),
        (
            &[r#"{"il":1,"max":[0,0,0]}"#],
            ExportErrorKind::InvalidSchema,
        ),
        (&[r#"{"il":1,"param":0}"#], ExportErrorKind::InvalidSchema),
        (
            &[r#"{"ie":1,"bvar":0}"#],
            ExportErrorKind::NonSequentialIndex,
        ),
        (
            &[r#"{"ie":0,"bvar":0}"#, r#"{"ie":0,"bvar":0}"#],
            ExportErrorKind::DuplicateIndex,
        ),
        (&[r#"{"ie":0,"sort":1}"#], ExportErrorKind::DanglingIndex),
        (
            &[r#"{"ie":0,"app":{"fn":0,"arg":0}}"#],
            ExportErrorKind::DanglingIndex,
        ),
        // Anonymous index 0 on const.name and proj.typeName rejected.
        (
            &[r#"{"ie":0,"const":{"name":0,"us":[]}}"#],
            ExportErrorKind::InvalidSchema,
        ),
        (
            &[
                r#"{"ie":0,"bvar":0}"#,
                r#"{"ie":1,"proj":{"typeName":0,"idx":0,"struct":0}}"#,
            ],
            ExportErrorKind::InvalidSchema,
        ),
        // Invalid lam.binderInfo
        (
            &[
                r#"{"ie":0,"sort":0}"#,
                r#"{"ie":1,"lam":{"name":0,"type":0,"body":0,"binderInfo":"bogus"}}"#,
            ],
            ExportErrorKind::InvalidSchema,
        ),
        (
            &[r#"{"ie":0,"mdata":{"data":{},"expr":0}}"#],
            ExportErrorKind::UnsupportedMData,
        ),
        // Malformed natVal
        (&[r#"{"ie":0,"natVal":""}"#], ExportErrorKind::InvalidSchema),
        (
            &[r#"{"ie":0,"natVal":"-1"}"#],
            ExportErrorKind::InvalidSchema,
        ),
        (
            &[r#"{"ie":0,"natVal":"01"}"#],
            ExportErrorKind::InvalidSchema,
        ),
        (
            &[r#"{"ie":0,"natVal":"1a"}"#],
            ExportErrorKind::InvalidSchema,
        ),
        // Invalid quot.kind and def.hints
        (
            &[
                r#"{"in":1,"str":{"pre":0,"str":"T"}}"#,
                r#"{"ie":0,"sort":0}"#,
                r#"{"quot":{"name":1,"levelParams":[],"type":0,"kind":"bogus"}}"#,
            ],
            ExportErrorKind::InvalidSchema,
        ),
        (
            &[
                r#"{"in":1,"str":{"pre":0,"str":"T"}}"#,
                r#"{"ie":0,"sort":0}"#,
                r#"{"def":{"name":1,"levelParams":[],"type":0,"value":0,"hints":"bogus","safety":"safe","all":[1]}}"#,
            ],
            ExportErrorKind::InvalidSchema,
        ),
        (
            &[
                r#"{"in":1,"str":{"pre":0,"str":"T"}}"#,
                r#"{"ie":0,"sort":0}"#,
                r#"{"def":{"name":1,"levelParams":[],"type":0,"value":0,"hints":{"regular":-1},"safety":"safe","all":[1]}}"#,
            ],
            ExportErrorKind::InvalidSchema,
        ),
        // Unsafe / partial declarations
        (
            &[
                r#"{"in":1,"str":{"pre":0,"str":"T"}}"#,
                r#"{"ie":0,"sort":0}"#,
                r#"{"axiom":{"name":1,"levelParams":[],"type":0,"isUnsafe":true}}"#,
            ],
            ExportErrorKind::UnsafeDeclaration,
        ),
        (
            &[
                r#"{"in":1,"str":{"pre":0,"str":"T"}}"#,
                r#"{"ie":0,"sort":0}"#,
                r#"{"opaque":{"name":1,"levelParams":[],"type":0,"value":0,"all":[1],"isUnsafe":true}}"#,
            ],
            ExportErrorKind::UnsafeDeclaration,
        ),
        (
            &[
                r#"{"in":1,"str":{"pre":0,"str":"T"}}"#,
                r#"{"ie":0,"sort":0}"#,
                r#"{"def":{"name":1,"levelParams":[],"type":0,"value":0,"hints":"opaque","safety":"unsafe","all":[1]}}"#,
            ],
            ExportErrorKind::UnsafeDeclaration,
        ),
        (
            &[
                r#"{"in":1,"str":{"pre":0,"str":"T"}}"#,
                r#"{"ie":0,"sort":0}"#,
                r#"{"def":{"name":1,"levelParams":[],"type":0,"value":0,"hints":"opaque","safety":"partial","all":[1]}}"#,
            ],
            ExportErrorKind::UnsafeDeclaration,
        ),
        (
            &[
                r#"{"in":1,"str":{"pre":0,"str":"T"}}"#,
                r#"{"ie":0,"sort":0}"#,
                r#"{"def":{"name":1,"levelParams":[],"type":0,"value":0,"hints":"opaque","safety":"bogus","all":[1]}}"#,
            ],
            ExportErrorKind::InvalidSchema,
        ),
        // Out-of-range name index in `thm.all` rejected.
        (
            &[
                r#"{"in":1,"str":{"pre":0,"str":"T"}}"#,
                r#"{"ie":0,"sort":0}"#,
                r#"{"thm":{"name":1,"levelParams":[],"type":0,"value":0,"all":[99]}}"#,
            ],
            ExportErrorKind::DanglingIndex,
        ),
        // Duplicate declaration (same index and duplicate structural name index).
        (
            &[
                r#"{"in":1,"str":{"pre":0,"str":"T"}}"#,
                r#"{"ie":0,"sort":0}"#,
                r#"{"axiom":{"name":1,"levelParams":[],"type":0,"isUnsafe":false}}"#,
                r#"{"axiom":{"name":1,"levelParams":[],"type":0,"isUnsafe":false}}"#,
            ],
            ExportErrorKind::DuplicateDeclaration,
        ),
        (
            &[
                r#"{"in":1,"str":{"pre":0,"str":"T"}}"#,
                r#"{"in":2,"str":{"pre":0,"str":"T"}}"#,
                r#"{"ie":0,"sort":0}"#,
                r#"{"axiom":{"name":1,"levelParams":[],"type":0,"isUnsafe":false}}"#,
                r#"{"axiom":{"name":2,"levelParams":[],"type":0,"isUnsafe":false}}"#,
            ],
            ExportErrorKind::DuplicateDeclaration,
        ),
        // Inductive negatives: empty types, unsafe type/ctor/rec, duplicate name in block, undeclared rule ctor & rhs.
        (
            &[r#"{"inductive":{"types":[],"ctors":[],"recs":[]}}"#],
            ExportErrorKind::InvalidSchema,
        ),
        (
            &[
                r#"{"in":1,"str":{"pre":0,"str":"T"}}"#,
                r#"{"ie":0,"sort":0}"#,
                r#"{"inductive":{"types":[{"name":1,"levelParams":[],"type":0,"numParams":0,"numIndices":0,"all":[1],"ctors":[],"numNested":0,"isRec":false,"isReflexive":false,"isUnsafe":true}],"ctors":[],"recs":[]}}"#,
            ],
            ExportErrorKind::UnsafeDeclaration,
        ),
        (
            &[
                r#"{"in":1,"str":{"pre":0,"str":"T"}}"#,
                r#"{"in":2,"str":{"pre":1,"str":"mk"}}"#,
                r#"{"ie":0,"sort":0}"#,
                r#"{"inductive":{"types":[{"name":1,"levelParams":[],"type":0,"numParams":0,"numIndices":0,"all":[1],"ctors":[2],"numNested":0,"isRec":false,"isReflexive":false,"isUnsafe":false}],"ctors":[{"name":2,"levelParams":[],"type":0,"induct":1,"cidx":0,"numParams":0,"numFields":0,"isUnsafe":true}],"recs":[]}}"#,
            ],
            ExportErrorKind::UnsafeDeclaration,
        ),
        (
            &[
                r#"{"in":1,"str":{"pre":0,"str":"T"}}"#,
                r#"{"in":2,"str":{"pre":1,"str":"rec"}}"#,
                r#"{"ie":0,"sort":0}"#,
                r#"{"inductive":{"types":[{"name":1,"levelParams":[],"type":0,"numParams":0,"numIndices":0,"all":[1],"ctors":[],"numNested":0,"isRec":false,"isReflexive":false,"isUnsafe":false}],"ctors":[],"recs":[{"name":2,"levelParams":[],"type":0,"all":[1],"numParams":0,"numIndices":0,"numMotives":1,"numMinors":0,"rules":[],"k":false,"isUnsafe":true}]}}"#,
            ],
            ExportErrorKind::UnsafeDeclaration,
        ),
        (
            &[
                r#"{"in":1,"str":{"pre":0,"str":"T"}}"#,
                r#"{"ie":0,"sort":0}"#,
                r#"{"inductive":{"types":[{"name":1,"levelParams":[],"type":0,"numParams":0,"numIndices":0,"all":[1],"ctors":[1],"numNested":0,"isRec":false,"isReflexive":false,"isUnsafe":false}],"ctors":[{"name":1,"levelParams":[],"type":0,"induct":1,"cidx":0,"numParams":0,"numFields":0,"isUnsafe":false}],"recs":[]}}"#,
            ],
            ExportErrorKind::DuplicateDeclaration,
        ),
        (
            &[
                r#"{"in":1,"str":{"pre":0,"str":"T"}}"#,
                r#"{"in":2,"str":{"pre":1,"str":"rec"}}"#,
                r#"{"in":3,"str":{"pre":0,"str":"MissingCtor"}}"#,
                r#"{"ie":0,"sort":0}"#,
                r#"{"inductive":{"types":[{"name":1,"levelParams":[],"type":0,"numParams":0,"numIndices":0,"all":[1],"ctors":[],"numNested":0,"isRec":false,"isReflexive":false,"isUnsafe":false}],"ctors":[],"recs":[{"name":2,"levelParams":[],"type":0,"all":[1],"numParams":0,"numIndices":0,"numMotives":1,"numMinors":1,"rules":[{"ctor":3,"nfields":0,"rhs":0}],"k":false,"isUnsafe":false}]}}"#,
            ],
            ExportErrorKind::UndeclaredConstant,
        ),
        (
            &[
                r#"{"in":1,"str":{"pre":0,"str":"T"}}"#,
                r#"{"in":2,"str":{"pre":1,"str":"mk"}}"#,
                r#"{"in":3,"str":{"pre":1,"str":"rec"}}"#,
                r#"{"in":4,"str":{"pre":0,"str":"MissingRhs"}}"#,
                r#"{"ie":0,"sort":0}"#,
                r#"{"ie":1,"const":{"name":4,"us":[]}}"#,
                r#"{"inductive":{"types":[{"name":1,"levelParams":[],"type":0,"numParams":0,"numIndices":0,"all":[1],"ctors":[2],"numNested":0,"isRec":false,"isReflexive":false,"isUnsafe":false}],"ctors":[{"name":2,"levelParams":[],"type":0,"induct":1,"cidx":0,"numParams":0,"numFields":0,"isUnsafe":false}],"recs":[{"name":3,"levelParams":[],"type":0,"all":[1],"numParams":0,"numIndices":0,"numMotives":1,"numMinors":1,"rules":[{"ctor":2,"nfields":0,"rhs":1}],"k":false,"isUnsafe":false}]}}"#,
            ],
            ExportErrorKind::UndeclaredConstant,
        ),
    ];

    for &(lines, expected) in cases {
        let data = export_with(lines);
        expect_err(
            run(data.as_bytes(), &["T"]),
            expected,
            &format!("for body lines {lines:?}"),
        );
    }

    // NestingTooDeep (> 32) in body.
    let deep = format!("{}{}0{}\n", header_line(), "[".repeat(33), "]".repeat(33));
    expect_err(
        run(deep.as_bytes(), &["T"]),
        ExportErrorKind::NestingTooDeep,
        "nesting too deep",
    );

    // IoError mid-body.
    struct FailAfterHeader(Vec<u8>, usize);
    impl Read for FailAfterHeader {
        fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
            if self.1 < self.0.len() {
                let n = buf.len().min(self.0.len() - self.1);
                buf[..n].copy_from_slice(&self.0[self.1..self.1 + n]);
                self.1 += n;
                Ok(n)
            } else {
                Err(io::Error::other("simulated body read failure"))
            }
        }
    }
    let mut failing = BufReader::new(FailAfterHeader(header_line().into_bytes(), 0));
    let err_v = validate_export_stream(&mut failing, &["T"], ExportLimits::default()).unwrap_err();
    let mut failing_p = BufReader::new(FailAfterHeader(header_line().into_bytes(), 0));
    let err_p = parse_export_stream(&mut failing_p, &["T"], ExportLimits::default()).unwrap_err();
    assert_eq!(err_v, err_p);
    expect_err(Err(err_v.kind()), ExportErrorKind::IoError, "io error");

    // ALL_EXPORT_ERROR_KINDS has no duplicates and every non-InvalidHeader kind was hit.
    let set: BTreeSet<_> = ALL_EXPORT_ERROR_KINDS.iter().copied().collect();
    assert_eq!(set.len(), ALL_EXPORT_ERROR_KINDS.len());
    let expected_non_header: BTreeSet<_> = ALL_EXPORT_ERROR_KINDS
        .iter()
        .copied()
        .filter(|k| !matches!(k, ExportErrorKind::InvalidHeader(_)))
        .collect();
    assert_eq!(
        hit, expected_non_header,
        "every non-InvalidHeader ExportErrorKind must be covered"
    );
}

#[test]
fn enforces_unambiguous_targets_control_chars_and_decl_undeclared_refs() {
    // 1. Unambiguous target resolution: decimal segments resolve ONLY to Name.num, never Name.str.
    // (a) Only string-segment `_private.M.«0».foo` is declared -> target `_private.M.0.foo` fails.
    let only_str_zero = export_with(&[
        r#"{"in":1,"str":{"pre":0,"str":"_private"}}"#,
        r#"{"in":2,"str":{"pre":1,"str":"M"}}"#,
        r#"{"in":3,"str":{"pre":2,"str":"0"}}"#,
        r#"{"in":4,"str":{"pre":3,"str":"foo"}}"#,
        r#"{"ie":0,"sort":0}"#,
        r#"{"axiom":{"name":4,"levelParams":[],"type":0,"isUnsafe":false}}"#,
    ]);
    let err = run_both_modes(
        only_str_zero.as_bytes(),
        &["_private.M.0.foo"],
        ExportLimits::default(),
    )
    .unwrap_err();
    assert_eq!(err.kind(), ExportErrorKind::MissingTarget);
    assert!(err.message().contains("_private.M.0.foo"));

    // (b) Both string `"0"` and numeric `0` exist in the name table.
    let both_only_str_decl = export_with(&[
        r#"{"in":1,"str":{"pre":0,"str":"_private"}}"#,
        r#"{"in":2,"str":{"pre":1,"str":"M"}}"#,
        r#"{"in":3,"str":{"pre":2,"str":"0"}}"#,
        r#"{"in":4,"str":{"pre":3,"str":"foo"}}"#,
        r#"{"in":5,"num":{"pre":2,"i":0}}"#,
        r#"{"in":6,"str":{"pre":5,"str":"foo"}}"#,
        r#"{"ie":0,"sort":0}"#,
        r#"{"axiom":{"name":4,"levelParams":[],"type":0,"isUnsafe":false}}"#,
    ]);
    assert_eq!(
        run(both_only_str_decl.as_bytes(), &["_private.M.0.foo"]),
        Err(ExportErrorKind::MissingTarget)
    );

    let both_num_decl = export_with(&[
        r#"{"in":1,"str":{"pre":0,"str":"_private"}}"#,
        r#"{"in":2,"str":{"pre":1,"str":"M"}}"#,
        r#"{"in":3,"str":{"pre":2,"str":"0"}}"#,
        r#"{"in":4,"str":{"pre":3,"str":"foo"}}"#,
        r#"{"in":5,"num":{"pre":2,"i":0}}"#,
        r#"{"in":6,"str":{"pre":5,"str":"foo"}}"#,
        r#"{"ie":0,"sort":0}"#,
        r#"{"axiom":{"name":6,"levelParams":[],"type":0,"isUnsafe":false}}"#,
    ]);
    assert!(run(both_num_decl.as_bytes(), &["_private.M.0.foo"]).is_ok());

    let both_decl = export_with(&[
        r#"{"in":1,"str":{"pre":0,"str":"_private"}}"#,
        r#"{"in":2,"str":{"pre":1,"str":"M"}}"#,
        r#"{"in":3,"str":{"pre":2,"str":"0"}}"#,
        r#"{"in":4,"str":{"pre":3,"str":"foo"}}"#,
        r#"{"in":5,"num":{"pre":2,"i":0}}"#,
        r#"{"in":6,"str":{"pre":5,"str":"foo"}}"#,
        r#"{"ie":0,"sort":0}"#,
        r#"{"axiom":{"name":4,"levelParams":[],"type":0,"isUnsafe":false}}"#,
        r#"{"axiom":{"name":6,"levelParams":[],"type":0,"isUnsafe":false}}"#,
    ]);
    assert!(run(both_decl.as_bytes(), &["_private.M.0.foo"]).is_ok());

    // Overflow decimal segment fails MissingTarget cleanly.
    assert_eq!(
        run(
            both_decl.as_bytes(),
            &["_private.M.999999999999999999999999999999.foo"]
        ),
        Err(ExportErrorKind::MissingTarget)
    );

    // 2. Control characters in target names are rejected as InvalidTarget.
    let minimal = export_with(&[
        r#"{"in":1,"str":{"pre":0,"str":"T"}}"#,
        r#"{"ie":0,"sort":0}"#,
        r#"{"axiom":{"name":1,"levelParams":[],"type":0,"isUnsafe":false}}"#,
    ]);
    for bad_t in ["A\0B", "A\nB", "A\tB", "A\x7fB"] {
        let err =
            run_both_modes(minimal.as_bytes(), &[bad_t], ExportLimits::default()).unwrap_err();
        assert_eq!(err.kind(), ExportErrorKind::InvalidTarget, "for {bad_t:?}");
    }

    // 3. Undeclared constant in type/value across def, opaque, thm, axiom, and quot.
    let decl_cases: &[(&str, &str)] = &[
        (
            "def type",
            r#"{"def":{"name":2,"levelParams":[],"type":1,"value":0,"hints":"opaque","safety":"safe","all":[2]}}"#,
        ),
        (
            "def value",
            r#"{"def":{"name":2,"levelParams":[],"type":0,"value":1,"hints":"opaque","safety":"safe","all":[2]}}"#,
        ),
        (
            "opaque type",
            r#"{"opaque":{"name":2,"levelParams":[],"type":1,"value":0,"all":[2],"isUnsafe":false}}"#,
        ),
        (
            "opaque value",
            r#"{"opaque":{"name":2,"levelParams":[],"type":0,"value":1,"all":[2],"isUnsafe":false}}"#,
        ),
        (
            "thm type",
            r#"{"thm":{"name":2,"levelParams":[],"type":1,"value":0,"all":[2]}}"#,
        ),
        (
            "thm value",
            r#"{"thm":{"name":2,"levelParams":[],"type":0,"value":1,"all":[2]}}"#,
        ),
        (
            "axiom type",
            r#"{"axiom":{"name":2,"levelParams":[],"type":1,"isUnsafe":false}}"#,
        ),
        (
            "quot type",
            r#"{"quot":{"name":2,"levelParams":[],"type":1,"kind":"type"}}"#,
        ),
    ];
    for &(label, decl_line) in decl_cases {
        let data = export_with(&[
            r#"{"in":1,"str":{"pre":0,"str":"Missing"}}"#,
            r#"{"in":2,"str":{"pre":0,"str":"T"}}"#,
            r#"{"ie":0,"sort":0}"#,
            r#"{"ie":1,"const":{"name":1,"us":[]}}"#,
            decl_line,
        ]);
        assert_eq!(
            run(data.as_bytes(), &["T"]),
            Err(ExportErrorKind::UndeclaredConstant),
            "expected UndeclaredConstant for {label}"
        );
    }
}

#[test]
fn covers_header_order_mutual_inductives_streaming_io_hints_bounds_and_extra_keys() {
    // 1. Header multi-error extraction order: exporter -> format -> lean.
    let err0 = parse_and_verify_header_line(
        b"{\"meta\":{\"exporter\":{\"name\":1,\"version\":\"3.1.0\"}}}\n",
    )
    .unwrap_err();
    assert_eq!(err0.kind(), HeaderErrorKind::InvalidFieldType);
    let err1 = parse_and_verify_header_line(
        b"{\"meta\":{\"exporter\":{\"name\":1,\"version\":\"3.1.0\"},\"format\":{\"version\":\"3.1.0\"}}}\n",
    )
    .unwrap_err();
    assert_eq!(err1.kind(), HeaderErrorKind::InvalidFieldType);
    let err2 = parse_and_verify_header_line(
        b"{\"meta\":{\"exporter\":{\"name\":\"lean4export\",\"version\":\"3.1.0\"},\"format\":{\"version\":1}}}\n",
    )
    .unwrap_err();
    assert_eq!(err2.kind(), HeaderErrorKind::InvalidFieldType);

    // 2. Positive mutual inductive block (Even and Odd cross-referencing each other).
    let mutual_ind = export_with(&[
        r#"{"in":1,"str":{"pre":0,"str":"Even"}}"#,
        r#"{"in":2,"str":{"pre":0,"str":"Odd"}}"#,
        r#"{"in":3,"str":{"pre":1,"str":"zero"}}"#,
        r#"{"in":4,"str":{"pre":1,"str":"succ"}}"#,
        r#"{"in":5,"str":{"pre":2,"str":"succ"}}"#,
        r#"{"in":6,"str":{"pre":1,"str":"rec"}}"#,
        r#"{"in":7,"str":{"pre":2,"str":"rec"}}"#,
        r#"{"ie":0,"sort":0}"#,
        r#"{"ie":1,"const":{"name":1,"us":[]}}"#,
        r#"{"ie":2,"const":{"name":2,"us":[]}}"#,
        r#"{"ie":3,"forallE":{"name":0,"type":2,"body":1,"binderInfo":"default"}}"#,
        r#"{"ie":4,"forallE":{"name":0,"type":1,"body":2,"binderInfo":"default"}}"#,
        r#"{"inductive":{"types":[{"name":1,"levelParams":[],"type":0,"numParams":0,"numIndices":0,"all":[1,2],"ctors":[3,4],"numNested":0,"isRec":true,"isReflexive":false,"isUnsafe":false},{"name":2,"levelParams":[],"type":0,"numParams":0,"numIndices":0,"all":[1,2],"ctors":[5],"numNested":0,"isRec":true,"isReflexive":false,"isUnsafe":false}],"ctors":[{"name":3,"levelParams":[],"type":1,"induct":1,"cidx":0,"numParams":0,"numFields":0,"isUnsafe":false},{"name":4,"levelParams":[],"type":3,"induct":1,"cidx":1,"numParams":0,"numFields":1,"isUnsafe":false},{"name":5,"levelParams":[],"type":4,"induct":2,"cidx":0,"numParams":0,"numFields":1,"isUnsafe":false}],"recs":[{"name":6,"levelParams":[],"type":1,"all":[1,2],"numParams":0,"numIndices":0,"numMotives":2,"numMinors":3,"rules":[{"ctor":3,"nfields":0,"rhs":1},{"ctor":4,"nfields":1,"rhs":2}],"k":false,"isUnsafe":false},{"name":7,"levelParams":[],"type":2,"all":[1,2],"numParams":0,"numIndices":0,"numMotives":2,"numMinors":3,"rules":[{"ctor":5,"nfields":1,"rhs":1}],"k":false,"isUnsafe":false}]}}"#,
    ]);
    assert!(
        run(
            mutual_ind.as_bytes(),
            &["Even", "Odd", "Even.rec", "Odd.rec"]
        )
        .is_ok()
    );

    // Four inductive UndeclaredConstant negatives: types[].all, types[].ctors, ctors[].induct, recs[].all.
    let ind_undeclared: &[(&str, &str)] = &[
        (
            "types[].all",
            r#"{"inductive":{"types":[{"name":1,"levelParams":[],"type":0,"numParams":0,"numIndices":0,"all":[1,4],"ctors":[],"numNested":0,"isRec":false,"isReflexive":false,"isUnsafe":false}],"ctors":[],"recs":[]}}"#,
        ),
        (
            "types[].ctors",
            r#"{"inductive":{"types":[{"name":1,"levelParams":[],"type":0,"numParams":0,"numIndices":0,"all":[1],"ctors":[4],"numNested":0,"isRec":false,"isReflexive":false,"isUnsafe":false}],"ctors":[],"recs":[]}}"#,
        ),
        (
            "ctors[].induct",
            r#"{"inductive":{"types":[{"name":1,"levelParams":[],"type":0,"numParams":0,"numIndices":0,"all":[1],"ctors":[2],"numNested":0,"isRec":false,"isReflexive":false,"isUnsafe":false}],"ctors":[{"name":2,"levelParams":[],"type":0,"induct":4,"cidx":0,"numParams":0,"numFields":0,"isUnsafe":false}],"recs":[]}}"#,
        ),
        (
            "recs[].all",
            r#"{"inductive":{"types":[{"name":1,"levelParams":[],"type":0,"numParams":0,"numIndices":0,"all":[1],"ctors":[],"numNested":0,"isRec":false,"isReflexive":false,"isUnsafe":false}],"ctors":[],"recs":[{"name":3,"levelParams":[],"type":0,"all":[1,4],"numParams":0,"numIndices":0,"numMotives":1,"numMinors":0,"rules":[],"k":false,"isUnsafe":false}]}}"#,
        ),
    ];
    for &(label, ind_line) in ind_undeclared {
        let data = export_with(&[
            r#"{"in":1,"str":{"pre":0,"str":"T"}}"#,
            r#"{"in":2,"str":{"pre":1,"str":"mk"}}"#,
            r#"{"in":3,"str":{"pre":1,"str":"rec"}}"#,
            r#"{"in":4,"str":{"pre":0,"str":"Missing"}}"#,
            r#"{"ie":0,"sort":0}"#,
            ind_line,
        ]);
        assert_eq!(
            run(data.as_bytes(), &["T"]),
            Err(ExportErrorKind::UndeclaredConstant),
            "expected UndeclaredConstant for inductive {label}"
        );
    }

    // 3. Small BufReader capacities (1 and 7) with Interrupted injection + consume fill_buf error.
    let sample = export_with(&[
        r#"{"in":1,"str":{"pre":0,"str":"T"}}"#,
        r#"{"ie":0,"sort":0}"#,
        r#"{"axiom":{"name":1,"levelParams":[],"type":0,"isUnsafe":false}}"#,
    ]);
    struct InterruptedReader<'a> {
        data: &'a [u8],
        pos: usize,
        step: usize,
    }
    impl Read for InterruptedReader<'_> {
        fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
            self.step += 1;
            if self.step.is_multiple_of(2) {
                return Err(io::Error::from(io::ErrorKind::Interrupted));
            }
            if self.pos >= self.data.len() {
                return Ok(0);
            }
            let n = buf.len().min(self.data.len() - self.pos).min(3);
            buf[..n].copy_from_slice(&self.data[self.pos..self.pos + n]);
            self.pos += n;
            Ok(n)
        }
    }
    for cap in [1usize, 7] {
        let src = InterruptedReader {
            data: sample.as_bytes(),
            pos: 0,
            step: 0,
        };
        let mut br = BufReader::with_capacity(cap, src);
        let res = validate_export_stream(&mut br, &["T"], ExportLimits::default()).unwrap();
        let src_p = InterruptedReader {
            data: sample.as_bytes(),
            pos: 0,
            step: 0,
        };
        let mut br_p = BufReader::with_capacity(cap, src_p);
        let parsed = parse_export_stream(&mut br_p, &["T"], ExportLimits::default()).unwrap();
        assert_eq!(parsed.summary(), &res, "cap={cap}");
        assert_eq!(res.bytes, sample.len() as u64, "cap={cap}");
        assert_eq!(res.lines, 4, "cap={cap}");
        assert_eq!(res.sha256, sha256(sample.as_bytes()), "cap={cap}");
    }

    // Custom BufRead whose fill_buf fails on the call inside CountingReader::consume.
    struct FailOnConsumeBufRead<'a> {
        data: &'a [u8],
        pos: usize,
        fill_calls: usize,
    }
    impl Read for FailOnConsumeBufRead<'_> {
        fn read(&mut self, _buf: &mut [u8]) -> io::Result<usize> {
            Err(io::Error::other("unused"))
        }
    }
    impl BufRead for FailOnConsumeBufRead<'_> {
        fn fill_buf(&mut self) -> io::Result<&[u8]> {
            self.fill_calls += 1;
            if self.fill_calls == 2 {
                return Err(io::Error::other("injected consume fill_buf error"));
            }
            Ok(&self.data[self.pos..])
        }
        fn consume(&mut self, amt: usize) {
            self.pos = (self.pos + amt).min(self.data.len());
        }
    }
    let mut bad_buf = FailOnConsumeBufRead {
        data: sample.as_bytes(),
        pos: 0,
        fill_calls: 0,
    };
    let e_bad_v =
        validate_export_stream(&mut bad_buf, &["T"], ExportLimits::default()).unwrap_err();
    let mut bad_buf_p = FailOnConsumeBufRead {
        data: sample.as_bytes(),
        pos: 0,
        fill_calls: 0,
    };
    let e_bad_p = parse_export_stream(&mut bad_buf_p, &["T"], ExportLimits::default()).unwrap_err();
    assert_eq!(e_bad_v, e_bad_p);
    assert_eq!(e_bad_v.kind(), ExportErrorKind::IoError);

    // Custom BufRead whose fill_buf shrinks during CountingReader::consume fails closed.
    struct ShortOnConsumeBufRead<'a> {
        data: &'a [u8],
        pos: usize,
        fill_calls: usize,
    }
    impl Read for ShortOnConsumeBufRead<'_> {
        fn read(&mut self, _buf: &mut [u8]) -> io::Result<usize> {
            Err(io::Error::other("unused"))
        }
    }
    impl BufRead for ShortOnConsumeBufRead<'_> {
        fn fill_buf(&mut self) -> io::Result<&[u8]> {
            self.fill_calls += 1;
            let rest = &self.data[self.pos..];
            if self.fill_calls == 2 && rest.len() > 2 {
                return Ok(&rest[..2]);
            }
            Ok(rest)
        }
        fn consume(&mut self, amt: usize) {
            self.pos = (self.pos + amt).min(self.data.len());
        }
    }
    let mut short_buf = ShortOnConsumeBufRead {
        data: sample.as_bytes(),
        pos: 0,
        fill_calls: 0,
    };
    let e_short_v =
        validate_export_stream(&mut short_buf, &["T"], ExportLimits::default()).unwrap_err();
    let mut short_buf_p = ShortOnConsumeBufRead {
        data: sample.as_bytes(),
        pos: 0,
        fill_calls: 0,
    };
    let e_short_p =
        parse_export_stream(&mut short_buf_p, &["T"], ExportLimits::default()).unwrap_err();
    assert_eq!(e_short_v, e_short_p);
    assert_eq!(e_short_v.kind(), ExportErrorKind::IoError);

    // 4. def.hints {"regular": n} enforces u32 bounds.
    let hints_u32_max = export_with(&[
        r#"{"in":1,"str":{"pre":0,"str":"T"}}"#,
        r#"{"ie":0,"sort":0}"#,
        r#"{"def":{"name":1,"levelParams":[],"type":0,"value":0,"hints":{"regular":4294967295},"safety":"safe","all":[1]}}"#,
    ]);
    assert!(run(hints_u32_max.as_bytes(), &["T"]).is_ok());

    let hints_u32_over = export_with(&[
        r#"{"in":1,"str":{"pre":0,"str":"T"}}"#,
        r#"{"ie":0,"sort":0}"#,
        r#"{"def":{"name":1,"levelParams":[],"type":0,"value":0,"hints":{"regular":4294967296},"safety":"safe","all":[1]}}"#,
    ]);
    assert_eq!(
        run(hints_u32_over.as_bytes(), &["T"]),
        Err(ExportErrorKind::InvalidSchema)
    );

    // 5. Unknown/extra-key and missing-key body negatives.
    let schema_cases: &[(&str, &[&str])] = &[
        (
            "extra key in decl body",
            &[
                r#"{"in":1,"str":{"pre":0,"str":"T"}}"#,
                r#"{"ie":0,"sort":0}"#,
                r#"{"axiom":{"name":1,"levelParams":[],"type":0,"isUnsafe":false,"extra":1}}"#,
            ],
        ),
        (
            "extra key in name sub-object",
            &[r#"{"in":1,"str":{"pre":0,"str":"T","extra":1}}"#],
        ),
        (
            "extra key on table record root",
            &[
                r#"{"in":1,"str":{"pre":0,"str":"T"},"z_extra":0}"#,
                r#"{"ie":0,"sort":0}"#,
                r#"{"axiom":{"name":1,"levelParams":[],"type":0,"isUnsafe":false}}"#,
            ],
        ),
        (
            "extra key on decl record root",
            &[
                r#"{"in":1,"str":{"pre":0,"str":"T"}}"#,
                r#"{"ie":0,"sort":0}"#,
                r#"{"axiom":{"name":1,"levelParams":[],"type":0,"isUnsafe":false},"extra":1}"#,
            ],
        ),
        (
            "missing required key in decl body",
            &[
                r#"{"in":1,"str":{"pre":0,"str":"T"}}"#,
                r#"{"ie":0,"sort":0}"#,
                r#"{"axiom":{"name":1,"levelParams":[],"type":0}}"#,
            ],
        ),
    ];
    for &(label, lines) in schema_cases {
        let data = export_with(lines);
        assert_eq!(
            run(data.as_bytes(), &["T"]),
            Err(ExportErrorKind::InvalidSchema),
            "expected InvalidSchema for {label}"
        );
    }
}
