#![forbid(unsafe_code)]

//! Comprehensive tests for acceptance policy v0 (`krino_check::policy`),
//! cross-process checking/analysis facts (`krino_check::facts`), and
//! exhaustive combination-table verdict evaluation (`krino_check::verdict`).

use std::collections::{BTreeMap, BTreeSet};
use std::io::Cursor;

use krino_check::analyze::{
    ALL_ANALYSIS_ERROR_KINDS, AnalysisErrorKind, AxiomClass, StandardAxiomKind, analyze_export,
    expected_standard_axiom_digest,
};
use krino_check::checker::{
    CheckerKind, CombinedVerdict, ConRonOutcome, ParanoidOutcome, synthesize,
};
use krino_check::compare::{ALL_COMPARE_ERROR_KINDS, CompareErrorKind, compare_exports};
use krino_check::export::{
    ExportLimits, ExportLoadErrorKind, NameComponent, ParsedExport, parse_export_stream,
};
use krino_check::facts::{
    ALL_ANALYSIS_UNAVAILABLE_KINDS, ALL_COMPARE_MISMATCH_KINDS, ALL_COMPARE_UNAVAILABLE_KINDS,
    ANALYSIS_WORKER_RESULT_SCHEMA, AnalysisFacts, AnalysisUnavailableKind, AssumptionKind,
    CheckerRunFacts, CompareMismatchKind, CompareUnavailableKind, ComparisonInput, DualCheckFacts,
    ExecutionPlatform, FactsErrorKind, MAX_ANALYSIS_RESULT_BYTES, MAX_EXPORT_NON_STANDARD_AXIOMS,
    MAX_RECORD_TARGETS, MemoryEnforcementStatus, ProofAnalysisInput, SealBinding,
    classify_compare_error_kind,
};
use krino_check::jcs;
use krino_check::json::JsonValue;
use krino_check::policy::{
    ALL_NAMED_POLICIES, AcceptancePolicy, COMPOSED_POLICY_NAME, InlinePolicyInput,
    MAX_POLICY_NAME_LEN, POLICY_AXIOM_FREE, POLICY_CONSTRUCTIVE, POLICY_DEFAULT,
    POLICY_DEVICE_DEFAULT, POLICY_RESTRICTED_NO_RELATIVE, POLICY_STRICT_AXIOM_FREE,
    POLICY_STRICT_CONSTRUCTIVE, POLICY_VERSION, PolicyError, PolicyInputKind, PolicyLayer,
    PolicyPlatform, PolicySpec, ResolvedPolicy, lookup_named_policy, meet_policies, resolve_policy,
    stricter_or_equal,
};
use krino_check::render::{
    MAX_RENDERED_NAME_CHARS, render_name_components_bounded, render_name_con_ron_components_bounded,
};
use krino_check::seal::{ExportFileEntry, SEAL_SCHEMA, SealManifest};
use krino_check::sha256::{Digest, sha256};
use krino_check::verdict::{
    ALL_NOT_EVALUATED_REASONS, ConRonDeclineParsed, EvaluateError, EvaluationOutcome,
    NotEvaluatedReason, NotMetReason, OverallAcceptance, StoredOverallAcceptance,
    StoredTargetAcceptance, TargetAcceptance, evaluate_acceptance, parse_con_ron_decline_stderr,
};
use krino_check::whitelist::ExportHeader;

const META: &str = r#"{"meta":{"exporter":{"name":"lean4export","version":"3.1.0"},"format":{"version":"3.1.0"},"lean":{"version":"4.37.1","githash":"6be762c4573d467cf3159beda61a8e74cc269a36"}}}"#;
const MONOTONICITY_PROP_TRIALS: usize = 4096;

fn build_export_bytes(lines: &[&str]) -> Vec<u8> {
    let mut out = String::from(META);
    out.push('\n');
    for line in lines {
        out.push_str(line);
        out.push('\n');
    }
    out.into_bytes()
}

fn parse_export(lines: &[&str], targets: &[&str]) -> ParsedExport {
    parse_export_stream(
        &mut Cursor::new(build_export_bytes(lines)),
        targets,
        ExportLimits::default(),
    )
    .expect("synthetic export parses")
}

fn make_manifest(
    proof: &ParsedExport,
    stmt: Option<&ParsedExport>,
    targets: &[&str],
) -> (SealManifest, Digest) {
    let manifest = SealManifest {
        schema: SEAL_SCHEMA.to_string(),
        header: ExportHeader::expected(),
        proof: ExportFileEntry {
            file: "proof.ndjson".to_string(),
            bytes: proof.summary().bytes,
            lines: proof.summary().lines,
            sha256: proof.summary().sha256,
        },
        statement: stmt.map(|s| ExportFileEntry {
            file: "statement.ndjson".to_string(),
            bytes: s.summary().bytes,
            lines: s.summary().lines,
            sha256: s.summary().sha256,
        }),
        targets: targets.iter().map(|t| (*t).to_string()).collect(),
        rewrite_spans: None,
        source_sha256: sha256(b"source"),
        toolchain_version: ExportHeader::expected().lean_version,
        toolchain_githash: ExportHeader::expected().lean_githash,
        exporter_sha256: sha256(b"exporter"),
        compile_job_id: 1,
        compression: None,
    };
    let (_, seal_digest) = manifest.to_canonical_json().expect("manifest seals");
    (manifest, seal_digest)
}

fn con_ron_exit_status(out: ConRonOutcome) -> (Option<i32>, Option<i32>) {
    match out {
        ConRonOutcome::Accepted => (Some(0), None),
        ConRonOutcome::Rejected => (Some(1), None),
        ConRonOutcome::Declined => (Some(2), None),
        ConRonOutcome::ResourceExhausted => (None, Some(9)),
        ConRonOutcome::Error => (Some(3), None),
    }
}

fn paranoid_exit_status(out: ParanoidOutcome) -> (Option<i32>, Option<i32>) {
    match out {
        ParanoidOutcome::Accepted => (Some(0), None),
        ParanoidOutcome::NotAccepted => (Some(1), None),
        ParanoidOutcome::ResourceExhausted => (None, Some(9)),
        ParanoidOutcome::Error => (Some(2), None),
    }
}

fn pinned_checker_facts(
    checker: CheckerKind,
    exit_code: Option<i32>,
    signal: Option<i32>,
    stderr: &str,
    stderr_truncated: bool,
) -> CheckerRunFacts {
    CheckerRunFacts {
        checker,
        pinned_revision: Some(checker.pinned_revision().to_string()),
        verified_binary_sha256: Some(checker.expected_digest()),
        exit_code,
        signal,
        zero_declarations: false,
        stdout_sha256: sha256(b"ok\n"),
        stdout_truncated: false,
        stderr: stderr.to_string(),
        stderr_sha256: sha256(stderr.as_bytes()),
        stderr_truncated,
        argv_sanitized: vec![checker.binary_name().to_string()],
        sanitized_notes: Vec::new(),
    }
}

fn make_dual(
    binding: SealBinding,
    platform: ExecutionPlatform,
    con_ron_out: ConRonOutcome,
    paranoid_out: ParanoidOutcome,
    con_ron_stderr: &str,
    stderr_truncated: bool,
) -> DualCheckFacts {
    let synthesis = synthesize(con_ron_out, paranoid_out);
    let (cr_exit, cr_sig) = con_ron_exit_status(con_ron_out);
    let (par_exit, par_sig) = paranoid_exit_status(paranoid_out);
    let con_ron = pinned_checker_facts(
        CheckerKind::ConRon,
        cr_exit,
        cr_sig,
        con_ron_stderr,
        stderr_truncated,
    );
    let paranoid = pinned_checker_facts(
        CheckerKind::LeanCheckerParanoid,
        par_exit,
        par_sig,
        "",
        false,
    );
    DualCheckFacts::from_synthesized(binding, platform, synthesis, con_ron, paranoid)
        .expect("dual facts valid")
}

fn base_inline(name: &str) -> InlinePolicyInput {
    InlinePolicyInput {
        name: name.to_string(),
        version: POLICY_VERSION,
        allowed_axioms: vec![
            "propext".to_string(),
            "Classical.choice".to_string(),
            "Quot.sound".to_string(),
        ],
        require_checkers: CheckerKind::ALL.into_iter().collect(),
        forbid_admitted: true,
        forbid_native: true,
        require_statement_match: true,
        admit_relative: true,
        require_platform: PolicyPlatform::Host,
    }
}

fn default_resolved() -> ResolvedPolicy {
    resolve_policy(None, None).expect("default policy resolves")
}

fn named_spec(name: &str) -> PolicySpec {
    PolicySpec::Named {
        name: name.to_string(),
        version: POLICY_VERSION,
        expected_digest: None,
    }
}

fn j_obj(pairs: Vec<(&str, JsonValue)>) -> JsonValue {
    let mut m = BTreeMap::new();
    for (k, v) in pairs {
        m.insert(k.to_string(), v);
    }
    JsonValue::Object(m)
}

fn j_bt(text: &str, truncated: bool, omitted_chars: usize) -> JsonValue {
    j_obj(vec![
        (
            "omitted_chars",
            JsonValue::Number(omitted_chars.to_string()),
        ),
        ("text", JsonValue::String(text.to_string())),
        ("truncated", JsonValue::Bool(truncated)),
    ])
}

#[derive(Clone, Debug)]
struct SyntheticTargetSpec {
    name: String,
    standard: Vec<StandardAxiomKind>,
    has_sorry: bool,
    impersonated_std: Vec<String>,
    legacy_native: Vec<String>,
    native_assumptions: Vec<String>,
    custom_assumptions: Vec<String>,
    cmp: SyntheticCmpSpec,
}

#[derive(Clone, Debug)]
enum SyntheticCmpSpec {
    Match,
    Mismatch(CompareMismatchKind),
    AbortedBySiblingFailure(String, CompareMismatchKind),
    Unavailable(CompareUnavailableKind),
}

fn build_worker_facts(
    binding: &SealBinding,
    proof_unavail: Option<AnalysisUnavailableKind>,
    targets: &[SyntheticTargetSpec],
    extra_export_non_std: &[String],
) -> AnalysisFacts {
    let pa = match proof_unavail {
        Some(kind) => j_obj(vec![
            ("kind", JsonValue::String("unavailable".into())),
            ("note", j_bt("unavailable", false, 0)),
            ("unavailable_kind", JsonValue::String(kind.as_str().into())),
        ]),
        None => {
            let mut export_names: BTreeSet<String> = extra_export_non_std.iter().cloned().collect();
            let mut target_vals = Vec::with_capacity(targets.len());
            for t in targets {
                let mut std_names: Vec<&str> = t.standard.iter().map(|s| s.as_str()).collect();
                std_names.sort_unstable();
                std_names.dedup();
                let mut ax_entries = Vec::new();
                for &sk in &t.standard {
                    ax_entries.push(j_obj(vec![
                        (
                            "canonical_digest",
                            JsonValue::String(expected_standard_axiom_digest(sk).to_hex()),
                        ),
                        (
                            "class",
                            j_obj(vec![
                                ("kind", JsonValue::String("standard".into())),
                                ("standard", JsonValue::String(sk.as_str().into())),
                            ]),
                        ),
                        ("con_ron_name", j_bt(sk.as_str(), false, 0)),
                        ("name", j_bt(sk.as_str(), false, 0)),
                    ]));
                }
                if t.has_sorry {
                    export_names.insert("sorryAx".to_string());
                    ax_entries.push(j_obj(vec![
                        ("canonical_digest", JsonValue::Null),
                        (
                            "class",
                            j_obj(vec![("kind", JsonValue::String("sorry_ax".into()))]),
                        ),
                        ("con_ron_name", j_bt("sorryAx", false, 0)),
                        ("name", j_bt("sorryAx", false, 0)),
                    ]));
                }
                for imp in &t.impersonated_std {
                    export_names.insert(imp.clone());
                    ax_entries.push(j_obj(vec![
                        (
                            "canonical_digest",
                            JsonValue::String(sha256(format!("imp:{imp}").as_bytes()).to_hex()),
                        ),
                        (
                            "class",
                            j_obj(vec![
                                ("impersonated_standard", JsonValue::Bool(true)),
                                ("kind", JsonValue::String("other".into())),
                                ("legacy_native", JsonValue::Bool(false)),
                            ]),
                        ),
                        ("con_ron_name", j_bt(imp, false, 0)),
                        ("name", j_bt(imp, false, 0)),
                    ]));
                }
                for leg in &t.legacy_native {
                    export_names.insert(leg.clone());
                    ax_entries.push(j_obj(vec![
                        (
                            "canonical_digest",
                            JsonValue::String(sha256(format!("leg:{leg}").as_bytes()).to_hex()),
                        ),
                        (
                            "class",
                            j_obj(vec![
                                ("impersonated_standard", JsonValue::Bool(false)),
                                ("kind", JsonValue::String("other".into())),
                                ("legacy_native", JsonValue::Bool(true)),
                            ]),
                        ),
                        ("con_ron_name", j_bt(leg, false, 0)),
                        ("name", j_bt(leg, false, 0)),
                    ]));
                }
                let mut assump_entries = Vec::new();
                for nat in &t.native_assumptions {
                    export_names.insert(nat.clone());
                    let d = sha256(format!("nat:{nat}").as_bytes());
                    ax_entries.push(j_obj(vec![
                        ("canonical_digest", JsonValue::String(d.to_hex())),
                        (
                            "class",
                            j_obj(vec![("kind", JsonValue::String("native".into()))]),
                        ),
                        ("con_ron_name", j_bt(nat, false, 0)),
                        ("name", j_bt(nat, false, 0)),
                    ]));
                    assump_entries.push(j_obj(vec![
                        ("canonical_digest", JsonValue::String(d.to_hex())),
                        ("con_ron_name", j_bt(nat, false, 0)),
                        ("kind", JsonValue::String("native".into())),
                        ("name", j_bt(nat, false, 0)),
                    ]));
                }
                for cus in &t.custom_assumptions {
                    export_names.insert(cus.clone());
                    let d = sha256(format!("cus:{cus}").as_bytes());
                    ax_entries.push(j_obj(vec![
                        ("canonical_digest", JsonValue::String(d.to_hex())),
                        (
                            "class",
                            j_obj(vec![
                                ("impersonated_standard", JsonValue::Bool(false)),
                                ("kind", JsonValue::String("other".into())),
                                ("legacy_native", JsonValue::Bool(false)),
                            ]),
                        ),
                        ("con_ron_name", j_bt(cus, false, 0)),
                        ("name", j_bt(cus, false, 0)),
                    ]));
                    assump_entries.push(j_obj(vec![
                        ("canonical_digest", JsonValue::String(d.to_hex())),
                        ("con_ron_name", j_bt(cus, false, 0)),
                        ("kind", JsonValue::String("custom".into())),
                        ("name", j_bt(cus, false, 0)),
                    ]));
                }
                let sorry_users = if t.has_sorry {
                    vec![j_bt(&t.name, false, 0)]
                } else {
                    Vec::new()
                };
                target_vals.push(j_obj(vec![
                    (
                        "assumptions",
                        j_obj(vec![
                            ("any_name_truncated", JsonValue::Bool(false)),
                            ("entries", JsonValue::Array(assump_entries.clone())),
                            ("full_sequence_sha256", JsonValue::Null),
                            (
                                "total_count",
                                JsonValue::Number(assump_entries.len().to_string()),
                            ),
                            ("truncated", JsonValue::Bool(false)),
                        ]),
                    ),
                    (
                        "axioms",
                        j_obj(vec![
                            ("entries", JsonValue::Array(ax_entries.clone())),
                            ("full_sequence_sha256", JsonValue::Null),
                            (
                                "total_count",
                                JsonValue::Number(ax_entries.len().to_string()),
                            ),
                            ("truncated", JsonValue::Bool(false)),
                        ]),
                    ),
                    (
                        "has_custom_other",
                        JsonValue::Bool(!t.custom_assumptions.is_empty()),
                    ),
                    (
                        "has_impersonated_standard",
                        JsonValue::Bool(!t.impersonated_std.is_empty()),
                    ),
                    (
                        "has_legacy_native",
                        JsonValue::Bool(!t.legacy_native.is_empty()),
                    ),
                    (
                        "has_native",
                        JsonValue::Bool(!t.native_assumptions.is_empty()),
                    ),
                    ("has_sorry_ax", JsonValue::Bool(t.has_sorry)),
                    (
                        "impersonated_standard_con_ron_names",
                        JsonValue::Array(
                            t.impersonated_std
                                .iter()
                                .map(|s| j_bt(s, false, 0))
                                .collect(),
                        ),
                    ),
                    (
                        "legacy_native_con_ron_names",
                        JsonValue::Array(
                            t.legacy_native.iter().map(|s| j_bt(s, false, 0)).collect(),
                        ),
                    ),
                    (
                        "sorry_direct_users",
                        j_obj(vec![
                            ("entries", JsonValue::Array(sorry_users.clone())),
                            ("full_sequence_sha256", JsonValue::Null),
                            (
                                "total_count",
                                JsonValue::Number(sorry_users.len().to_string()),
                            ),
                            ("truncated", JsonValue::Bool(false)),
                        ]),
                    ),
                    (
                        "standard_axioms_used",
                        JsonValue::Array(
                            std_names
                                .into_iter()
                                .map(|s| JsonValue::String(s.to_string()))
                                .collect(),
                        ),
                    ),
                    ("target", j_bt(&t.name, false, 0)),
                ]));
            }
            let ens_entries: Vec<JsonValue> = export_names
                .iter()
                .map(|n| {
                    j_obj(vec![
                        ("con_ron_name", j_bt(n, false, 0)),
                        ("display_name", j_bt(n, false, 0)),
                    ])
                })
                .collect();
            j_obj(vec![
                (
                    "export_non_standard_axioms",
                    j_obj(vec![
                        ("entries", JsonValue::Array(ens_entries.clone())),
                        ("full_sequence_sha256", JsonValue::Null),
                        (
                            "total_count",
                            JsonValue::Number(ens_entries.len().to_string()),
                        ),
                        ("truncated", JsonValue::Bool(false)),
                    ]),
                ),
                ("kind", JsonValue::String("computed".into())),
                ("targets", JsonValue::Array(target_vals)),
            ])
        }
    };

    let cmp_vals: Vec<JsonValue> = targets
        .iter()
        .map(|t| match &t.cmp {
            SyntheticCmpSpec::Match => j_obj(vec![
                ("compared_dep_count", JsonValue::Number("1".into())),
                ("kind", JsonValue::String("match".into())),
                ("proposition_text", j_bt("Prop", false, 0)),
                (
                    "target_type_digest",
                    JsonValue::String(sha256(t.name.as_bytes()).to_hex()),
                ),
            ]),
            SyntheticCmpSpec::Mismatch(mk) => j_obj(vec![
                ("kind", JsonValue::String("mismatch".into())),
                ("mismatch_kind", JsonValue::String(mk.as_str().into())),
                ("note", j_bt("mismatch", false, 0)),
                ("subject", j_bt(&t.name, false, 0)),
            ]),
            SyntheticCmpSpec::AbortedBySiblingFailure(failing, mk) => j_obj(vec![
                ("failing_kind", JsonValue::String(mk.as_str().into())),
                ("failing_target", j_bt(failing, false, 0)),
                (
                    "kind",
                    JsonValue::String("aborted_by_sibling_failure".into()),
                ),
            ]),
            SyntheticCmpSpec::Unavailable(uk) => j_obj(vec![
                ("kind", JsonValue::String("unavailable".into())),
                ("note", j_bt("unavailable", false, 0)),
                ("unavailable_kind", JsonValue::String(uk.as_str().into())),
            ]),
        })
        .collect();

    let root = j_obj(vec![
        (
            "memory_enforcement",
            JsonValue::String(MemoryEnforcementStatus::EnforcedCgroupV2.as_str().into()),
        ),
        (
            "schema",
            JsonValue::String(ANALYSIS_WORKER_RESULT_SCHEMA.into()),
        ),
        (
            "seal_binding",
            j_obj(vec![
                (
                    "proof_sha256",
                    JsonValue::String(binding.proof_sha256().to_hex()),
                ),
                (
                    "seal_digest",
                    JsonValue::String(binding.seal_digest().to_hex()),
                ),
                (
                    "statement_sha256",
                    match binding.statement_sha256() {
                        Some(d) => JsonValue::String(d.to_hex()),
                        None => JsonValue::Null,
                    },
                ),
                (
                    "targets",
                    JsonValue::Array(
                        binding
                            .targets()
                            .iter()
                            .map(|t| JsonValue::String(t.clone()))
                            .collect(),
                    ),
                ),
            ]),
        ),
        (
            "state",
            j_obj(vec![
                ("comparison_targets", JsonValue::Array(cmp_vals)),
                ("kind", JsonValue::String("completed".into())),
                ("proof_analysis", pa),
            ]),
        ),
    ]);
    let canon = jcs::canonicalize_value(&root).expect("synthetic worker JSON canonicalizes");
    AnalysisFacts::from_worker_json_bytes(canon.as_bytes()).expect("synthetic worker JSON decodes")
}

#[test]
fn named_policies_jcs_canonical_and_provenance_excluded_from_digest() {
    assert_eq!(ALL_NAMED_POLICIES.len(), 7);
    let mut digests = BTreeSet::new();
    let default = lookup_named_policy(POLICY_DEFAULT, POLICY_VERSION).unwrap();
    for name in ALL_NAMED_POLICIES {
        let pol = lookup_named_policy(name, POLICY_VERSION).unwrap();
        assert_eq!(pol.name, name);
        assert_eq!(pol.version, 0);
        assert!(stricter_or_equal(&pol, &default));
        let jcs_text = pol.to_canonical_json();
        let (_, checked_digest) = jcs::verify_canonical_jcs_bytes(jcs_text.as_bytes()).unwrap();
        assert_eq!(pol.digest(), checked_digest);
        assert!(digests.insert(pol.digest()), "duplicate digest for {name}");
    }

    // Specific field checks across all 7 named policies.
    let constructive = lookup_named_policy(POLICY_CONSTRUCTIVE, 0).unwrap();
    assert!(
        !constructive
            .allowed_axioms
            .contains(&StandardAxiomKind::ClassicalChoice)
    );
    assert!(
        constructive
            .allowed_axioms
            .contains(&StandardAxiomKind::Propext)
    );
    assert!(
        constructive
            .allowed_axioms
            .contains(&StandardAxiomKind::QuotSound)
    );
    assert!(constructive.admit_relative);

    let axiom_free = lookup_named_policy(POLICY_AXIOM_FREE, 0).unwrap();
    assert!(axiom_free.allowed_axioms.is_empty());
    assert!(axiom_free.admit_relative);

    let no_rel = lookup_named_policy(POLICY_RESTRICTED_NO_RELATIVE, 0).unwrap();
    assert_eq!(no_rel.allowed_axioms.len(), 3);
    assert!(!no_rel.admit_relative);

    let strict_c = lookup_named_policy(POLICY_STRICT_CONSTRUCTIVE, 0).unwrap();
    assert_eq!(strict_c.allowed_axioms.len(), 2);
    assert!(!strict_c.admit_relative);

    let strict_af = lookup_named_policy(POLICY_STRICT_AXIOM_FREE, 0).unwrap();
    assert!(strict_af.allowed_axioms.is_empty());
    assert!(!strict_af.admit_relative);

    let device = lookup_named_policy(POLICY_DEVICE_DEFAULT, 0).unwrap();
    assert_eq!(device.require_platform, PolicyPlatform::Device);
    assert!(!PolicyPlatform::Device.satisfied_by(ExecutionPlatform::HostUnisolated));
    assert!(PolicyPlatform::Device.satisfied_by(ExecutionPlatform::DeviceIsolated));
    assert!(PolicyPlatform::Host.satisfied_by(ExecutionPlatform::HostUnisolated));
    assert!(PolicyPlatform::Host.satisfied_by(ExecutionPlatform::DeviceIsolated));

    // Different composed_from provenance yielding identical effective policy => identical digest!
    let res_a = resolve_policy(
        Some(&named_spec(POLICY_CONSTRUCTIVE)),
        Some(&named_spec(POLICY_RESTRICTED_NO_RELATIVE)),
    )
    .unwrap();
    let res_b = resolve_policy(
        Some(&named_spec(POLICY_RESTRICTED_NO_RELATIVE)),
        Some(&named_spec(POLICY_CONSTRUCTIVE)),
    )
    .unwrap();
    assert_eq!(res_a.effective().name, COMPOSED_POLICY_NAME);
    assert_eq!(res_b.effective().name, COMPOSED_POLICY_NAME);
    assert_eq!(res_a.effective(), res_b.effective());
    assert_eq!(res_a.digest(), res_b.digest());
    assert_ne!(res_a.composed_from(), res_b.composed_from());

    let res_doc_strict =
        resolve_policy(Some(&named_spec(POLICY_STRICT_CONSTRUCTIVE)), None).unwrap();
    let res_res_strict =
        resolve_policy(None, Some(&named_spec(POLICY_STRICT_CONSTRUCTIVE))).unwrap();
    assert_eq!(res_doc_strict.digest(), res_res_strict.digest());
    assert_eq!(
        res_doc_strict.composed_from()[1].layer,
        PolicyLayer::Document
    );
    assert_eq!(
        res_res_strict.composed_from()[1].layer,
        PolicyLayer::Restricted
    );
}

#[test]
fn policy_partial_order_meet_and_three_layer_resolution() {
    // UnknownPolicy vs UnknownVersion ordering.
    assert_eq!(
        lookup_named_policy("krino.nonexistent", 99),
        Err(PolicyError::UnknownPolicy {
            name: "krino.nonexistent".to_string()
        })
    );
    assert_eq!(
        lookup_named_policy(POLICY_DEFAULT, 1),
        Err(PolicyError::UnknownVersion {
            name: POLICY_DEFAULT.to_string(),
            version: 1,
        })
    );

    // Named digest pinning pass and fail on both document and restricted layers.
    let def_digest = lookup_named_policy(POLICY_DEFAULT, 0).unwrap().digest();
    let wrong_digest = sha256(b"wrong");
    assert!(
        resolve_policy(
            Some(&PolicySpec::Named {
                name: POLICY_DEFAULT.into(),
                version: 0,
                expected_digest: Some(def_digest),
            }),
            None,
        )
        .is_ok()
    );
    for (doc, res) in [
        (
            Some(PolicySpec::Named {
                name: POLICY_DEFAULT.into(),
                version: 0,
                expected_digest: Some(wrong_digest),
            }),
            None,
        ),
        (
            None,
            Some(PolicySpec::Named {
                name: POLICY_DEFAULT.into(),
                version: 0,
                expected_digest: Some(wrong_digest),
            }),
        ),
    ] {
        assert!(matches!(
            resolve_policy(doc.as_ref(), res.as_ref()),
            Err(PolicyError::DigestMismatch { .. })
        ));
    }

    // Named unknown / version errors abort even on document layer.
    assert!(matches!(
        resolve_policy(
            Some(&PolicySpec::Named {
                name: "krino.missing".into(),
                version: 0,
                expected_digest: None,
            }),
            None
        ),
        Err(PolicyError::UnknownPolicy { .. })
    ));
    assert!(matches!(
        resolve_policy(
            Some(&PolicySpec::Named {
                name: POLICY_CONSTRUCTIVE.into(),
                version: 2,
                expected_digest: None,
            }),
            None
        ),
        Err(PolicyError::UnknownVersion { .. })
    ));

    // Inline structural errors abort on BOTH document and restricted layers.
    let mut bad_empty = base_inline("");
    bad_empty.forbid_admitted = false; // structural error must beat LoosensDefault!
    let mut bad_prefix = base_inline("krino.spoof");
    bad_prefix.forbid_admitted = false;
    let mut bad_ver = base_inline("team.v1");
    bad_ver.version = 1;
    bad_ver.forbid_admitted = false;

    for (spec, check_err) in [
        (
            PolicySpec::Inline(bad_empty),
            (|e: &PolicyError| matches!(e, PolicyError::InvalidName { .. }))
                as fn(&PolicyError) -> bool,
        ),
        (
            PolicySpec::Inline(bad_prefix),
            (|e: &PolicyError| matches!(e, PolicyError::ReservedNamePrefix { .. }))
                as fn(&PolicyError) -> bool,
        ),
        (
            PolicySpec::Inline(bad_ver),
            (|e: &PolicyError| matches!(e, PolicyError::UnknownVersion { .. }))
                as fn(&PolicyError) -> bool,
        ),
    ] {
        assert!(check_err(&resolve_policy(Some(&spec), None).unwrap_err()));
        assert!(check_err(&resolve_policy(None, Some(&spec)).unwrap_err()));
    }

    // All 5 Inline LoosensDefault cases (including "choice'") fall back on document
    // layer with rejected_document_policy, and abort on restricted layer!
    let restricted_no_rel = named_spec(POLICY_RESTRICTED_NO_RELATIVE);
    let cases: [(&str, Box<dyn Fn(&mut InlinePolicyInput)>, Vec<&'static str>); 6] = [
        (
            "bad_axiom",
            Box::new(|p| p.allowed_axioms.push("choice'".to_string())),
            vec!["allowed_axioms"],
        ),
        (
            "missing_checker",
            Box::new(|p| {
                p.require_checkers.remove(&CheckerKind::ConRon);
            }),
            vec!["require_checkers"],
        ),
        (
            "allow_admitted",
            Box::new(|p| p.forbid_admitted = false),
            vec!["forbid_admitted"],
        ),
        (
            "allow_native",
            Box::new(|p| p.forbid_native = false),
            vec!["forbid_native"],
        ),
        (
            "skip_stmt",
            Box::new(|p| p.require_statement_match = false),
            vec!["require_statement_match"],
        ),
        (
            "all_five",
            Box::new(|p| {
                p.allowed_axioms.push("sorryAx".to_string());
                p.require_checkers.clear();
                p.forbid_admitted = false;
                p.forbid_native = false;
                p.require_statement_match = false;
            }),
            vec![
                "allowed_axioms",
                "require_checkers",
                "forbid_admitted",
                "forbid_native",
                "require_statement_match",
            ],
        ),
    ];
    for (label, mutate, expected_fields) in &cases {
        let mut inp = base_inline(&format!("doc.{label}"));
        mutate(&mut inp);
        let spec = PolicySpec::Inline(inp);
        // Restricted layer MUST abort.
        assert_eq!(
            resolve_policy(None, Some(&spec)),
            Err(PolicyError::LoosensDefault {
                name: format!("doc.{label}"),
                fields: expected_fields.clone(),
            })
        );
        // Document layer MUST reject and fall back to meet(default, restricted).
        let resolved = resolve_policy(Some(&spec), Some(&restricted_no_rel)).unwrap();
        let rej = resolved
            .rejected_document_policy()
            .expect("rejection recorded");
        assert_eq!(rej.input_kind, PolicyInputKind::Inline);
        assert_eq!(rej.name, format!("doc.{label}"));
        assert_eq!(rej.loosened_fields, *expected_fields);
        assert_eq!(
            resolved.effective(),
            &lookup_named_policy(POLICY_RESTRICTED_NO_RELATIVE, 0).unwrap()
        );
    }

    // Valid stricter inline policy preserves its own name and composes with restricted.
    let mut team = base_inline("team.propext_only");
    team.allowed_axioms = vec!["propext".to_string()];
    let team_spec = PolicySpec::Inline(team);
    let r_single = resolve_policy(Some(&team_spec), None).unwrap();
    assert_eq!(r_single.effective().name, "team.propext_only");
    assert_eq!(r_single.effective().allowed_axioms.len(), 1);
    assert!(r_single.rejected_document_policy().is_none());

    let r_incomp =
        resolve_policy(Some(&team_spec), Some(&named_spec(POLICY_DEVICE_DEFAULT))).unwrap();
    assert_eq!(r_incomp.effective().name, COMPOSED_POLICY_NAME);
    assert_eq!(r_incomp.effective().allowed_axioms.len(), 1);
    assert_eq!(
        r_incomp.effective().require_platform,
        PolicyPlatform::Device
    );
}

struct XorShift64(u64);
impl XorShift64 {
    fn next(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }
    fn bool(&mut self) -> bool {
        (self.next() & 1) == 1
    }
}

fn random_valid_policy(rng: &mut XorShift64, idx: usize) -> ResolvedPolicy {
    let mut allowed = Vec::new();
    if rng.bool() {
        allowed.push("propext".to_string());
    }
    if rng.bool() {
        allowed.push("Classical.choice".to_string());
    }
    if rng.bool() {
        allowed.push("Quot.sound".to_string());
    }
    let spec = PolicySpec::Inline(InlinePolicyInput {
        name: format!("prop.p{idx}"),
        version: POLICY_VERSION,
        allowed_axioms: allowed,
        require_checkers: CheckerKind::ALL.into_iter().collect(),
        forbid_admitted: true,
        forbid_native: true,
        require_statement_match: true,
        admit_relative: rng.bool(),
        require_platform: if rng.bool() {
            PolicyPlatform::Device
        } else {
            PolicyPlatform::Host
        },
    });
    resolve_policy(Some(&spec), None).expect("random valid policy resolves")
}

fn target_rank(acc: &TargetAcceptance) -> u8 {
    match acc {
        TargetAcceptance::NotMet { .. } => 0,
        TargetAcceptance::NotEvaluated { .. } => 1,
        TargetAcceptance::HoldsRelativeTo(_) => 2,
        TargetAcceptance::Met(_) => 3,
    }
}

fn overall_rank(acc: &OverallAcceptance) -> u8 {
    match acc {
        OverallAcceptance::NotMet => 0,
        OverallAcceptance::NotEvaluated { .. } => 1,
        OverallAcceptance::HoldsRelativeTo(_) => 2,
        OverallAcceptance::Met(_) => 3,
    }
}

#[test]
fn monotonicity_and_lattice_property_suite() {
    let mut rng = XorShift64(0x9E37_79B9_7F4A_7C15);
    let binding = SealBinding::new(
        sha256(b"prop-seal"),
        sha256(b"prop-proof"),
        Some(sha256(b"prop-stmt")),
        vec!["T0".into(), "T1".into()],
    )
    .unwrap();

    for trial in 0..MONOTONICITY_PROP_TRIALS {
        let pa = random_valid_policy(&mut rng, trial * 3);
        let pb = random_valid_policy(&mut rng, trial * 3 + 1);
        let pc = random_valid_policy(&mut rng, trial * 3 + 2);
        let (a, b, c) = (pa.effective(), pb.effective(), pc.effective());

        // Reflexivity, antisymmetry (up to requirements_eq), transitivity.
        assert!(stricter_or_equal(a, a));
        assert_eq!(
            stricter_or_equal(a, b) && stricter_or_equal(b, a),
            a.requirements_eq(b)
        );
        if stricter_or_equal(a, b) && stricter_or_equal(b, c) {
            assert!(stricter_or_equal(a, c));
        }

        // Meet axioms: commutativity, associativity, idempotence, infimum.
        let ab = meet_policies(a, b);
        let ba = meet_policies(b, a);
        assert_eq!(ab, ba);
        assert_eq!(ab.digest(), ba.digest());
        assert_eq!(meet_policies(a, a), *a);
        assert_eq!(
            meet_policies(&ab, c),
            meet_policies(a, &meet_policies(b, c))
        );
        assert!(stricter_or_equal(&ab, a));
        assert!(stricter_or_equal(&ab, b));
        if stricter_or_equal(c, a) && stricter_or_equal(c, b) {
            assert!(stricter_or_equal(c, &ab));
        }

        // Construct resolved stricter <= looser pair: m = meet(a, b) <= b.
        let pm = resolve_policy(
            Some(&PolicySpec::Inline(policy_to_inline(
                a,
                &format!("ma.{trial}"),
            ))),
            Some(&PolicySpec::Inline(policy_to_inline(
                b,
                &format!("mb.{trial}"),
            ))),
        )
        .unwrap();
        assert!(stricter_or_equal(pm.effective(), pb.effective()));

        // Randomize check facts (platform, Accepted vs Declined, standard axioms, custom/native/sorry, cmp).
        let platform = if rng.bool() {
            ExecutionPlatform::DeviceIsolated
        } else {
            ExecutionPlatform::HostUnisolated
        };
        let is_declined = rng.bool();
        let (con_ron_out, stderr) = if is_declined {
            (
                ConRonOutcome::Declined,
                "con-ron: declined: non-standard axiom (ax_custom); con-leche does not support such axioms at the moment [at axiom ax_custom, fold position 11] (--verified) t=0.022s\n",
            )
        } else {
            (ConRonOutcome::Accepted, "")
        };
        let dual = make_dual(
            binding.clone(),
            platform,
            con_ron_out,
            ParanoidOutcome::Accepted,
            stderr,
            false,
        );
        let (cmp0, cmp1) = match rng.next() % 5 {
            0..=2 => (SyntheticCmpSpec::Match, SyntheticCmpSpec::Match),
            3 => (
                SyntheticCmpSpec::Unavailable(CompareUnavailableKind::NotRun),
                SyntheticCmpSpec::Unavailable(CompareUnavailableKind::NotRun),
            ),
            _ => (
                SyntheticCmpSpec::Mismatch(CompareMismatchKind::TargetTypeMismatch),
                SyntheticCmpSpec::AbortedBySiblingFailure(
                    "T0".to_string(),
                    CompareMismatchKind::TargetTypeMismatch,
                ),
            ),
        };
        let make_target = |rng: &mut XorShift64, name: &str, cmp: SyntheticCmpSpec| {
            let mut stds = Vec::new();
            if rng.bool() {
                stds.push(StandardAxiomKind::Propext);
            }
            if rng.bool() {
                stds.push(StandardAxiomKind::ClassicalChoice);
            }
            if rng.bool() {
                stds.push(StandardAxiomKind::QuotSound);
            }
            let custom = if rng.bool() {
                vec!["ax_custom".to_string()]
            } else {
                Vec::new()
            };
            SyntheticTargetSpec {
                name: name.to_string(),
                standard: stds,
                has_sorry: rng.next() % 8 == 0,
                impersonated_std: Vec::new(),
                legacy_native: Vec::new(),
                native_assumptions: Vec::new(),
                custom_assumptions: custom,
                cmp,
            }
        };
        let t0 = make_target(&mut rng, "T0", cmp0);
        let t1 = make_target(&mut rng, "T1", cmp1);
        let facts = build_worker_facts(&binding, None, &[t0, t1], &[]);

        let EvaluationOutcome::Evaluated(ev_strict) =
            evaluate_acceptance(&pm, &dual, &facts).unwrap()
        else {
            panic!("not cancelled");
        };
        let EvaluationOutcome::Evaluated(ev_loose) =
            evaluate_acceptance(&pb, &dual, &facts).unwrap()
        else {
            panic!("not cancelled");
        };

        for (ts, tl) in ev_strict.targets().iter().zip(ev_loose.targets()) {
            assert!(target_rank(ts.acceptance()) <= target_rank(tl.acceptance()));
            if matches!(ts.acceptance(), TargetAcceptance::Met(_)) {
                assert!(matches!(tl.acceptance(), TargetAcceptance::Met(_)));
            }
            if let TargetAcceptance::HoldsRelativeTo(rs) = ts.acceptance() {
                match tl.acceptance() {
                    TargetAcceptance::HoldsRelativeTo(rl) => {
                        assert_eq!(rs.assumptions(), rl.assumptions());
                    }
                    TargetAcceptance::Met(_) => {}
                    other => panic!("monotonicity violated: {other:?}"),
                }
            }
            if matches!(ts.acceptance(), TargetAcceptance::NotEvaluated { .. }) {
                assert_eq!(ts.acceptance(), tl.acceptance());
            }
        }
        assert!(overall_rank(ev_strict.overall()) <= overall_rank(ev_loose.overall()));
        if matches!(ev_strict.overall(), OverallAcceptance::Met(_)) {
            assert!(matches!(ev_loose.overall(), OverallAcceptance::Met(_)));
        }
    }
}

fn policy_to_inline(p: &AcceptancePolicy, name: &str) -> InlinePolicyInput {
    InlinePolicyInput {
        name: name.to_string(),
        version: p.version,
        allowed_axioms: p
            .allowed_axioms
            .iter()
            .map(|a| a.as_str().to_string())
            .collect(),
        require_checkers: p.require_checkers.clone(),
        forbid_admitted: p.forbid_admitted,
        forbid_native: p.forbid_native,
        require_statement_match: p.require_statement_match,
        admit_relative: p.admit_relative,
        require_platform: p.require_platform,
    }
}

#[test]
fn render_name_con_ron_differs_only_on_keywords_and_root_num() {
    for kw in ["Prop", "Type", "Sort", "fun", "forall", "let", "in", "proj"] {
        let comps = [NameComponent::Str(kw)];
        let disp = render_name_components_bounded(&comps, MAX_RENDERED_NAME_CHARS);
        let conron = render_name_con_ron_components_bounded(&comps, MAX_RENDERED_NAME_CHARS);
        assert_eq!(disp.as_str(), format!("\u{00AB}{kw}\u{00BB}"));
        assert_eq!(conron.as_str(), kw);
    }
    let root_num = [NameComponent::Num(42), NameComponent::Str("x")];
    assert_eq!(
        render_name_components_bounded(&root_num, MAX_RENDERED_NAME_CHARS).as_str(),
        "[anonymous].42.x"
    );
    assert_eq!(
        render_name_con_ron_components_bounded(&root_num, MAX_RENDERED_NAME_CHARS).as_str(),
        "42.x"
    );
    let normal = [
        NameComponent::Str("Foo"),
        NameComponent::Str("Prop"),
        NameComponent::Num(3),
    ];
    assert_eq!(
        render_name_components_bounded(&normal, MAX_RENDERED_NAME_CHARS),
        render_name_con_ron_components_bounded(&normal, MAX_RENDERED_NAME_CHARS)
    );
    let unsafe_seg = [NameComponent::Str("a\u{202E}b")];
    assert_eq!(
        render_name_components_bounded(&unsafe_seg, MAX_RENDERED_NAME_CHARS),
        render_name_con_ron_components_bounded(&unsafe_seg, MAX_RENDERED_NAME_CHARS)
    );
}

#[test]
fn pin_verification_negatives_for_accepted_and_declined() {
    let policy = default_resolved();
    let binding = SealBinding::new(
        sha256(b"pin-seal"),
        sha256(b"pin-proof"),
        Some(sha256(b"pin-stmt")),
        vec!["OkThm".into()],
    )
    .unwrap();
    let facts = build_worker_facts(
        &binding,
        None,
        &[SyntheticTargetSpec {
            name: "OkThm".into(),
            standard: Vec::new(),
            has_sorry: false,
            impersonated_std: Vec::new(),
            legacy_native: Vec::new(),
            native_assumptions: Vec::new(),
            custom_assumptions: Vec::new(),
            cmp: SyntheticCmpSpec::Match,
        }],
        &[],
    );

    for (con_ron_out, stderr) in [
        (ConRonOutcome::Accepted, ""),
        (
            ConRonOutcome::Declined,
            "con-ron: declined: non-standard axiom (ax); con-leche does not support such axioms at the moment [at axiom ax, fold position 1] (--verified) t=0.010s\n",
        ),
    ] {
        let syn = synthesize(con_ron_out, ParanoidOutcome::Accepted);
        let mutations: [Box<dyn Fn(&mut CheckerRunFacts, &mut CheckerRunFacts)>; 8] = [
            Box::new(|c, _| c.pinned_revision = None),
            Box::new(|c, _| c.pinned_revision = Some("0000000".into())),
            Box::new(|c, _| c.verified_binary_sha256 = None),
            Box::new(|c, _| c.verified_binary_sha256 = Some(sha256(b"fake-con-ron"))),
            Box::new(|_, p| p.pinned_revision = None),
            Box::new(|_, p| p.pinned_revision = Some("1111111".into())),
            Box::new(|_, p| p.verified_binary_sha256 = None),
            Box::new(|_, p| p.verified_binary_sha256 = Some(sha256(b"fake-paranoid"))),
        ];
        for mutate in &mutations {
            let (cr_exit, cr_sig) = con_ron_exit_status(con_ron_out);
            let mut c = pinned_checker_facts(CheckerKind::ConRon, cr_exit, cr_sig, stderr, false);
            let mut p =
                pinned_checker_facts(CheckerKind::LeanCheckerParanoid, Some(0), None, "", false);
            mutate(&mut c, &mut p);
            let dual = DualCheckFacts::from_synthesized(
                binding.clone(),
                ExecutionPlatform::HostUnisolated,
                syn,
                c,
                p,
            )
            .unwrap();
            assert!(!dual.both_pinned_verified());
            let EvaluationOutcome::Evaluated(ev) =
                evaluate_acceptance(&policy, &dual, &facts).unwrap()
            else {
                panic!("expected evaluated");
            };
            assert_eq!(
                ev.targets()[0].acceptance(),
                &TargetAcceptance::NotMet {
                    reasons: vec![NotMetReason::UnpinnedChecker]
                }
            );
            assert_eq!(ev.overall(), &OverallAcceptance::NotMet);
        }
    }
}

#[test]
fn exhaustive_combination_table_and_error_mappings() {
    let policy = default_resolved();
    let device_policy = resolve_policy(None, Some(&named_spec(POLICY_DEVICE_DEFAULT))).unwrap();
    let binding = SealBinding::new(
        sha256(b"comb-seal"),
        sha256(b"comb-proof"),
        Some(sha256(b"comb-stmt")),
        vec!["T".into()],
    )
    .unwrap();
    let clean_facts = build_worker_facts(
        &binding,
        None,
        &[SyntheticTargetSpec {
            name: "T".into(),
            standard: Vec::new(),
            has_sorry: false,
            impersonated_std: Vec::new(),
            legacy_native: Vec::new(),
            native_assumptions: Vec::new(),
            custom_assumptions: Vec::new(),
            cmp: SyntheticCmpSpec::Match,
        }],
        &[],
    );

    // 1. Cancelled on either side => EvaluationOutcome::Cancelled.
    let dual_ok = make_dual(
        binding.clone(),
        ExecutionPlatform::HostUnisolated,
        ConRonOutcome::Accepted,
        ParanoidOutcome::Accepted,
        "",
        false,
    );
    let dual_cancel = DualCheckFacts::cancelled(binding.clone(), ExecutionPlatform::HostUnisolated);
    let ana_cancel =
        AnalysisFacts::cancelled(binding.clone(), MemoryEnforcementStatus::EnforcedCgroupV2);
    assert_eq!(
        evaluate_acceptance(&policy, &dual_cancel, &clean_facts).unwrap(),
        EvaluationOutcome::Cancelled
    );
    assert_eq!(
        evaluate_acceptance(&policy, &dual_ok, &ana_cancel).unwrap(),
        EvaluationOutcome::Cancelled
    );

    // 2. Invalidated on either side => SealInvalidated.
    let dual_inv = DualCheckFacts::invalidated(
        binding.clone(),
        ExecutionPlatform::HostUnisolated,
        "tampered",
    );
    let ana_inv = AnalysisFacts::invalidated(
        binding.clone(),
        "tampered",
        MemoryEnforcementStatus::EnforcedCgroupV2,
    );
    for (d, a) in [(&dual_inv, &clean_facts), (&dual_ok, &ana_inv)] {
        let EvaluationOutcome::Evaluated(ev) = evaluate_acceptance(&policy, d, a).unwrap() else {
            panic!("evaluated");
        };
        assert_eq!(
            ev.targets()[0].acceptance(),
            &TargetAcceptance::NotEvaluated {
                reason: NotEvaluatedReason::SealInvalidated,
                resource_exhausted: false,
            }
        );
    }

    // 3. RunnerError => CheckerExecutionError.
    let dual_rerr =
        DualCheckFacts::runner_error(binding.clone(), ExecutionPlatform::HostUnisolated, "spawn");
    let EvaluationOutcome::Evaluated(ev_rerr) =
        evaluate_acceptance(&policy, &dual_rerr, &clean_facts).unwrap()
    else {
        panic!("evaluated");
    };
    assert_eq!(
        ev_rerr.targets()[0].acceptance(),
        &TargetAcceptance::NotEvaluated {
            reason: NotEvaluatedReason::CheckerExecutionError,
            resource_exhausted: false,
        }
    );

    // 4. All 20 cells of 5x4 synthesis table.
    for &c_out in &ConRonOutcome::ALL {
        for &p_out in &ParanoidOutcome::ALL {
            let dual = make_dual(
                binding.clone(),
                ExecutionPlatform::HostUnisolated,
                c_out,
                p_out,
                "",
                false,
            );
            let syn = synthesize(c_out, p_out);
            let EvaluationOutcome::Evaluated(ev) =
                evaluate_acceptance(&policy, &dual, &clean_facts).unwrap()
            else {
                panic!("evaluated");
            };
            assert_eq!(ev.checker_disagreement(), syn.checker_disagreement());
            assert_eq!(
                ev.retryable_with_larger_budget(),
                syn.retryable_with_larger_budget()
            );
            match syn.verdict() {
                CombinedVerdict::Accepted => {
                    assert!(matches!(ev.overall(), OverallAcceptance::Met(_)));
                }
                CombinedVerdict::Rejected => {
                    assert_eq!(
                        ev.targets()[0].acceptance(),
                        &TargetAcceptance::NotMet {
                            reasons: vec![NotMetReason::CheckerRejected]
                        }
                    );
                }
                CombinedVerdict::NotAccepted => {
                    assert_eq!(
                        ev.targets()[0].acceptance(),
                        &TargetAcceptance::NotMet {
                            reasons: vec![NotMetReason::CheckerNotAccepted]
                        }
                    );
                }
                CombinedVerdict::ResourceExhausted => {
                    assert_eq!(
                        ev.targets()[0].acceptance(),
                        &TargetAcceptance::NotMet {
                            reasons: vec![NotMetReason::CheckerResourceExhausted]
                        }
                    );
                    assert!(ev.retryable_with_larger_budget());
                }
                CombinedVerdict::Error => {
                    assert_eq!(
                        ev.targets()[0].acceptance(),
                        &TargetAcceptance::NotEvaluated {
                            reason: NotEvaluatedReason::CheckerExecutionError,
                            resource_exhausted: false,
                        }
                    );
                }
                CombinedVerdict::Declined => {
                    assert_eq!(
                        ev.targets()[0].acceptance(),
                        &TargetAcceptance::NotMet {
                            reasons: vec![NotMetReason::CheckerDeclined]
                        }
                    );
                }
            }
        }
    }

    // 5. Platform check: HostUnisolated rejected under krino.device-default, DeviceIsolated Met.
    let EvaluationOutcome::Evaluated(ev_plat_fail) =
        evaluate_acceptance(&device_policy, &dual_ok, &clean_facts).unwrap()
    else {
        panic!("evaluated");
    };
    assert_eq!(
        ev_plat_fail.targets()[0].acceptance(),
        &TargetAcceptance::NotMet {
            reasons: vec![NotMetReason::PlatformNotSatisfied]
        }
    );
    let dual_dev = make_dual(
        binding.clone(),
        ExecutionPlatform::DeviceIsolated,
        ConRonOutcome::Accepted,
        ParanoidOutcome::Accepted,
        "",
        false,
    );
    let EvaluationOutcome::Evaluated(ev_plat_ok) =
        evaluate_acceptance(&device_policy, &dual_dev, &clean_facts).unwrap()
    else {
        panic!("evaluated");
    };
    assert!(matches!(ev_plat_ok.overall(), OverallAcceptance::Met(_)));

    // 6. All 25 CompareErrorKind variants (24 unit + ExportLoad).
    let mut all_cmp_kinds: Vec<CompareErrorKind> = ALL_COMPARE_ERROR_KINDS.to_vec();
    all_cmp_kinds.push(CompareErrorKind::ExportLoad(
        ExportLoadErrorKind::DigestMismatch,
    ));
    assert_eq!(all_cmp_kinds.len(), 25);
    let mut mismatch_count = 0usize;
    let mut unavail_count = 0usize;
    for kind in all_cmp_kinds {
        match classify_compare_error_kind(kind) {
            Ok(mk) => {
                mismatch_count += 1;
                let facts = build_worker_facts(
                    &binding,
                    None,
                    &[SyntheticTargetSpec {
                        name: "T".into(),
                        standard: Vec::new(),
                        has_sorry: false,
                        impersonated_std: Vec::new(),
                        legacy_native: Vec::new(),
                        native_assumptions: Vec::new(),
                        custom_assumptions: Vec::new(),
                        cmp: SyntheticCmpSpec::Mismatch(mk),
                    }],
                    &[],
                );
                let EvaluationOutcome::Evaluated(ev) =
                    evaluate_acceptance(&policy, &dual_ok, &facts).unwrap()
                else {
                    panic!("evaluated");
                };
                assert_eq!(
                    ev.targets()[0].acceptance(),
                    &TargetAcceptance::NotMet {
                        reasons: vec![NotMetReason::StatementMismatch(mk)]
                    }
                );
            }
            Err(uk) => {
                unavail_count += 1;
                let facts = build_worker_facts(
                    &binding,
                    None,
                    &[SyntheticTargetSpec {
                        name: "T".into(),
                        standard: Vec::new(),
                        has_sorry: false,
                        impersonated_std: Vec::new(),
                        legacy_native: Vec::new(),
                        native_assumptions: Vec::new(),
                        custom_assumptions: Vec::new(),
                        cmp: SyntheticCmpSpec::Unavailable(uk),
                    }],
                    &[],
                );
                let EvaluationOutcome::Evaluated(ev) =
                    evaluate_acceptance(&policy, &dual_ok, &facts).unwrap()
                else {
                    panic!("evaluated");
                };
                if uk == CompareUnavailableKind::IndexOverflow {
                    assert_eq!(
                        ev.targets()[0].acceptance(),
                        &TargetAcceptance::NotEvaluated {
                            reason: NotEvaluatedReason::AnalysisResourceExhausted,
                            resource_exhausted: true,
                        }
                    );
                } else {
                    assert_eq!(
                        ev.targets()[0].acceptance(),
                        &TargetAcceptance::NotEvaluated {
                            reason: NotEvaluatedReason::ComparisonUnavailable,
                            resource_exhausted: false,
                        }
                    );
                }
            }
        }
    }
    assert_eq!(mismatch_count, 14);
    assert_eq!(unavail_count, 11);
    assert_eq!(ALL_COMPARE_MISMATCH_KINDS.len(), 14);
    assert_eq!(ALL_COMPARE_UNAVAILABLE_KINDS.len(), 16);

    // 7. All 8 AnalysisErrorKind variants + worker-level unavailability & is_resource_exhausted().
    let mut all_ana_kinds: Vec<AnalysisErrorKind> = ALL_ANALYSIS_ERROR_KINDS.to_vec();
    all_ana_kinds.push(AnalysisErrorKind::ExportLoad(
        ExportLoadErrorKind::DigestMismatch,
    ));
    assert_eq!(all_ana_kinds.len(), 8);
    for ak in all_ana_kinds {
        let mapped = AnalysisUnavailableKind::from_analysis_error_kind(ak);
        let facts = AnalysisFacts::unavailable(
            binding.clone(),
            mapped,
            "err",
            CompareUnavailableKind::NotRun,
            "not run",
            MemoryEnforcementStatus::EnforcedCgroupV2,
        );
        let EvaluationOutcome::Evaluated(ev) =
            evaluate_acceptance(&policy, &dual_ok, &facts).unwrap()
        else {
            panic!("evaluated");
        };
        assert_eq!(
            ev.targets()[0].acceptance(),
            &TargetAcceptance::NotEvaluated {
                reason: NotEvaluatedReason::AnalysisUnavailable,
                resource_exhausted: false,
            }
        );
    }
    assert_eq!(ALL_ANALYSIS_UNAVAILABLE_KINDS.len(), 13);

    for reason in ALL_NOT_EVALUATED_REASONS {
        assert_eq!(
            reason.is_resource_exhausted(),
            reason == NotEvaluatedReason::AnalysisResourceExhausted
        );
    }

    // Both unavailable: comparison resource-exhausted wins over non-resource analysis unavailable!
    let both_unavail = AnalysisFacts::unavailable(
        binding.clone(),
        AnalysisUnavailableKind::WorkerFailed,
        "proof failed",
        CompareUnavailableKind::WorkerResourceExhausted,
        "compare oom",
        MemoryEnforcementStatus::EnforcedCgroupV2,
    );
    let EvaluationOutcome::Evaluated(ev_oom) =
        evaluate_acceptance(&policy, &dual_ok, &both_unavail).unwrap()
    else {
        panic!("evaluated");
    };
    assert_eq!(
        ev_oom.targets()[0].acceptance(),
        &TargetAcceptance::NotEvaluated {
            reason: NotEvaluatedReason::AnalysisResourceExhausted,
            resource_exhausted: true,
        }
    );
    assert_eq!(
        ev_oom.overall(),
        &OverallAcceptance::NotEvaluated {
            resource_exhausted: true
        }
    );

    // MemoryLimitUnenforcedForLargeExport & ResultTooLarge map distinctly with resource_exhausted=false.
    for (ak, expected_reason) in [
        (
            AnalysisUnavailableKind::MemoryLimitUnenforcedForLargeExport,
            NotEvaluatedReason::MemoryLimitUnenforcedForLargeExport,
        ),
        (
            AnalysisUnavailableKind::ResultTooLarge,
            NotEvaluatedReason::AnalysisResultTooLarge,
        ),
    ] {
        let f = AnalysisFacts::unavailable(
            binding.clone(),
            ak,
            "note",
            CompareUnavailableKind::NotRun,
            "note",
            MemoryEnforcementStatus::UnenforcedNoCgroup,
        );
        let EvaluationOutcome::Evaluated(ev) = evaluate_acceptance(&policy, &dual_ok, &f).unwrap()
        else {
            panic!("evaluated");
        };
        assert_eq!(
            ev.targets()[0].acceptance(),
            &TargetAcceptance::NotEvaluated {
                reason: expected_reason,
                resource_exhausted: false,
            }
        );
    }
}

#[test]
fn con_ron_stderr_parser_verbatim_probe_lines_and_negatives() {
    // Verbatim lines captured from pinned con-ron (45af676e) runs.
    let native_decide = "con-ron: declined: non-standard axiom (uses_native._native.native_decide.ax_1_1), apparently added by the `native_decide` tactic; con-leche does not support such axioms at the moment [at axiom uses_native._native.native_decide.ax_1_1, fold position 68] (--verified) t=0.029s\n";
    assert_eq!(
        parse_con_ron_decline_stderr(native_decide, false),
        ConRonDeclineParsed::NonStandardAxiom {
            con_ron_name: "uses_native._native.native_decide.ax_1_1".into(),
            tactic: Some("native_decide".into()),
        }
    );

    let decide_plus_native = "con-ron: declined: non-standard axiom (uses_decide_native._native.decide.ax_1_1), apparently added by the `decide +native` tactic; con-leche does not support such axioms at the moment [at axiom uses_decide_native._native.decide.ax_1_1, fold position 68] (--verified) t=0.024s\n";
    assert_eq!(
        parse_con_ron_decline_stderr(decide_plus_native, false),
        ConRonDeclineParsed::NonStandardAxiom {
            con_ron_name: "uses_decide_native._native.decide.ax_1_1".into(),
            tactic: Some("decide +native".into()),
        }
    );

    let bv_decide = "con-ron: declined: non-standard axiom (uses_bv_sat._native.bv_decide.ax_1_5), apparently added by the `bv_decide` tactic; con-leche does not support such axioms at the moment [at axiom uses_bv_sat._native.bv_decide.ax_1_5, fold position 9134] (--verified) t=3.817s\n";
    assert_eq!(
        parse_con_ron_decline_stderr(bv_decide, false),
        ConRonDeclineParsed::NonStandardAxiom {
            con_ron_name: "uses_bv_sat._native.bv_decide.ax_1_5".into(),
            tactic: Some("bv_decide".into()),
        }
    );

    let custom_ax = "con-ron: declined: non-standard axiom (my_custom_ax); con-leche does not support such axioms at the moment [at axiom my_custom_ax, fold position 11] (--verified) t=0.022s\n";
    assert_eq!(
        parse_con_ron_decline_stderr(custom_ax, false),
        ConRonDeclineParsed::NonStandardAxiom {
            con_ron_name: "my_custom_ax".into(),
            tactic: None,
        }
    );

    let unused_ax = "con-ron: 2 declarations hoisted ahead of the pinned Nat operations they ground: Nat.mul._f, Nat.mul\ncon-ron: declined: non-standard axiom (unused_ax); con-leche does not support such axioms at the moment [at axiom unused_ax, fold position 14] (--verified) t=0.022s\n";
    assert_eq!(
        parse_con_ron_decline_stderr(unused_ax, false),
        ConRonDeclineParsed::NonStandardAxiom {
            con_ron_name: "unused_ax".into(),
            tactic: None,
        }
    );

    let sorry_line = "con-ron: declined: use of the sorryAx axiom in value of later [at theorem later, fold position 286] (--verified) t=0.049s\n";
    assert_eq!(
        parse_con_ron_decline_stderr(sorry_line, false),
        ConRonDeclineParsed::SorryAxUse {
            decl: "later".into(),
        }
    );

    let shape_mismatch = "con-ron: declined: standard axiom shape mismatch [at axiom propext, fold position 11] (--verified) t=0.022s\n";
    assert_eq!(
        parse_con_ron_decline_stderr(shape_mismatch, false),
        ConRonDeclineParsed::StandardAxiomShapeMismatch {
            con_ron_name: "propext".into(),
        }
    );

    // `[at fold position <digits>]` variant also accepted cleanly.
    let fold_only = "con-ron: declined: non-standard axiom (my_ax); con-leche does not support such axioms at the moment [at fold position 9] (--verified) t=0.011s\n";
    assert_eq!(
        parse_con_ron_decline_stderr(fold_only, false),
        ConRonDeclineParsed::NonStandardAxiom {
            con_ron_name: "my_ax".into(),
            tactic: None,
        }
    );

    // Truncated stderr always returns Truncated.
    assert_eq!(
        parse_con_ron_decline_stderr(custom_ax, true),
        ConRonDeclineParsed::Truncated
    );

    // Negative cases: missing `--`, `--trusted`, mismatched `at axiom`, trailing junk,
    // weird tactic spoofing, wrong fractional digit count, CR byte, multiple lines.
    let negatives = [
        // Missing leading double hyphen in `(verified)`
        "con-ron: declined: non-standard axiom (my_custom_ax); con-leche does not support such axioms at the moment [at axiom my_custom_ax, fold position 11] (verified) t=0.022s\n",
        // `--trusted` instead of `--verified`
        "con-ron: declined: non-standard axiom (my_custom_ax); con-leche does not support such axioms at the moment [at axiom my_custom_ax, fold position 11] (--trusted) t=0.022s\n",
        // Mismatched `at axiom` name
        "con-ron: declined: non-standard axiom (my_custom_ax); con-leche does not support such axioms at the moment [at axiom other_ax, fold position 11] (--verified) t=0.022s\n",
        // Mismatched sorry decl name
        "con-ron: declined: use of the sorryAx axiom in value of later [at theorem other, fold position 286] (--verified) t=0.049s\n",
        // Unknown kind in sorry bracket
        "con-ron: declined: use of the sorryAx axiom in value of later [at lemma later, fold position 286] (--verified) t=0.049s\n",
        // Trailing junk
        "con-ron: declined: non-standard axiom (my_custom_ax); con-leche does not support such axioms at the moment [at axiom my_custom_ax, fold position 11] (--verified) t=0.022s extra\n",
        // Two fractional digits instead of three
        "con-ron: declined: non-standard axiom (my_custom_ax); con-leche does not support such axioms at the moment [at axiom my_custom_ax, fold position 11] (--verified) t=0.02s\n",
        // Carriage return
        "con-ron: declined: non-standard axiom (my_custom_ax); con-leche does not support such axioms at the moment [at axiom my_custom_ax, fold position 11] (--verified) t=0.022s\r\n",
        // Duplicate declined lines
        "con-ron: declined: non-standard axiom (a); con-leche does not support such axioms at the moment [at axiom a, fold position 1] (--verified) t=0.001s\ncon-ron: declined: non-standard axiom (b); con-leche does not support such axioms at the moment [at axiom b, fold position 2] (--verified) t=0.002s\n",
        // Weird tactic containing `)` and backticks trying to spoof `<name>`
        "con-ron: declined: non-standard axiom (real_ax), apparently added by the `bad)tactic` spoof` tactic; con-leche does not support such axioms at the moment [at axiom fake_ax, fold position 11] (--verified) t=0.022s\n",
    ];
    for neg in negatives {
        assert_eq!(
            parse_con_ron_decline_stderr(neg, false),
            ConRonDeclineParsed::Unrecognized,
            "should reject: {neg:?}"
        );
    }
}

#[test]
fn intra_target_precedence_and_multi_violation_ordering() {
    let default = default_resolved();
    let constructive = resolve_policy(None, Some(&named_spec(POLICY_CONSTRUCTIVE))).unwrap();
    let strict_c = resolve_policy(None, Some(&named_spec(POLICY_STRICT_CONSTRUCTIVE))).unwrap();
    let binding = SealBinding::new(
        sha256(b"prec-seal"),
        sha256(b"prec-proof"),
        Some(sha256(b"prec-stmt")),
        vec!["T".into()],
    )
    .unwrap();

    // Error + Compare::Mismatch => CheckerExecutionError (Level 3 beats Level 7).
    let dual_err = make_dual(
        binding.clone(),
        ExecutionPlatform::HostUnisolated,
        ConRonOutcome::Error,
        ParanoidOutcome::Accepted,
        "",
        false,
    );
    let facts_mismatch = build_worker_facts(
        &binding,
        None,
        &[SyntheticTargetSpec {
            name: "T".into(),
            standard: Vec::new(),
            has_sorry: false,
            impersonated_std: Vec::new(),
            legacy_native: Vec::new(),
            native_assumptions: Vec::new(),
            custom_assumptions: Vec::new(),
            cmp: SyntheticCmpSpec::Mismatch(CompareMismatchKind::TargetTypeMismatch),
        }],
        &[],
    );
    let EvaluationOutcome::Evaluated(ev_err) =
        evaluate_acceptance(&default, &dual_err, &facts_mismatch).unwrap()
    else {
        panic!("evaluated");
    };
    assert_eq!(
        ev_err.targets()[0].acceptance(),
        &TargetAcceptance::NotEvaluated {
            reason: NotEvaluatedReason::CheckerExecutionError,
            resource_exhausted: false,
        }
    );

    // Rejected + Analysis::Unavailable => CheckerRejected with checker_disagreement=true.
    let dual_rej = make_dual(
        binding.clone(),
        ExecutionPlatform::HostUnisolated,
        ConRonOutcome::Rejected,
        ParanoidOutcome::Accepted,
        "",
        false,
    );
    let facts_unavail = AnalysisFacts::unavailable(
        binding.clone(),
        AnalysisUnavailableKind::WorkerFailed,
        "boom",
        CompareUnavailableKind::NotRun,
        "not run",
        MemoryEnforcementStatus::EnforcedCgroupV2,
    );
    let EvaluationOutcome::Evaluated(ev_rej) =
        evaluate_acceptance(&default, &dual_rej, &facts_unavail).unwrap()
    else {
        panic!("evaluated");
    };
    assert!(ev_rej.checker_disagreement());
    assert_eq!(
        ev_rej.targets()[0].acceptance(),
        &TargetAcceptance::NotMet {
            reasons: vec![NotMetReason::CheckerRejected]
        }
    );

    // ResourceExhausted + non-standard axiom => CheckerResourceExhausted + retryable=true.
    let dual_res = make_dual(
        binding.clone(),
        ExecutionPlatform::HostUnisolated,
        ConRonOutcome::ResourceExhausted,
        ParanoidOutcome::Accepted,
        "",
        false,
    );
    let facts_custom = build_worker_facts(
        &binding,
        None,
        &[SyntheticTargetSpec {
            name: "T".into(),
            standard: Vec::new(),
            has_sorry: false,
            impersonated_std: Vec::new(),
            legacy_native: Vec::new(),
            native_assumptions: Vec::new(),
            custom_assumptions: vec!["my_custom_ax".into()],
            cmp: SyntheticCmpSpec::Match,
        }],
        &[],
    );
    let EvaluationOutcome::Evaluated(ev_res) =
        evaluate_acceptance(&default, &dual_res, &facts_custom).unwrap()
    else {
        panic!("evaluated");
    };
    assert!(ev_res.retryable_with_larger_budget());
    assert_eq!(
        ev_res.targets()[0].acceptance(),
        &TargetAcceptance::NotMet {
            reasons: vec![NotMetReason::CheckerResourceExhausted]
        }
    );

    // Multi-violation: sorryAx + my_custom_ax + Classical.choice under krino.constructive.
    let facts_multi = build_worker_facts(
        &binding,
        None,
        &[SyntheticTargetSpec {
            name: "T".into(),
            standard: vec![StandardAxiomKind::ClassicalChoice],
            has_sorry: true,
            impersonated_std: Vec::new(),
            legacy_native: Vec::new(),
            native_assumptions: Vec::new(),
            custom_assumptions: vec!["my_custom_ax".into()],
            cmp: SyntheticCmpSpec::Match,
        }],
        &[],
    );
    for stderr in [
        "con-ron: declined: use of the sorryAx axiom in value of T [at theorem T, fold position 12] (--verified) t=0.012s\n",
        "con-ron: declined: non-standard axiom (my_custom_ax); con-leche does not support such axioms at the moment [at axiom my_custom_ax, fold position 11] (--verified) t=0.022s\n",
    ] {
        let dual_dec = make_dual(
            binding.clone(),
            ExecutionPlatform::HostUnisolated,
            ConRonOutcome::Declined,
            ParanoidOutcome::Accepted,
            stderr,
            false,
        );
        let EvaluationOutcome::Evaluated(ev) =
            evaluate_acceptance(&constructive, &dual_dec, &facts_multi).unwrap()
        else {
            panic!("evaluated");
        };
        assert!(!ev.checker_analyzer_discrepancy());
        assert_eq!(
            ev.targets()[0].acceptance(),
            &TargetAcceptance::NotMet {
                reasons: vec![
                    NotMetReason::SorryAxPresent,
                    NotMetReason::DisallowedStandardAxiom(StandardAxiomKind::ClassicalChoice),
                    NotMetReason::CustomAxiomPresent,
                ]
            }
        );
    }

    // Classical.choice + native_decide under krino.constructive vs krino.strict-constructive.
    let facts_nat_choice = build_worker_facts(
        &binding,
        None,
        &[SyntheticTargetSpec {
            name: "T".into(),
            standard: vec![StandardAxiomKind::ClassicalChoice],
            has_sorry: false,
            impersonated_std: Vec::new(),
            legacy_native: Vec::new(),
            native_assumptions: vec!["T._native.native_decide.ax_1_1".into()],
            custom_assumptions: Vec::new(),
            cmp: SyntheticCmpSpec::Match,
        }],
        &[],
    );
    let dual_nat = make_dual(
        binding.clone(),
        ExecutionPlatform::HostUnisolated,
        ConRonOutcome::Declined,
        ParanoidOutcome::Accepted,
        "con-ron: declined: non-standard axiom (T._native.native_decide.ax_1_1), apparently added by the `native_decide` tactic; con-leche does not support such axioms at the moment [at axiom T._native.native_decide.ax_1_1, fold position 68] (--verified) t=0.029s\n",
        false,
    );
    let EvaluationOutcome::Evaluated(ev_c) =
        evaluate_acceptance(&constructive, &dual_nat, &facts_nat_choice).unwrap()
    else {
        panic!("evaluated");
    };
    assert_eq!(
        ev_c.targets()[0].acceptance(),
        &TargetAcceptance::NotMet {
            reasons: vec![
                NotMetReason::DisallowedStandardAxiom(StandardAxiomKind::ClassicalChoice),
                NotMetReason::NativeAxiomPresent,
            ]
        }
    );
    let EvaluationOutcome::Evaluated(ev_sc) =
        evaluate_acceptance(&strict_c, &dual_nat, &facts_nat_choice).unwrap()
    else {
        panic!("evaluated");
    };
    assert_eq!(
        ev_sc.targets()[0].acceptance(),
        &TargetAcceptance::NotMet {
            reasons: vec![
                NotMetReason::DisallowedStandardAxiom(StandardAxiomKind::ClassicalChoice),
                NotMetReason::NativeAxiomPresent,
                NotMetReason::RelativeDisallowedByPolicy,
            ]
        }
    );
}

#[test]
fn multi_target_interactions_and_fail_fast_sibling_orderings() {
    let default = default_resolved();
    let binding = SealBinding::new(
        sha256(b"mt-seal"),
        sha256(b"mt-proof"),
        Some(sha256(b"mt-stmt")),
        vec!["T1".into(), "T2".into()],
    )
    .unwrap();

    // 1. Clean T1 + custom T2 (con-ron declines on ax_custom): T1 gets ExportDeclinedByOtherDeclaration,
    //    T2 gets HoldsRelativeTo([ax_custom]), overall NotMet.
    let facts_clean_custom = build_worker_facts(
        &binding,
        None,
        &[
            SyntheticTargetSpec {
                name: "T1".into(),
                standard: Vec::new(),
                has_sorry: false,
                impersonated_std: Vec::new(),
                legacy_native: Vec::new(),
                native_assumptions: Vec::new(),
                custom_assumptions: Vec::new(),
                cmp: SyntheticCmpSpec::Match,
            },
            SyntheticTargetSpec {
                name: "T2".into(),
                standard: Vec::new(),
                has_sorry: false,
                impersonated_std: Vec::new(),
                legacy_native: Vec::new(),
                native_assumptions: Vec::new(),
                custom_assumptions: vec!["ax_custom".into()],
                cmp: SyntheticCmpSpec::Match,
            },
        ],
        &[],
    );
    let dual_ax = make_dual(
        binding.clone(),
        ExecutionPlatform::HostUnisolated,
        ConRonOutcome::Declined,
        ParanoidOutcome::Accepted,
        "con-ron: declined: non-standard axiom (ax_custom); con-leche does not support such axioms at the moment [at axiom ax_custom, fold position 11] (--verified) t=0.022s\n",
        false,
    );
    let EvaluationOutcome::Evaluated(ev_cc) =
        evaluate_acceptance(&default, &dual_ax, &facts_clean_custom).unwrap()
    else {
        panic!("evaluated");
    };
    assert_eq!(
        ev_cc.targets()[0].acceptance(),
        &TargetAcceptance::NotMet {
            reasons: vec![NotMetReason::ExportDeclinedByOtherDeclaration]
        }
    );
    assert!(matches!(
        ev_cc.targets()[1].acceptance(),
        TargetAcceptance::HoldsRelativeTo(tok) if tok.assumptions().len() == 1
    ));
    assert!(!ev_cc.checker_analyzer_discrepancy());
    assert_eq!(ev_cc.overall(), &OverallAcceptance::NotMet);

    // 2. Two targets using different custom axioms (ax_1 vs ax_2), con-ron first-hits ax_1:
    //    T1 -> HoldsRelativeTo([ax_1]), T2 -> NotMet([CustomAxiomPresent, ExportDeclinedByOtherDeclaration]).
    let facts_two_custom = build_worker_facts(
        &binding,
        None,
        &[
            SyntheticTargetSpec {
                name: "T1".into(),
                standard: Vec::new(),
                has_sorry: false,
                impersonated_std: Vec::new(),
                legacy_native: Vec::new(),
                native_assumptions: Vec::new(),
                custom_assumptions: vec!["ax_1".into()],
                cmp: SyntheticCmpSpec::Match,
            },
            SyntheticTargetSpec {
                name: "T2".into(),
                standard: Vec::new(),
                has_sorry: false,
                impersonated_std: Vec::new(),
                legacy_native: Vec::new(),
                native_assumptions: Vec::new(),
                custom_assumptions: vec!["ax_2".into()],
                cmp: SyntheticCmpSpec::Match,
            },
        ],
        &[],
    );
    let dual_ax1 = make_dual(
        binding.clone(),
        ExecutionPlatform::HostUnisolated,
        ConRonOutcome::Declined,
        ParanoidOutcome::Accepted,
        "con-ron: declined: non-standard axiom (ax_1); con-leche does not support such axioms at the moment [at axiom ax_1, fold position 10] (--verified) t=0.020s\n",
        false,
    );
    let EvaluationOutcome::Evaluated(ev_2c) =
        evaluate_acceptance(&default, &dual_ax1, &facts_two_custom).unwrap()
    else {
        panic!("evaluated");
    };
    assert!(matches!(
        ev_2c.targets()[0].acceptance(),
        TargetAcceptance::HoldsRelativeTo(_)
    ));
    assert_eq!(
        ev_2c.targets()[1].acceptance(),
        &TargetAcceptance::NotMet {
            reasons: vec![
                NotMetReason::CustomAxiomPresent,
                NotMetReason::ExportDeclinedByOtherDeclaration,
            ]
        }
    );
    assert!(!ev_2c.checker_analyzer_discrepancy());

    // 3. One sorryAx + one clean target (con-ron declines on sorryAx):
    //    T1 -> NotMet([SorryAxPresent]), T2 -> NotMet([ExportDeclinedByOtherDeclaration]), discrepancy=false.
    let facts_sorry_clean = build_worker_facts(
        &binding,
        None,
        &[
            SyntheticTargetSpec {
                name: "T1".into(),
                standard: Vec::new(),
                has_sorry: true,
                impersonated_std: Vec::new(),
                legacy_native: Vec::new(),
                native_assumptions: Vec::new(),
                custom_assumptions: Vec::new(),
                cmp: SyntheticCmpSpec::Match,
            },
            SyntheticTargetSpec {
                name: "T2".into(),
                standard: Vec::new(),
                has_sorry: false,
                impersonated_std: Vec::new(),
                legacy_native: Vec::new(),
                native_assumptions: Vec::new(),
                custom_assumptions: Vec::new(),
                cmp: SyntheticCmpSpec::Match,
            },
        ],
        &[],
    );
    let dual_sorry = make_dual(
        binding.clone(),
        ExecutionPlatform::HostUnisolated,
        ConRonOutcome::Declined,
        ParanoidOutcome::Accepted,
        "con-ron: declined: use of the sorryAx axiom in value of T1 [at theorem T1, fold position 40] (--verified) t=0.030s\n",
        false,
    );
    let EvaluationOutcome::Evaluated(ev_sc) =
        evaluate_acceptance(&default, &dual_sorry, &facts_sorry_clean).unwrap()
    else {
        panic!("evaluated");
    };
    assert_eq!(
        ev_sc.targets()[0].acceptance(),
        &TargetAcceptance::NotMet {
            reasons: vec![NotMetReason::SorryAxPresent]
        }
    );
    assert_eq!(
        ev_sc.targets()[1].acceptance(),
        &TargetAcceptance::NotMet {
            reasons: vec![NotMetReason::ExportDeclinedByOtherDeclaration]
        }
    );
    assert!(!ev_sc.checker_analyzer_discrepancy());

    // 4. Two targets with one swapped statement in BOTH orderings ([good, swapped] and [swapped, good])
    //    using real in-process `analyze_export` + `compare_exports` + `AnalysisFacts::from_in_process`!
    let proof_lines = [
        r#"{"in":1,"str":{"pre":0,"str":"GoodThm"}}"#,
        r#"{"in":2,"str":{"pre":0,"str":"SwapThm"}}"#,
        r#"{"il":1,"succ":0}"#,
        r#"{"ie":0,"sort":0}"#,
        r#"{"ie":1,"sort":1}"#,
        r#"{"thm":{"name":1,"levelParams":[],"type":0,"value":0,"all":[1]}}"#,
        r#"{"thm":{"name":2,"levelParams":[],"type":0,"value":0,"all":[2]}}"#,
    ];
    let stmt_lines = [
        r#"{"in":1,"str":{"pre":0,"str":"GoodThm"}}"#,
        r#"{"in":2,"str":{"pre":0,"str":"SwapThm"}}"#,
        r#"{"in":3,"str":{"pre":0,"str":"sorryAx"}}"#,
        r#"{"il":1,"succ":0}"#,
        r#"{"ie":0,"sort":0}"#,
        r#"{"ie":1,"sort":1}"#,
        r#"{"ie":2,"const":{"name":3,"us":[]}}"#,
        r#"{"axiom":{"name":3,"levelParams":[],"type":0,"isUnsafe":false}}"#,
        r#"{"thm":{"name":1,"levelParams":[],"type":0,"value":2,"all":[1]}}"#,
        // SwapThm statement type differs (Sort 1 vs Sort 0)!
        r#"{"thm":{"name":2,"levelParams":[],"type":1,"value":2,"all":[2]}}"#,
    ];
    for order in [["GoodThm", "SwapThm"], ["SwapThm", "GoodThm"]] {
        let proof = parse_export(&proof_lines, &order);
        let stmt = parse_export(&stmt_lines, &order);
        let (manifest, seal_digest) = make_manifest(&proof, Some(&stmt), &order);
        let analysis = analyze_export(&proof).unwrap();
        let cmp_err = compare_exports(&proof, &stmt).unwrap_err();
        let facts = AnalysisFacts::from_in_process(
            &manifest,
            seal_digest,
            &proof,
            Ok(&analysis),
            Err(&cmp_err),
            MemoryEnforcementStatus::EnforcedCgroupV2,
        )
        .unwrap();
        let dual = make_dual(
            facts.seal_binding().clone(),
            ExecutionPlatform::HostUnisolated,
            ConRonOutcome::Accepted,
            ParanoidOutcome::Accepted,
            "",
            false,
        );
        let EvaluationOutcome::Evaluated(ev) =
            evaluate_acceptance(&default, &dual, &facts).unwrap()
        else {
            panic!("evaluated");
        };
        let swap_idx = order.iter().position(|&t| t == "SwapThm").unwrap();
        let good_idx = 1 - swap_idx;
        assert_eq!(
            ev.targets()[swap_idx].acceptance(),
            &TargetAcceptance::NotMet {
                reasons: vec![NotMetReason::StatementMismatch(
                    CompareMismatchKind::TargetTypeMismatch
                )]
            }
        );
        assert_eq!(
            ev.targets()[good_idx].acceptance(),
            &TargetAcceptance::NotEvaluated {
                reason: NotEvaluatedReason::ComparisonAbortedBySiblingFailure,
                resource_exhausted: false,
            }
        );
        assert_eq!(ev.overall(), &OverallAcceptance::NotMet);
    }

    // Exercise `from_in_process_inputs` with computed proof analysis + worker OOM comparison.
    let single_proof = parse_export(&proof_lines, &["GoodThm"]);
    let (single_manifest, single_digest) = make_manifest(&single_proof, None, &["GoodThm"]);
    let single_analysis = analyze_export(&single_proof).unwrap();
    let oom_cmp_facts = AnalysisFacts::from_in_process_inputs(
        &single_manifest,
        single_digest,
        &single_proof,
        ProofAnalysisInput::Computed(&single_analysis),
        ComparisonInput::Unavailable {
            kind: CompareUnavailableKind::WorkerResourceExhausted,
            note: "comparison worker oom",
        },
        MemoryEnforcementStatus::EnforcedCgroupV2,
    )
    .unwrap();
    let single_dual = make_dual(
        oom_cmp_facts.seal_binding().clone(),
        ExecutionPlatform::HostUnisolated,
        ConRonOutcome::Accepted,
        ParanoidOutcome::Accepted,
        "",
        false,
    );
    let EvaluationOutcome::Evaluated(ev_oom) =
        evaluate_acceptance(&default, &single_dual, &oom_cmp_facts).unwrap()
    else {
        panic!("evaluated");
    };
    assert_eq!(
        ev_oom.targets()[0].acceptance(),
        &TargetAcceptance::NotEvaluated {
            reason: NotEvaluatedReason::AnalysisResourceExhausted,
            resource_exhausted: true,
        }
    );
}

#[test]
fn pre_truncation_flags_preserve_sorry_past_cap_32() {
    // 35 custom axioms ax_00..ax_34 plus sorryAx (lexicographically after ax_34, so omitted
    // from the 32-item display slice): pre-truncation `has_sorry_ax` MUST still yield SorryAxPresent!
    let mut lines: Vec<String> = Vec::new();
    for i in 0..35usize {
        lines.push(format!(
            r#"{{"in":{},"str":{{"pre":0,"str":"ax_{i:02}"}}}}"#,
            i + 1
        ));
    }
    lines.push(r#"{"in":36,"str":{"pre":0,"str":"sorryAx"}}"#.into());
    lines.push(r#"{"in":37,"str":{"pre":0,"str":"BigTarget"}}"#.into());
    lines.push(r#"{"ie":0,"sort":0}"#.into());
    for i in 1..=36usize {
        lines.push(format!(r#"{{"ie":{i},"const":{{"name":{i},"us":[]}}}}"#));
    }
    // Fold all 36 constants into one expression chain.
    let mut prev = 1usize;
    let mut next_ie = 37usize;
    for i in 2..=36usize {
        lines.push(format!(
            r#"{{"ie":{next_ie},"app":{{"fn":{prev},"arg":{i}}}}}"#
        ));
        prev = next_ie;
        next_ie += 1;
    }
    for i in 1..=36usize {
        lines.push(format!(
            r#"{{"axiom":{{"name":{i},"levelParams":[],"type":0,"isUnsafe":false}}}}"#
        ));
    }
    lines.push(format!(
        r#"{{"thm":{{"name":37,"levelParams":[],"type":0,"value":{prev},"all":[37]}}}}"#
    ));

    let stmt_lines = [
        r#"{"in":1,"str":{"pre":0,"str":"sorryAx"}}"#,
        r#"{"in":2,"str":{"pre":0,"str":"BigTarget"}}"#,
        r#"{"ie":0,"sort":0}"#,
        r#"{"ie":1,"const":{"name":1,"us":[]}}"#,
        r#"{"axiom":{"name":1,"levelParams":[],"type":0,"isUnsafe":false}}"#,
        r#"{"thm":{"name":2,"levelParams":[],"type":0,"value":1,"all":[2]}}"#,
    ];

    let proof_refs: Vec<&str> = lines.iter().map(String::as_str).collect();
    let proof = parse_export(&proof_refs, &["BigTarget"]);
    let stmt = parse_export(&stmt_lines, &["BigTarget"]);
    let (manifest, seal_digest) = make_manifest(&proof, Some(&stmt), &["BigTarget"]);
    let analysis = analyze_export(&proof).unwrap();
    let cmp = compare_exports(&proof, &stmt).unwrap();
    let facts = AnalysisFacts::from_in_process(
        &manifest,
        seal_digest,
        &proof,
        Ok(&analysis),
        Ok(&cmp),
        MemoryEnforcementStatus::EnforcedCgroupV2,
    )
    .unwrap();

    // Also verify JSON encode/decode preserves pre-truncation flags past cap 32!
    let encoded = facts.to_worker_json().unwrap();
    let decoded = AnalysisFacts::from_worker_json_bytes(encoded.as_bytes()).unwrap();
    assert_eq!(facts, decoded);

    // Check sorryAx is indeed omitted from the 32-item truncated list while has_sorry_ax is true.
    let krino_check::facts::AnalysisRunState::Completed {
        proof_analysis: krino_check::facts::ProofAnalysisOutcome::Computed { targets, .. },
        ..
    } = decoded.state()
    else {
        panic!("computed");
    };
    let tf = &targets[0];
    assert!(tf.has_sorry_ax());
    assert!(tf.has_custom_other());
    assert!(tf.axioms().is_truncated());
    assert_eq!(tf.axioms().entries().len(), 32);
    assert_eq!(tf.axioms().total_count(), 36);
    assert!(
        tf.axioms()
            .entries()
            .iter()
            .all(|a| a.class() != AxiomClass::SorryAx)
    );
    assert!(tf.assumptions().is_truncated());
    assert_eq!(tf.assumptions().entries().len(), 32);
    assert_eq!(tf.assumptions().total_count(), 35);

    // Declined on ax_00 (in visible prefix) -> SorryAxPresent + CustomAxiomPresent + AssumptionsIncomplete.
    let policy = default_resolved();
    let dual_prefix = make_dual(
        decoded.seal_binding().clone(),
        ExecutionPlatform::HostUnisolated,
        ConRonOutcome::Declined,
        ParanoidOutcome::Accepted,
        "con-ron: declined: non-standard axiom (ax_00); con-leche does not support such axioms at the moment [at axiom ax_00, fold position 11] (--verified) t=0.022s\n",
        false,
    );
    let EvaluationOutcome::Evaluated(ev_p) =
        evaluate_acceptance(&policy, &dual_prefix, &decoded).unwrap()
    else {
        panic!("evaluated");
    };
    assert_eq!(
        ev_p.targets()[0].acceptance(),
        &TargetAcceptance::NotMet {
            reasons: vec![
                NotMetReason::SorryAxPresent,
                NotMetReason::CustomAxiomPresent,
                NotMetReason::AssumptionsIncomplete,
            ]
        }
    );

    // Declined on ax_34 (in truncated tail of assumptions) -> SorryAxPresent + CustomAxiomPresent + CheckerDeclined, discrepancy=false!
    let dual_tail = make_dual(
        decoded.seal_binding().clone(),
        ExecutionPlatform::HostUnisolated,
        ConRonOutcome::Declined,
        ParanoidOutcome::Accepted,
        "con-ron: declined: non-standard axiom (ax_34); con-leche does not support such axioms at the moment [at axiom ax_34, fold position 45] (--verified) t=0.022s\n",
        false,
    );
    let EvaluationOutcome::Evaluated(ev_t) =
        evaluate_acceptance(&policy, &dual_tail, &decoded).unwrap()
    else {
        panic!("evaluated");
    };
    assert!(!ev_t.checker_analyzer_discrepancy());
    assert_eq!(
        ev_t.targets()[0].acceptance(),
        &TargetAcceptance::NotMet {
            reasons: vec![
                NotMetReason::SorryAxPresent,
                NotMetReason::CustomAxiomPresent,
                NotMetReason::CheckerDeclined,
            ]
        }
    );
}

#[test]
fn export_non_standard_truncation_by_count_and_by_long_name() {
    let policy = default_resolved();
    let stmt_lines = [
        r#"{"in":1,"str":{"pre":0,"str":"sorryAx"}}"#,
        r#"{"in":2,"str":{"pre":0,"str":"CleanThm"}}"#,
        r#"{"ie":0,"sort":0}"#,
        r#"{"ie":1,"const":{"name":1,"us":[]}}"#,
        r#"{"axiom":{"name":1,"levelParams":[],"type":0,"isUnsafe":false}}"#,
        r#"{"thm":{"name":2,"levelParams":[],"type":0,"value":1,"all":[2]}}"#,
    ];

    // Case 1: 130 (> 128) unused custom axioms in export + CleanThm -> export list truncated -> CheckerDeclined, discrepancy=false.
    let mut lines_130: Vec<String> = Vec::new();
    for i in 0..130usize {
        lines_130.push(format!(
            r#"{{"in":{},"str":{{"pre":0,"str":"unused_{i:03}"}}}}"#,
            i + 1
        ));
    }
    lines_130.push(r#"{"in":131,"str":{"pre":0,"str":"CleanThm"}}"#.into());
    lines_130.push(r#"{"ie":0,"sort":0}"#.into());
    for i in 1..=130usize {
        lines_130.push(format!(
            r#"{{"axiom":{{"name":{i},"levelParams":[],"type":0,"isUnsafe":false}}}}"#
        ));
    }
    lines_130
        .push(r#"{"thm":{"name":131,"levelParams":[],"type":0,"value":0,"all":[131]}}"#.into());

    let refs_130: Vec<&str> = lines_130.iter().map(String::as_str).collect();
    let proof_130 = parse_export(&refs_130, &["CleanThm"]);
    let stmt = parse_export(&stmt_lines, &["CleanThm"]);
    let (m130, d130) = make_manifest(&proof_130, Some(&stmt), &["CleanThm"]);
    let a130 = analyze_export(&proof_130).unwrap();
    let c130 = compare_exports(&proof_130, &stmt).unwrap();
    let f130 = AnalysisFacts::from_in_process(
        &m130,
        d130,
        &proof_130,
        Ok(&a130),
        Ok(&c130),
        MemoryEnforcementStatus::EnforcedCgroupV2,
    )
    .unwrap();
    assert_eq!(a130.export_declared_non_standard_axioms().len(), 130);
    let dual_130 = make_dual(
        f130.seal_binding().clone(),
        ExecutionPlatform::HostUnisolated,
        ConRonOutcome::Declined,
        ParanoidOutcome::Accepted,
        "con-ron: declined: non-standard axiom (unused_129); con-leche does not support such axioms at the moment [at axiom unused_129, fold position 129] (--verified) t=0.022s\n",
        false,
    );
    let EvaluationOutcome::Evaluated(ev_130) =
        evaluate_acceptance(&policy, &dual_130, &f130).unwrap()
    else {
        panic!("evaluated");
    };
    assert_eq!(
        ev_130.targets()[0].acceptance(),
        &TargetAcceptance::NotMet {
            reasons: vec![NotMetReason::CheckerDeclined]
        }
    );
    assert!(!ev_130.checker_analyzer_discrepancy());

    // Case 2: Single unused axiom with a 600-char (> 512) name -> export_non_standard_axioms.truncated == true -> CheckerDeclined, discrepancy=false!
    let long_name = "a".repeat(600);
    let lines_long = [
        format!(r#"{{"in":1,"str":{{"pre":0,"str":"{long_name}"}}}}"#),
        r#"{"in":2,"str":{"pre":0,"str":"CleanThm"}}"#.into(),
        r#"{"ie":0,"sort":0}"#.into(),
        r#"{"axiom":{"name":1,"levelParams":[],"type":0,"isUnsafe":false}}"#.into(),
        r#"{"thm":{"name":2,"levelParams":[],"type":0,"value":0,"all":[2]}}"#.into(),
    ];
    let refs_long: Vec<&str> = lines_long.iter().map(String::as_str).collect();
    let proof_long = parse_export(&refs_long, &["CleanThm"]);
    let (ml, dl) = make_manifest(&proof_long, Some(&stmt), &["CleanThm"]);
    let al = analyze_export(&proof_long).unwrap();
    let cl = compare_exports(&proof_long, &stmt).unwrap();
    let fl = AnalysisFacts::from_in_process(
        &ml,
        dl,
        &proof_long,
        Ok(&al),
        Ok(&cl),
        MemoryEnforcementStatus::EnforcedCgroupV2,
    )
    .unwrap();
    // Encode/decode cycle must succeed for name-truncated export list.
    let fl_json = fl.to_worker_json().unwrap();
    let fl_dec = AnalysisFacts::from_worker_json_bytes(fl_json.as_bytes()).unwrap();
    assert_eq!(fl, fl_dec);
    let krino_check::facts::AnalysisRunState::Completed {
        proof_analysis:
            krino_check::facts::ProofAnalysisOutcome::Computed {
                export_non_standard_axioms,
                ..
            },
        ..
    } = fl_dec.state()
    else {
        panic!("computed");
    };
    assert_eq!(export_non_standard_axioms.total_count(), 1);
    assert!(export_non_standard_axioms.is_truncated());
    assert!(export_non_standard_axioms.full_sequence_sha256().is_some());
    assert!(export_non_standard_axioms.entries().len() <= MAX_EXPORT_NON_STANDARD_AXIOMS);

    let dual_long = make_dual(
        fl_dec.seal_binding().clone(),
        ExecutionPlatform::HostUnisolated,
        ConRonOutcome::Declined,
        ParanoidOutcome::Accepted,
        "con-ron: declined: non-standard axiom (ghost_ax); con-leche does not support such axioms at the moment [at axiom ghost_ax, fold position 1] (--verified) t=0.010s\n",
        false,
    );
    let EvaluationOutcome::Evaluated(ev_long) =
        evaluate_acceptance(&policy, &dual_long, &fl_dec).unwrap()
    else {
        panic!("evaluated");
    };
    assert_eq!(
        ev_long.targets()[0].acceptance(),
        &TargetAcceptance::NotMet {
            reasons: vec![NotMetReason::CheckerDeclined]
        }
    );
    assert!(!ev_long.checker_analyzer_discrepancy());
}

#[test]
fn unexpected_discrepancy_boundaries() {
    let policy = default_resolved();
    let binding = SealBinding::new(
        sha256(b"disc-seal"),
        sha256(b"disc-proof"),
        Some(sha256(b"disc-stmt")),
        vec!["T".into()],
    )
    .unwrap();
    let dual_acc = make_dual(
        binding.clone(),
        ExecutionPlatform::HostUnisolated,
        ConRonOutcome::Accepted,
        ParanoidOutcome::Accepted,
        "",
        false,
    );

    // Accepted + sorryAx / _native / impersonated / custom => discrepancy = true!
    let discrepant_specs = [
        SyntheticTargetSpec {
            name: "T".into(),
            standard: Vec::new(),
            has_sorry: true,
            impersonated_std: Vec::new(),
            legacy_native: Vec::new(),
            native_assumptions: Vec::new(),
            custom_assumptions: Vec::new(),
            cmp: SyntheticCmpSpec::Match,
        },
        SyntheticTargetSpec {
            name: "T".into(),
            standard: Vec::new(),
            has_sorry: false,
            impersonated_std: Vec::new(),
            legacy_native: Vec::new(),
            native_assumptions: vec!["T._native.native_decide.ax_1_1".into()],
            custom_assumptions: Vec::new(),
            cmp: SyntheticCmpSpec::Match,
        },
        SyntheticTargetSpec {
            name: "T".into(),
            standard: Vec::new(),
            has_sorry: false,
            impersonated_std: vec!["propext".into()],
            legacy_native: Vec::new(),
            native_assumptions: Vec::new(),
            custom_assumptions: Vec::new(),
            cmp: SyntheticCmpSpec::Match,
        },
        SyntheticTargetSpec {
            name: "T".into(),
            standard: Vec::new(),
            has_sorry: false,
            impersonated_std: Vec::new(),
            legacy_native: Vec::new(),
            native_assumptions: Vec::new(),
            custom_assumptions: vec!["my_custom_ax".into()],
            cmp: SyntheticCmpSpec::Match,
        },
    ];
    for spec in discrepant_specs {
        let facts = build_worker_facts(&binding, None, &[spec], &[]);
        let EvaluationOutcome::Evaluated(ev) =
            evaluate_acceptance(&policy, &dual_acc, &facts).unwrap()
        else {
            panic!("evaluated");
        };
        assert!(ev.checker_analyzer_discrepancy());
        assert!(ev.targets()[0].checker_analyzer_discrepancy());
        assert_eq!(ev.overall(), &OverallAcceptance::NotMet);
    }

    // Accepted + legacy_native alone => NotMet([LegacyNativeAxiom]), discrepancy = false!
    let legacy_facts = build_worker_facts(
        &binding,
        None,
        &[SyntheticTargetSpec {
            name: "T".into(),
            standard: Vec::new(),
            has_sorry: false,
            impersonated_std: Vec::new(),
            legacy_native: vec!["Lean.trustCompiler".into()],
            native_assumptions: Vec::new(),
            custom_assumptions: Vec::new(),
            cmp: SyntheticCmpSpec::Match,
        }],
        &[],
    );
    let EvaluationOutcome::Evaluated(ev_leg) =
        evaluate_acceptance(&policy, &dual_acc, &legacy_facts).unwrap()
    else {
        panic!("evaluated");
    };
    assert!(!ev_leg.checker_analyzer_discrepancy());
    assert_eq!(
        ev_leg.targets()[0].acceptance(),
        &TargetAcceptance::NotMet {
            reasons: vec![NotMetReason::LegacyNativeAxiom]
        }
    );

    // Declined on named axiom absent from complete untruncated export => discrepancy = true!
    let clean_facts = build_worker_facts(
        &binding,
        None,
        &[SyntheticTargetSpec {
            name: "T".into(),
            standard: Vec::new(),
            has_sorry: false,
            impersonated_std: Vec::new(),
            legacy_native: Vec::new(),
            native_assumptions: Vec::new(),
            custom_assumptions: Vec::new(),
            cmp: SyntheticCmpSpec::Match,
        }],
        &[],
    );
    for stderr in [
        "con-ron: declined: non-standard axiom (phantom_ax); con-leche does not support such axioms at the moment [at axiom phantom_ax, fold position 1] (--verified) t=0.010s\n",
        "con-ron: declined: use of the sorryAx axiom in value of T [at theorem T, fold position 1] (--verified) t=0.010s\n",
        "con-ron: declined: standard axiom shape mismatch [at axiom propext, fold position 1] (--verified) t=0.010s\n",
    ] {
        let dual_ghost = make_dual(
            binding.clone(),
            ExecutionPlatform::HostUnisolated,
            ConRonOutcome::Declined,
            ParanoidOutcome::Accepted,
            stderr,
            false,
        );
        let EvaluationOutcome::Evaluated(ev_ghost) =
            evaluate_acceptance(&policy, &dual_ghost, &clean_facts).unwrap()
        else {
            panic!("evaluated");
        };
        assert!(ev_ghost.checker_analyzer_discrepancy());
        assert_eq!(
            ev_ghost.targets()[0].acceptance(),
            &TargetAcceptance::NotMet {
                reasons: vec![NotMetReason::CheckerDeclined]
            }
        );
    }
}

#[test]
fn analysis_facts_json_codec_and_strict_rejections() {
    let binding = SealBinding::new(
        sha256(b"codec-seal"),
        sha256(b"codec-proof"),
        Some(sha256(b"codec-stmt")),
        vec!["T".into()],
    )
    .unwrap();
    let facts = build_worker_facts(
        &binding,
        None,
        &[SyntheticTargetSpec {
            name: "T".into(),
            standard: vec![StandardAxiomKind::Propext],
            has_sorry: true,
            impersonated_std: Vec::new(),
            legacy_native: Vec::new(),
            native_assumptions: Vec::new(),
            custom_assumptions: vec!["ax_c".into()],
            cmp: SyntheticCmpSpec::Match,
        }],
        &[],
    );

    // Valid encode/decode cycle.
    let json_text = facts.to_worker_json().unwrap();
    let decoded = AnalysisFacts::from_worker_json_bytes(json_text.as_bytes()).unwrap();
    assert_eq!(facts, decoded);

    // > 64 targets rejected as TooManyTargets.
    let too_many: Vec<String> = (0..=MAX_RECORD_TARGETS).map(|i| format!("T_{i}")).collect();
    assert_eq!(
        SealBinding::new(sha256(b"s"), sha256(b"p"), None, too_many)
            .unwrap_err()
            .kind(),
        FactsErrorKind::TooManyTargets
    );

    // > 3 MiB raw buffer rejected as ResultTooLarge before parsing.
    let oversized = vec![b' '; MAX_ANALYSIS_RESULT_BYTES + 1];
    assert_eq!(
        AnalysisFacts::from_worker_json_bytes(&oversized)
            .unwrap_err()
            .kind(),
        FactsErrorKind::ResultTooLarge
    );

    // Cross-seal mismatch rejected by evaluate_acceptance with EvaluateError::SealMismatch.
    let other_binding = SealBinding::new(
        sha256(b"other-seal"),
        sha256(b"codec-proof"),
        Some(sha256(b"codec-stmt")),
        vec!["T".into()],
    )
    .unwrap();
    let dual_other = make_dual(
        other_binding,
        ExecutionPlatform::HostUnisolated,
        ConRonOutcome::Accepted,
        ParanoidOutcome::Accepted,
        "",
        false,
    );
    assert_eq!(
        evaluate_acceptance(&default_resolved(), &dual_other, &facts),
        Err(EvaluateError::SealMismatch)
    );

    // Non-canonical whitespace rejected.
    let with_space = format!(" {json_text}");
    assert_eq!(
        AnalysisFacts::from_worker_json_bytes(with_space.as_bytes())
            .unwrap_err()
            .kind(),
        FactsErrorKind::NotCanonical
    );

    // CR byte rejected.
    let with_cr = format!("{json_text}\r");
    assert_eq!(
        AnalysisFacts::from_worker_json_bytes(with_cr.as_bytes())
            .unwrap_err()
            .kind(),
        FactsErrorKind::InvalidJson
    );

    // Duplicate key rejected.
    let dup =
        r#"{"schema":"krino.analysis-worker-result/0","schema":"krino.analysis-worker-result/0"}"#;
    assert_eq!(
        AnalysisFacts::from_worker_json_bytes(dup.as_bytes())
            .unwrap_err()
            .kind(),
        FactsErrorKind::InvalidJson
    );

    // Unknown schema rejected.
    let bad_schema = json_text.replace(
        ANALYSIS_WORKER_RESULT_SCHEMA,
        "krino.analysis-worker-result/99",
    );
    assert_eq!(
        AnalysisFacts::from_worker_json_bytes(bad_schema.as_bytes())
            .unwrap_err()
            .kind(),
        FactsErrorKind::UnknownSchema
    );

    // Unknown extra key rejected.
    let extra_key = json_text.replacen('{', r#"{"extra":1,"#, 1);
    assert_eq!(
        AnalysisFacts::from_worker_json_bytes(extra_key.as_bytes())
            .unwrap_err()
            .kind(),
        FactsErrorKind::InvalidSchema
    );

    // Missing required key rejected.
    let missing_key = json_text.replacen(r#""memory_enforcement":"enforced_cgroup_v2","#, "", 1);
    assert_eq!(
        AnalysisFacts::from_worker_json_bytes(missing_key.as_bytes())
            .unwrap_err()
            .kind(),
        FactsErrorKind::InvalidSchema
    );

    // Inconsistent pre-truncation flag (axioms list contains sorryAx while has_sorry_ax=false) rejected!
    let bad_flag = json_text.replacen(r#""has_sorry_ax":true"#, r#""has_sorry_ax":false"#, 1);
    assert_eq!(
        AnalysisFacts::from_worker_json_bytes(bad_flag.as_bytes())
            .unwrap_err()
            .kind(),
        FactsErrorKind::InconsistentFlags
    );

    // Oversized name with truncated=false (> MAX_RENDERED_NAME_CHARS) rejected!
    let huge_name = "x".repeat(MAX_RENDERED_NAME_CHARS + 1);
    let oversized_name_json =
        json_text.replacen(r#""text":"ax_c""#, &format!(r#""text":"{huge_name}""#), 1);
    assert_eq!(
        AnalysisFacts::from_worker_json_bytes(oversized_name_json.as_bytes())
            .unwrap_err()
            .kind(),
        FactsErrorKind::InvalidField
    );

    // Standard axiom entry carrying a tampered canonical_digest rejected!
    let propext_hex = expected_standard_axiom_digest(StandardAxiomKind::Propext).to_hex();
    let fake_hex = sha256(b"fake-propext").to_hex();
    let bad_std_digest = json_text.replacen(&propext_hex, &fake_hex, 1);
    assert_eq!(
        AnalysisFacts::from_worker_json_bytes(bad_std_digest.as_bytes())
            .unwrap_err()
            .kind(),
        FactsErrorKind::InconsistentFlags
    );

    // Assumptions total_count > axioms total_count rejected!
    let mut bad_as_json = json_text.clone();
    // Bump assumptions total_count from 1 to 50 with truncated=true and fake sha so cap passes
    // only to hit `as_total > ax_total` (or bump to 4 > ax_total=3 without exceeding cap 32).
    bad_as_json = bad_as_json.replacen(
        r#""full_sequence_sha256":null,"total_count":1,"truncated":false},"axioms""#,
        r#""full_sequence_sha256":null,"total_count":4,"truncated":false},"axioms""#,
        1,
    );
    assert_eq!(
        AnalysisFacts::from_worker_json_bytes(bad_as_json.as_bytes())
            .unwrap_err()
            .kind(),
        FactsErrorKind::InconsistentFlags
    );

    // One-way stored verdict projection works cleanly.
    let clean_facts = build_worker_facts(
        &binding,
        None,
        &[SyntheticTargetSpec {
            name: "T".into(),
            standard: Vec::new(),
            has_sorry: false,
            impersonated_std: Vec::new(),
            legacy_native: Vec::new(),
            native_assumptions: Vec::new(),
            custom_assumptions: vec!["ax_c".into()],
            cmp: SyntheticCmpSpec::Match,
        }],
        &[],
    );
    let dual_rel = make_dual(
        binding,
        ExecutionPlatform::HostUnisolated,
        ConRonOutcome::Declined,
        ParanoidOutcome::Accepted,
        "con-ron: declined: non-standard axiom (ax_c); con-leche does not support such axioms at the moment [at axiom ax_c, fold position 10] (--verified) t=0.010s\n",
        false,
    );
    let EvaluationOutcome::Evaluated(ev_rel) =
        evaluate_acceptance(&default_resolved(), &dual_rel, &clean_facts).unwrap()
    else {
        panic!("evaluated");
    };
    let stored_t = ev_rel.targets()[0].acceptance().to_stored();
    let stored_o = ev_rel.overall().to_stored();
    assert!(matches!(
        stored_t,
        StoredTargetAcceptance::HoldsRelativeTo { ref assumptions }
            if assumptions.len() == 1 && assumptions[0].kind == AssumptionKind::Custom
    ));
    assert!(matches!(
        stored_o,
        StoredOverallAcceptance::HoldsRelativeTo { ref assumptions } if assumptions.len() == 1
    ));
}

#[test]
fn in_process_seal_binding_validation_rejects_mismatched_export_and_digest() {
    let lines_a = [
        r#"{"in":1,"str":{"pre":0,"str":"T"}}"#,
        r#"{"ie":0,"sort":0}"#,
        r#"{"thm":{"name":1,"levelParams":[],"type":0,"value":0,"all":[1]}}"#,
    ];
    let lines_b = [
        r#"{"in":1,"str":{"pre":0,"str":"T"}}"#,
        r#"{"in":2,"str":{"pre":0,"str":"extra_unused"}}"#,
        r#"{"ie":0,"sort":0}"#,
        r#"{"thm":{"name":1,"levelParams":[],"type":0,"value":0,"all":[1]}}"#,
    ];
    let export_a = parse_export(&lines_a, &["T"]);
    let export_b = parse_export(&lines_b, &["T"]);
    let (manifest_a, digest_a) = make_manifest(&export_a, None, &["T"]);
    let analysis_a = analyze_export(&export_a).unwrap();
    let analysis_b = analyze_export(&export_b).unwrap();

    // Manifest A paired with Proof Export B (same target name, different proof SHA-256) => SealMismatch.
    let err_export = AnalysisFacts::from_in_process_inputs(
        &manifest_a,
        digest_a,
        &export_b,
        ProofAnalysisInput::Computed(&analysis_b),
        ComparisonInput::Unavailable {
            kind: CompareUnavailableKind::NotRun,
            note: "not run",
        },
        MemoryEnforcementStatus::EnforcedCgroupV2,
    )
    .unwrap_err();
    assert_eq!(err_export.kind(), FactsErrorKind::SealMismatch);

    // Manifest A paired with wrong seal_digest => SealMismatch.
    let err_digest = AnalysisFacts::from_in_process_inputs(
        &manifest_a,
        sha256(b"wrong-seal-digest"),
        &export_a,
        ProofAnalysisInput::Computed(&analysis_a),
        ComparisonInput::Unavailable {
            kind: CompareUnavailableKind::NotRun,
            note: "not run",
        },
        MemoryEnforcementStatus::EnforcedCgroupV2,
    )
    .unwrap_err();
    assert_eq!(err_digest.kind(), FactsErrorKind::SealMismatch);
}

#[test]
fn worker_json_validates_target_names_and_sibling_abort_consistency() {
    let binding = SealBinding::new(
        sha256(b"mt-valid-seal"),
        sha256(b"mt-valid-proof"),
        Some(sha256(b"mt-valid-stmt")),
        vec!["Alpha".into(), "Beta".into()],
    )
    .unwrap();
    let good = build_worker_facts(
        &binding,
        None,
        &[
            SyntheticTargetSpec {
                name: "Alpha".into(),
                standard: Vec::new(),
                has_sorry: false,
                impersonated_std: Vec::new(),
                legacy_native: Vec::new(),
                native_assumptions: Vec::new(),
                custom_assumptions: Vec::new(),
                cmp: SyntheticCmpSpec::Match,
            },
            SyntheticTargetSpec {
                name: "Beta".into(),
                standard: Vec::new(),
                has_sorry: false,
                impersonated_std: Vec::new(),
                legacy_native: Vec::new(),
                native_assumptions: Vec::new(),
                custom_assumptions: Vec::new(),
                cmp: SyntheticCmpSpec::Match,
            },
        ],
        &[],
    );
    let good_json = good.to_worker_json().unwrap();

    // Swapping target names inside proof_analysis.targets[0] and targets[1] => TargetMismatch!
    let swapped = good_json
        .replacen(r#""text":"Alpha""#, r#""text":"__TMP__""#, 1)
        .replacen(r#""text":"Beta""#, r#""text":"Alpha""#, 1)
        .replacen(r#""text":"__TMP__""#, r#""text":"Beta""#, 1);
    assert_eq!(
        AnalysisFacts::from_worker_json_bytes(swapped.as_bytes())
            .unwrap_err()
            .kind(),
        FactsErrorKind::TargetMismatch
    );

    // Build canonical helper for comparison_targets consistency tests.
    let make_cmp_json = |cmp_targets: Vec<JsonValue>| -> Vec<u8> {
        let pa = j_obj(vec![
            ("kind", JsonValue::String("unavailable".into())),
            ("note", j_bt("not run", false, 0)),
            ("unavailable_kind", JsonValue::String("not_run".into())),
        ]);
        let root = j_obj(vec![
            (
                "memory_enforcement",
                JsonValue::String(MemoryEnforcementStatus::EnforcedCgroupV2.as_str().into()),
            ),
            (
                "schema",
                JsonValue::String(ANALYSIS_WORKER_RESULT_SCHEMA.into()),
            ),
            (
                "seal_binding",
                j_obj(vec![
                    (
                        "proof_sha256",
                        JsonValue::String(binding.proof_sha256().to_hex()),
                    ),
                    (
                        "seal_digest",
                        JsonValue::String(binding.seal_digest().to_hex()),
                    ),
                    (
                        "statement_sha256",
                        JsonValue::String(binding.statement_sha256().unwrap().to_hex()),
                    ),
                    (
                        "targets",
                        JsonValue::Array(vec![
                            JsonValue::String("Alpha".into()),
                            JsonValue::String("Beta".into()),
                        ]),
                    ),
                ]),
            ),
            (
                "state",
                j_obj(vec![
                    ("comparison_targets", JsonValue::Array(cmp_targets)),
                    ("kind", JsonValue::String("completed".into())),
                    ("proof_analysis", pa),
                ]),
            ),
        ]);
        jcs::canonicalize_value(&root).unwrap().into_bytes()
    };

    let mismatch_alpha = j_obj(vec![
        ("kind", JsonValue::String("mismatch".into())),
        (
            "mismatch_kind",
            JsonValue::String("target_type_mismatch".into()),
        ),
        ("note", j_bt("diff", false, 0)),
        ("subject", j_bt("Alpha", false, 0)),
    ]);
    let mismatch_beta = j_obj(vec![
        ("kind", JsonValue::String("mismatch".into())),
        (
            "mismatch_kind",
            JsonValue::String("def_value_mismatch".into()),
        ),
        ("note", j_bt("diff", false, 0)),
        ("subject", j_bt("Beta", false, 0)),
    ]);
    let aborted_alpha_type = j_obj(vec![
        (
            "failing_kind",
            JsonValue::String("target_type_mismatch".into()),
        ),
        ("failing_target", j_bt("Alpha", false, 0)),
        (
            "kind",
            JsonValue::String("aborted_by_sibling_failure".into()),
        ),
    ]);
    let aborted_wrong_target = j_obj(vec![
        (
            "failing_kind",
            JsonValue::String("target_type_mismatch".into()),
        ),
        ("failing_target", j_bt("Beta", false, 0)),
        (
            "kind",
            JsonValue::String("aborted_by_sibling_failure".into()),
        ),
    ]);
    let aborted_wrong_kind = j_obj(vec![
        (
            "failing_kind",
            JsonValue::String("def_value_mismatch".into()),
        ),
        ("failing_target", j_bt("Alpha", false, 0)),
        (
            "kind",
            JsonValue::String("aborted_by_sibling_failure".into()),
        ),
    ]);
    let match_item = j_obj(vec![
        ("compared_dep_count", JsonValue::Number("1".into())),
        ("kind", JsonValue::String("match".into())),
        ("proposition_text", j_bt("Prop", false, 0)),
        (
            "target_type_digest",
            JsonValue::String(sha256(b"t").to_hex()),
        ),
    ]);
    let unavail_item = j_obj(vec![
        ("kind", JsonValue::String("unavailable".into())),
        ("note", j_bt("not run", false, 0)),
        ("unavailable_kind", JsonValue::String("not_run".into())),
    ]);

    // Valid [Mismatch(Alpha, target_type_mismatch), AbortedBySiblingFailure(Alpha, target_type_mismatch)].
    assert!(
        AnalysisFacts::from_worker_json_bytes(&make_cmp_json(vec![
            mismatch_alpha.clone(),
            aborted_alpha_type.clone(),
        ]))
        .is_ok()
    );

    // Three forbidden mixed shapes: [Mismatch, Match], [Mismatch, Mismatch], [Match, Unavailable].
    for bad_pair in [
        vec![mismatch_alpha.clone(), match_item.clone()],
        vec![mismatch_alpha.clone(), mismatch_beta.clone()],
        vec![match_item.clone(), unavail_item],
    ] {
        assert_eq!(
            AnalysisFacts::from_worker_json_bytes(&make_cmp_json(bad_pair))
                .unwrap_err()
                .kind(),
            FactsErrorKind::InconsistentFlags
        );
    }

    // 0 mismatches alongside AbortedBySiblingFailure => InconsistentFlags.
    assert_eq!(
        AnalysisFacts::from_worker_json_bytes(&make_cmp_json(vec![
            match_item,
            aborted_alpha_type.clone(),
        ]))
        .unwrap_err()
        .kind(),
        FactsErrorKind::InconsistentFlags
    );

    // Wrong failing_target => InconsistentFlags.
    assert_eq!(
        AnalysisFacts::from_worker_json_bytes(&make_cmp_json(vec![
            mismatch_alpha.clone(),
            aborted_wrong_target,
        ]))
        .unwrap_err()
        .kind(),
        FactsErrorKind::InconsistentFlags
    );

    // Wrong failing_kind => InconsistentFlags.
    assert_eq!(
        AnalysisFacts::from_worker_json_bytes(&make_cmp_json(vec![
            mismatch_alpha.clone(),
            aborted_wrong_kind,
        ]))
        .unwrap_err()
        .kind(),
        FactsErrorKind::InconsistentFlags
    );

    // 2 mismatches alongside AbortedBySiblingFailure on a 3-target binding => InconsistentFlags.
    let binding3 = SealBinding::new(
        sha256(b"mt3-seal"),
        sha256(b"mt3-proof"),
        Some(sha256(b"mt3-stmt")),
        vec!["Alpha".into(), "Beta".into(), "Gamma".into()],
    )
    .unwrap();
    let root3 = j_obj(vec![
        (
            "memory_enforcement",
            JsonValue::String(MemoryEnforcementStatus::EnforcedCgroupV2.as_str().into()),
        ),
        (
            "schema",
            JsonValue::String(ANALYSIS_WORKER_RESULT_SCHEMA.into()),
        ),
        (
            "seal_binding",
            j_obj(vec![
                (
                    "proof_sha256",
                    JsonValue::String(binding3.proof_sha256().to_hex()),
                ),
                (
                    "seal_digest",
                    JsonValue::String(binding3.seal_digest().to_hex()),
                ),
                (
                    "statement_sha256",
                    JsonValue::String(binding3.statement_sha256().unwrap().to_hex()),
                ),
                (
                    "targets",
                    JsonValue::Array(vec![
                        JsonValue::String("Alpha".into()),
                        JsonValue::String("Beta".into()),
                        JsonValue::String("Gamma".into()),
                    ]),
                ),
            ]),
        ),
        (
            "state",
            j_obj(vec![
                (
                    "comparison_targets",
                    JsonValue::Array(vec![mismatch_alpha, mismatch_beta, aborted_alpha_type]),
                ),
                ("kind", JsonValue::String("completed".into())),
                (
                    "proof_analysis",
                    j_obj(vec![
                        ("kind", JsonValue::String("unavailable".into())),
                        ("note", j_bt("not run", false, 0)),
                        ("unavailable_kind", JsonValue::String("not_run".into())),
                    ]),
                ),
            ]),
        ),
    ]);
    let canon3 = jcs::canonicalize_value(&root3).unwrap();
    assert_eq!(
        AnalysisFacts::from_worker_json_bytes(canon3.as_bytes())
            .unwrap_err()
            .kind(),
        FactsErrorKind::InconsistentFlags
    );
}

#[test]
fn discrepancy_reported_on_levels_7_and_8_but_not_on_unpinned_level_6() {
    let policy = default_resolved();
    let binding = SealBinding::new(
        sha256(b"disc78-seal"),
        sha256(b"disc78-proof"),
        Some(sha256(b"disc78-stmt")),
        vec!["T".into()],
    )
    .unwrap();
    let dual_acc = make_dual(
        binding.clone(),
        ExecutionPlatform::HostUnisolated,
        ConRonOutcome::Accepted,
        ParanoidOutcome::Accepted,
        "",
        false,
    );

    // Level 7: Accepted + pinned + sorryAx + TargetTypeMismatch => NotMet([StatementMismatch]) AND discrepancy = true!
    let facts_l7 = build_worker_facts(
        &binding,
        None,
        &[SyntheticTargetSpec {
            name: "T".into(),
            standard: Vec::new(),
            has_sorry: true,
            impersonated_std: Vec::new(),
            legacy_native: Vec::new(),
            native_assumptions: Vec::new(),
            custom_assumptions: Vec::new(),
            cmp: SyntheticCmpSpec::Mismatch(CompareMismatchKind::TargetTypeMismatch),
        }],
        &[],
    );
    let EvaluationOutcome::Evaluated(ev_l7) =
        evaluate_acceptance(&policy, &dual_acc, &facts_l7).unwrap()
    else {
        panic!("evaluated");
    };
    assert_eq!(
        ev_l7.targets()[0].acceptance(),
        &TargetAcceptance::NotMet {
            reasons: vec![NotMetReason::StatementMismatch(
                CompareMismatchKind::TargetTypeMismatch
            )]
        }
    );
    assert!(ev_l7.targets()[0].checker_analyzer_discrepancy());
    assert!(ev_l7.checker_analyzer_discrepancy());

    // Level 8: Accepted + pinned + sorryAx + ComparisonUnavailable => NotEvaluated AND discrepancy = true!
    let facts_l8 = build_worker_facts(
        &binding,
        None,
        &[SyntheticTargetSpec {
            name: "T".into(),
            standard: Vec::new(),
            has_sorry: true,
            impersonated_std: Vec::new(),
            legacy_native: Vec::new(),
            native_assumptions: Vec::new(),
            custom_assumptions: Vec::new(),
            cmp: SyntheticCmpSpec::Unavailable(CompareUnavailableKind::MissingStatementExport),
        }],
        &[],
    );
    let EvaluationOutcome::Evaluated(ev_l8) =
        evaluate_acceptance(&policy, &dual_acc, &facts_l8).unwrap()
    else {
        panic!("evaluated");
    };
    assert_eq!(
        ev_l8.targets()[0].acceptance(),
        &TargetAcceptance::NotEvaluated {
            reason: NotEvaluatedReason::ComparisonUnavailable,
            resource_exhausted: false,
        }
    );
    assert!(ev_l8.targets()[0].checker_analyzer_discrepancy());
    assert!(ev_l8.checker_analyzer_discrepancy());

    // Level 8 with Declined + phantom axiom absent from untruncated export => discrepancy = true!
    let facts_l8_clean = build_worker_facts(
        &binding,
        None,
        &[SyntheticTargetSpec {
            name: "T".into(),
            standard: Vec::new(),
            has_sorry: false,
            impersonated_std: Vec::new(),
            legacy_native: Vec::new(),
            native_assumptions: Vec::new(),
            custom_assumptions: Vec::new(),
            cmp: SyntheticCmpSpec::Unavailable(CompareUnavailableKind::NotRun),
        }],
        &[],
    );
    let dual_ghost = make_dual(
        binding.clone(),
        ExecutionPlatform::HostUnisolated,
        ConRonOutcome::Declined,
        ParanoidOutcome::Accepted,
        "con-ron: declined: non-standard axiom (phantom_ax); con-leche does not support such axioms at the moment [at axiom phantom_ax, fold position 1] (--verified) t=0.010s\n",
        false,
    );
    let EvaluationOutcome::Evaluated(ev_l8_ghost) =
        evaluate_acceptance(&policy, &dual_ghost, &facts_l8_clean).unwrap()
    else {
        panic!("evaluated");
    };
    assert_eq!(
        ev_l8_ghost.targets()[0].acceptance(),
        &TargetAcceptance::NotEvaluated {
            reason: NotEvaluatedReason::ComparisonUnavailable,
            resource_exhausted: false,
        }
    );
    assert!(ev_l8_ghost.checker_analyzer_discrepancy());

    // Level 6 (UnpinnedChecker) + sorryAx => discrepancy remains false!
    let mut unpinned_cr = pinned_checker_facts(CheckerKind::ConRon, Some(0), None, "", false);
    unpinned_cr.verified_binary_sha256 = None;
    let pinned_par =
        pinned_checker_facts(CheckerKind::LeanCheckerParanoid, Some(0), None, "", false);
    let dual_unpinned = DualCheckFacts::from_synthesized(
        binding,
        ExecutionPlatform::HostUnisolated,
        synthesize(ConRonOutcome::Accepted, ParanoidOutcome::Accepted),
        unpinned_cr,
        pinned_par,
    )
    .unwrap();
    let EvaluationOutcome::Evaluated(ev_l6) =
        evaluate_acceptance(&policy, &dual_unpinned, &facts_l7).unwrap()
    else {
        panic!("evaluated");
    };
    assert_eq!(
        ev_l6.targets()[0].acceptance(),
        &TargetAcceptance::NotMet {
            reasons: vec![NotMetReason::UnpinnedChecker]
        }
    );
    assert!(!ev_l6.checker_analyzer_discrepancy());
}

#[test]
fn inline_policy_name_syntax_rejects_whitespace_uppercase_overlength_and_confusables() {
    let exact_max = "a".repeat(MAX_POLICY_NAME_LEN);
    assert!(resolve_policy(Some(&PolicySpec::Inline(base_inline(&exact_max))), None).is_ok());

    let over_max = "a".repeat(MAX_POLICY_NAME_LEN + 1);
    let invalid_names = [
        " krino.default",       // leading space spoofing built-in
        "team.policy ",         // trailing space
        "Krino.default",        // uppercase spoofing built-in
        "Team.Strict",          // uppercase
        &over_max,              // 65 chars > 64 cap
        "kr\u{0456}no.default", // Cyrillic confusable small i
        "team/policy",          // disallowed slash
    ];
    for bad_name in invalid_names {
        let spec = PolicySpec::Inline(base_inline(bad_name));
        assert_eq!(
            resolve_policy(Some(&spec), None),
            Err(PolicyError::InvalidName {
                name: bad_name.to_string(),
            }),
            "should reject inline policy name {bad_name:?}"
        );
        assert_eq!(
            resolve_policy(None, Some(&spec)),
            Err(PolicyError::InvalidName {
                name: bad_name.to_string(),
            }),
            "restricted layer should also reject {bad_name:?}"
        );
    }
}

#[test]
fn dual_check_facts_rejects_contradictory_checker_exit_status() {
    let binding = SealBinding::new(
        sha256(b"status-seal"),
        sha256(b"status-proof"),
        None,
        vec!["T".into()],
    )
    .unwrap();
    let acc_syn = synthesize(ConRonOutcome::Accepted, ParanoidOutcome::Accepted);
    let dec_syn = synthesize(ConRonOutcome::Declined, ParanoidOutcome::Accepted);

    let ok_cr_acc = || pinned_checker_facts(CheckerKind::ConRon, Some(0), None, "", false);
    let ok_cr_dec = || pinned_checker_facts(CheckerKind::ConRon, Some(2), None, "", false);
    let ok_par_acc =
        || pinned_checker_facts(CheckerKind::LeanCheckerParanoid, Some(0), None, "", false);

    // con-ron Accepted requires exit 0, no signal, zero_declarations=false.
    for mutate in [
        (|c: &mut CheckerRunFacts| c.exit_code = Some(2)) as fn(&mut CheckerRunFacts),
        (|c: &mut CheckerRunFacts| c.signal = Some(15)) as fn(&mut CheckerRunFacts),
        (|c: &mut CheckerRunFacts| c.zero_declarations = true) as fn(&mut CheckerRunFacts),
    ] {
        let mut cr = ok_cr_acc();
        mutate(&mut cr);
        assert_eq!(
            DualCheckFacts::from_synthesized(
                binding.clone(),
                ExecutionPlatform::HostUnisolated,
                acc_syn,
                cr,
                ok_par_acc(),
            )
            .unwrap_err()
            .kind(),
            FactsErrorKind::InconsistentFlags
        );
    }

    // leanchecker-paranoid Accepted requires exit 0, no signal, zero_declarations=false.
    for mutate in [
        (|p: &mut CheckerRunFacts| p.exit_code = Some(1)) as fn(&mut CheckerRunFacts),
        (|p: &mut CheckerRunFacts| p.signal = Some(9)) as fn(&mut CheckerRunFacts),
        (|p: &mut CheckerRunFacts| p.zero_declarations = true) as fn(&mut CheckerRunFacts),
    ] {
        let mut par = ok_par_acc();
        mutate(&mut par);
        assert_eq!(
            DualCheckFacts::from_synthesized(
                binding.clone(),
                ExecutionPlatform::HostUnisolated,
                acc_syn,
                ok_cr_acc(),
                par,
            )
            .unwrap_err()
            .kind(),
            FactsErrorKind::InconsistentFlags
        );
    }

    // con-ron Declined requires exit 2 and no signal.
    for mutate in [
        (|c: &mut CheckerRunFacts| c.exit_code = Some(0)) as fn(&mut CheckerRunFacts),
        (|c: &mut CheckerRunFacts| c.exit_code = Some(1)) as fn(&mut CheckerRunFacts),
        (|c: &mut CheckerRunFacts| c.signal = Some(15)) as fn(&mut CheckerRunFacts),
    ] {
        let mut cr = ok_cr_dec();
        mutate(&mut cr);
        assert_eq!(
            DualCheckFacts::from_synthesized(
                binding.clone(),
                ExecutionPlatform::HostUnisolated,
                dec_syn,
                cr,
                ok_par_acc(),
            )
            .unwrap_err()
            .kind(),
            FactsErrorKind::InconsistentFlags
        );
    }
}
