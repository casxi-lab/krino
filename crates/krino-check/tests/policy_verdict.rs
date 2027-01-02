#![forbid(unsafe_code)]

//! Comprehensive tests for acceptance policy v0 (`krino_check::policy`),
//! cross-process checking/analysis facts (`krino_check::facts`), and
//! exhaustive combination-table verdict evaluation (`krino_check::verdict`).

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::Cursor;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use krino_check::analyze::{
    ALL_ANALYSIS_ERROR_KINDS, AnalysisErrorKind, AxiomClass, StandardAxiomKind, analyze_export,
    analyze_export_targets, analyze_handoff_proof, expected_standard_axiom_digest,
};
use krino_check::checker::{
    CheckerKind, CombinedVerdict, ConRonOutcome, ParanoidOutcome, synthesize,
};
use krino_check::compare::{
    ALL_COMPARE_ERROR_KINDS, CompareErrorKind, compare_export_targets, compare_exports,
    compare_handoff,
};
use krino_check::export::{
    ExportLimits, ExportLoadErrorKind, NameComponent, ParsedExport, parse_export_stream,
};
use krino_check::facts::{
    ALL_ANALYSIS_UNAVAILABLE_KINDS, ALL_COMPARE_MISMATCH_KINDS, ALL_COMPARE_UNAVAILABLE_KINDS,
    ANALYSIS_WORKER_RESULT_SCHEMA, AnalysisFacts, AnalysisUnavailableKind, AssumptionKind,
    CheckerRunFacts, CompareMismatchKind, CompareUnavailableKind, ComparisonInput, DualCheckFacts,
    DualCheckRunnerErrorKind, ExecutionPlatform, FactsErrorKind, MAX_ANALYSIS_RESULT_BYTES,
    MAX_EXPORT_NON_STANDARD_AXIOMS, MAX_RECORD_TARGETS, MemoryEnforcementStatus,
    ProofAnalysisInput, ProofAnalysisSnapshot, SealBinding, classify_compare_error_kind,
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
use krino_check::seal::{
    ExportFileEntry, SEAL_SCHEMA, SealBundleRequest, SealError, SealManifest, open_for_check,
    seal_export_bundle,
};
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
        ConRonOutcome::ResourceExhausted => (None, None),
        ConRonOutcome::Error => (Some(3), None),
    }
}

fn paranoid_exit_status(out: ParanoidOutcome) -> (Option<i32>, Option<i32>) {
    match out {
        ParanoidOutcome::Accepted => (Some(0), None),
        ParanoidOutcome::NotAccepted => (Some(1), None),
        ParanoidOutcome::ResourceExhausted => (None, None),
        ParanoidOutcome::Error => (Some(2), None),
    }
}

fn sample_seal_error() -> SealError {
    SealManifest::from_canonical_json_bytes(b"{}").unwrap_err()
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
                let mut imp_sorted = t.impersonated_std.clone();
                imp_sorted.sort();
                imp_sorted.dedup();
                let mut leg_sorted = t.legacy_native.clone();
                leg_sorted.sort();
                leg_sorted.dedup();
                for imp in &imp_sorted {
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
                for leg in &leg_sorted {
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
                        JsonValue::Array(imp_sorted.iter().map(|s| j_bt(s, false, 0)).collect()),
                    ),
                    (
                        "legacy_native_con_ron_names",
                        JsonValue::Array(leg_sorted.iter().map(|s| j_bt(s, false, 0)).collect()),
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
                    (
                        "target_name_sha256",
                        JsonValue::String(sha256(t.name.as_bytes()).to_hex()),
                    ),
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
            SyntheticCmpSpec::AbortedBySiblingFailure(failing, mk) => {
                let failing_idx = targets
                    .iter()
                    .position(|x| &x.name == failing)
                    .expect("failing target in synthetic targets");
                j_obj(vec![
                    ("failing_kind", JsonValue::String(mk.as_str().into())),
                    ("failing_target", j_bt(failing, false, 0)),
                    (
                        "failing_target_index",
                        JsonValue::Number(failing_idx.to_string()),
                    ),
                    (
                        "kind",
                        JsonValue::String("aborted_by_sibling_failure".into()),
                    ),
                ])
            }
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

    // Named unknown / version errors abort on BOTH document and restricted layers.
    for (doc, res) in [
        (
            Some(PolicySpec::Named {
                name: "krino.missing".into(),
                version: 0,
                expected_digest: None,
            }),
            None,
        ),
        (
            None,
            Some(PolicySpec::Named {
                name: "krino.missing".into(),
                version: 0,
                expected_digest: None,
            }),
        ),
    ] {
        assert!(matches!(
            resolve_policy(doc.as_ref(), res.as_ref()),
            Err(PolicyError::UnknownPolicy { .. })
        ));
    }
    for (doc, res) in [
        (
            Some(PolicySpec::Named {
                name: POLICY_CONSTRUCTIVE.into(),
                version: 2,
                expected_digest: None,
            }),
            None,
        ),
        (
            None,
            Some(PolicySpec::Named {
                name: POLICY_CONSTRUCTIVE.into(),
                version: 2,
                expected_digest: None,
            }),
        ),
    ] {
        assert!(matches!(
            resolve_policy(doc.as_ref(), res.as_ref()),
            Err(PolicyError::UnknownVersion { .. })
        ));
    }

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
    type InlineMutator = fn(&mut InlinePolicyInput);
    let cases: [(&str, InlineMutator, &[&'static str]); 6] = [
        (
            "bad_axiom",
            |p| p.allowed_axioms.push("choice'".to_string()),
            &["allowed_axioms"],
        ),
        (
            "missing_checker",
            |p| {
                p.require_checkers.remove(&CheckerKind::ConRon);
            },
            &["require_checkers"],
        ),
        (
            "allow_admitted",
            |p| p.forbid_admitted = false,
            &["forbid_admitted"],
        ),
        (
            "allow_native",
            |p| p.forbid_native = false,
            &["forbid_native"],
        ),
        (
            "skip_stmt",
            |p| p.require_statement_match = false,
            &["require_statement_match"],
        ),
        (
            "all_five",
            |p| {
                p.allowed_axioms.push("sorryAx".to_string());
                p.require_checkers.clear();
                p.forbid_admitted = false;
                p.forbid_native = false;
                p.require_statement_match = false;
            },
            &[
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
                fields: expected_fields.to_vec(),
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

    // Directed per-field partial-order flip pairs across all 7 semantic fields
    // (does not rely on random-seed hits to detect a dropped field comparison).
    let strict_base = AcceptancePolicy {
        name: "dir.strict".to_string(),
        version: POLICY_VERSION,
        allowed_axioms: [StandardAxiomKind::Propext].into_iter().collect(),
        require_checkers: CheckerKind::ALL.into_iter().collect(),
        forbid_admitted: true,
        forbid_native: true,
        require_statement_match: true,
        admit_relative: false,
        require_platform: PolicyPlatform::Device,
    };
    type PolicyFlip = (&'static str, fn(&mut AcceptancePolicy));
    let field_flips: [PolicyFlip; 7] = [
        ("allowed_axioms", |p| {
            p.allowed_axioms.insert(StandardAxiomKind::ClassicalChoice);
        }),
        ("require_checkers", |p| {
            p.require_checkers.remove(&CheckerKind::ConRon);
        }),
        ("forbid_admitted", |p| p.forbid_admitted = false),
        ("forbid_native", |p| p.forbid_native = false),
        ("require_statement_match", |p| {
            p.require_statement_match = false
        }),
        ("admit_relative", |p| p.admit_relative = true),
        ("require_platform", |p| {
            p.require_platform = PolicyPlatform::Host
        }),
    ];
    for (field, loosen) in field_flips {
        let mut loose = strict_base.clone();
        loosen(&mut loose);
        assert!(
            stricter_or_equal(&strict_base, &loose),
            "strict_base must be >= loose when flipping {field}"
        );
        assert!(
            !stricter_or_equal(&loose, &strict_base),
            "loose must NOT be >= strict_base when flipping {field}"
        );
    }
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

    // Direct 7-field AcceptancePolicy lattice test covering all requirement
    // fields (including non-default require_checkers, forbid_admitted,
    // forbid_native, require_statement_match).
    let make_raw_policy = |rng: &mut XorShift64, idx: usize| {
        let mut allowed_axioms = BTreeSet::new();
        for kind in [
            StandardAxiomKind::Propext,
            StandardAxiomKind::ClassicalChoice,
            StandardAxiomKind::QuotSound,
        ] {
            if rng.bool() {
                allowed_axioms.insert(kind);
            }
        }
        let mut require_checkers = BTreeSet::new();
        for checker in CheckerKind::ALL {
            if rng.bool() {
                require_checkers.insert(checker);
            }
        }
        AcceptancePolicy {
            name: format!("raw.p{idx}"),
            version: POLICY_VERSION,
            allowed_axioms,
            require_checkers,
            forbid_admitted: rng.bool(),
            forbid_native: rng.bool(),
            require_statement_match: rng.bool(),
            admit_relative: rng.bool(),
            require_platform: if rng.bool() {
                PolicyPlatform::Device
            } else {
                PolicyPlatform::Host
            },
        }
    };
    for trial in 0..2048usize {
        let ra = make_raw_policy(&mut rng, trial * 3);
        let rb = make_raw_policy(&mut rng, trial * 3 + 1);
        let rc = make_raw_policy(&mut rng, trial * 3 + 2);
        assert!(stricter_or_equal(&ra, &ra));
        assert_eq!(
            stricter_or_equal(&ra, &rb) && stricter_or_equal(&rb, &ra),
            ra.requirements_eq(&rb)
        );
        if stricter_or_equal(&ra, &rb) && stricter_or_equal(&rb, &rc) {
            assert!(stricter_or_equal(&ra, &rc));
        }
        let rab = meet_policies(&ra, &rb);
        assert_eq!(rab, meet_policies(&rb, &ra));
        assert_eq!(meet_policies(&ra, &ra), ra);
        assert_eq!(
            meet_policies(&rab, &rc),
            meet_policies(&ra, &meet_policies(&rb, &rc))
        );
        assert!(stricter_or_equal(&rab, &ra));
        assert!(stricter_or_equal(&rab, &rb));
        if stricter_or_equal(&rc, &ra) && stricter_or_equal(&rc, &rb) {
            assert!(stricter_or_equal(&rc, &rab));
        }
    }

    let (mut met_hits, mut rel_hits, mut not_met_hits, mut not_eval_hits) = (0usize, 0, 0, 0);
    let (mut rel_custom_only, mut rel_native_only, mut rel_both) = (0usize, 0, 0);
    let (mut overall_met_hits, mut overall_rel_hits) = (0usize, 0);
    let expected_assumptions_for =
        |spec: &SyntheticTargetSpec| -> Vec<(String, String, AssumptionKind, Digest)> {
            let mut expected = Vec::new();
            for nat in &spec.native_assumptions {
                expected.push((
                    nat.clone(),
                    nat.clone(),
                    AssumptionKind::Native,
                    sha256(format!("nat:{nat}").as_bytes()),
                ));
            }
            for cus in &spec.custom_assumptions {
                expected.push((
                    cus.clone(),
                    cus.clone(),
                    AssumptionKind::Custom,
                    sha256(format!("cus:{cus}").as_bytes()),
                ));
            }
            expected.sort();
            expected
        };
    let actual_assumptions = |tok: &krino_check::verdict::RelativeToken| {
        tok.assumptions()
            .iter()
            .map(|a| {
                (
                    a.name().as_str().to_string(),
                    a.con_ron_name().as_str().to_string(),
                    a.kind(),
                    a.canonical_digest(),
                )
            })
            .collect::<Vec<_>>()
    };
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

        // Randomize check facts (platform, Accepted vs Declined with diverse stderr,
        // standard axioms, custom/native/sorry/impersonated/legacy, cmp).
        let platform = if rng.bool() {
            ExecutionPlatform::DeviceIsolated
        } else {
            ExecutionPlatform::HostUnisolated
        };
        let (con_ron_out, stderr) = match rng.next() % 8 {
            0..=1 => (ConRonOutcome::Accepted, ""),
            2..=3 => (
                ConRonOutcome::Declined,
                "con-ron: declined: non-standard axiom (ax_custom); con-leche does not support such axioms at the moment [at axiom ax_custom, fold position 11] (--verified) t=0.022s\n",
            ),
            4..=5 => (
                ConRonOutcome::Declined,
                "con-ron: declined: non-standard axiom (T._native.bv_decide.ax_1), apparently added by the `bv_decide` tactic; con-leche does not support such axioms at the moment [at axiom T._native.bv_decide.ax_1, fold position 19] (--verified) t=0.025s\n",
            ),
            6 => (
                ConRonOutcome::Declined,
                "con-ron: declined: use of the sorryAx axiom in value of T0 [at theorem T0, fold position 12] (--verified) t=0.012s\n",
            ),
            _ => (
                ConRonOutcome::Declined,
                "con-ron: declined: standard axiom shape mismatch [at axiom propext, fold position 5] (--verified) t=0.010s\n",
            ),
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
        let use_imp_propext = rng.next().is_multiple_of(12);
        let make_target = |rng: &mut XorShift64, name: &str, cmp: SyntheticCmpSpec| {
            let mut stds = Vec::new();
            if !use_imp_propext && rng.next().is_multiple_of(4) {
                stds.push(StandardAxiomKind::Propext);
            }
            if rng.next().is_multiple_of(4) {
                stds.push(StandardAxiomKind::ClassicalChoice);
            }
            if rng.next().is_multiple_of(4) {
                stds.push(StandardAxiomKind::QuotSound);
            }
            let custom = if rng.next() % 5 < 2 {
                vec!["ax_custom".to_string()]
            } else {
                Vec::new()
            };
            let native = if rng.next() % 5 < 2 {
                vec!["T._native.bv_decide.ax_1".to_string()]
            } else {
                Vec::new()
            };
            let imp = if use_imp_propext && rng.bool() {
                vec!["propext".to_string()]
            } else {
                Vec::new()
            };
            let leg = if rng.next().is_multiple_of(16) {
                vec!["Lean.trustCompiler".to_string()]
            } else {
                Vec::new()
            };
            SyntheticTargetSpec {
                name: name.to_string(),
                standard: stds,
                has_sorry: rng.next().is_multiple_of(8),
                impersonated_std: imp,
                legacy_native: leg,
                native_assumptions: native,
                custom_assumptions: custom,
                cmp,
            }
        };
        let t0 = make_target(&mut rng, "T0", cmp0);
        let t1 = make_target(&mut rng, "T1", cmp1);
        let target_specs = [t0, t1];
        let expected_per_target: Vec<_> =
            target_specs.iter().map(expected_assumptions_for).collect();
        let facts = build_worker_facts(&binding, None, &target_specs, &[]);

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

        let mut strict_overall_expected = BTreeSet::new();
        for ((ts, tl), exp_assumps) in ev_strict
            .targets()
            .iter()
            .zip(ev_loose.targets())
            .zip(&expected_per_target)
        {
            for acc in [ts.acceptance(), tl.acceptance()] {
                if let TargetAcceptance::NotMet { reasons } = acc {
                    assert!(!reasons.is_empty());
                    assert!(
                        reasons.windows(2).all(|w| w[0] < w[1]),
                        "NotMet reasons must be strictly ascending: {reasons:?}"
                    );
                }
                if let TargetAcceptance::HoldsRelativeTo(tok) = acc {
                    assert_eq!(
                        &actual_assumptions(tok),
                        exp_assumps,
                        "HoldsRelativeTo must carry exact independently generated assumptions"
                    );
                }
            }
            match ts.acceptance() {
                TargetAcceptance::Met(_) => met_hits += 1,
                TargetAcceptance::HoldsRelativeTo(rs) => {
                    rel_hits += 1;
                    let has_cus = rs
                        .assumptions()
                        .iter()
                        .any(|a| a.kind() == AssumptionKind::Custom);
                    let has_nat = rs
                        .assumptions()
                        .iter()
                        .any(|a| a.kind() == AssumptionKind::Native);
                    match (has_cus, has_nat) {
                        (true, false) => rel_custom_only += 1,
                        (false, true) => rel_native_only += 1,
                        (true, true) => rel_both += 1,
                        (false, false) => panic!("HoldsRelativeTo must be non-empty"),
                    }
                    strict_overall_expected.extend(exp_assumps.iter().cloned());
                }
                TargetAcceptance::NotMet { .. } => not_met_hits += 1,
                TargetAcceptance::NotEvaluated { .. } => not_eval_hits += 1,
            }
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
        match ev_strict.overall() {
            OverallAcceptance::Met(_) => {
                overall_met_hits += 1;
                assert!(matches!(ev_loose.overall(), OverallAcceptance::Met(_)));
            }
            OverallAcceptance::HoldsRelativeTo(otok) => {
                overall_rel_hits += 1;
                let expected_union: Vec<_> = strict_overall_expected.into_iter().collect();
                assert_eq!(
                    actual_assumptions(otok),
                    expected_union,
                    "overall HoldsRelativeTo must match independent target union"
                );
            }
            _ => {}
        }
    }
    assert!(met_hits >= 50, "expected >=50 Met hits, got {met_hits}");
    assert!(
        rel_hits >= 25,
        "expected >=25 HoldsRelativeTo hits, got {rel_hits}"
    );
    assert!(
        rel_custom_only >= 10,
        "expected >=10 custom-only HoldsRelativeTo hits, got {rel_custom_only}"
    );
    assert!(
        rel_native_only >= 10,
        "expected >=10 native-only HoldsRelativeTo hits, got {rel_native_only}"
    );
    assert!(
        rel_both >= 5,
        "expected >=5 mixed custom+native HoldsRelativeTo hits, got {rel_both}"
    );
    assert!(
        overall_met_hits >= 5,
        "expected >=5 overall Met hits, got {overall_met_hits}"
    );
    assert!(
        overall_rel_hits >= 5,
        "expected >=5 overall HoldsRelativeTo hits, got {overall_rel_hits}"
    );
    assert!(not_met_hits >= 500);
    assert!(not_eval_hits >= 500);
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
        type PinMutator = fn(&mut CheckerRunFacts, &mut CheckerRunFacts);
        let mutations: [PinMutator; 8] = [
            |c, _| c.pinned_revision = None,
            |c, _| c.pinned_revision = Some("0000000".into()),
            |c, _| c.verified_binary_sha256 = None,
            |c, _| c.verified_binary_sha256 = Some(sha256(b"fake-con-ron")),
            |_, p| p.pinned_revision = None,
            |_, p| p.pinned_revision = Some("1111111".into()),
            |_, p| p.verified_binary_sha256 = None,
            |_, p| p.verified_binary_sha256 = Some(sha256(b"fake-paranoid")),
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

    // 1–3. Exhaustive 4x3 run-state precedence matrix (Levels 1..=3a).
    let seal_err = sample_seal_error();
    let dual_ok = make_dual(
        binding.clone(),
        ExecutionPlatform::HostUnisolated,
        ConRonOutcome::Accepted,
        ParanoidOutcome::Accepted,
        "",
        false,
    );
    let dual_cancel = DualCheckFacts::cancelled(binding.clone(), ExecutionPlatform::HostUnisolated);
    let dual_inv = DualCheckFacts::invalidated(
        binding.clone(),
        ExecutionPlatform::HostUnisolated,
        &seal_err,
    );
    let dual_rerr = DualCheckFacts::runner_error(
        binding.clone(),
        ExecutionPlatform::HostUnisolated,
        DualCheckRunnerErrorKind::JobLayerError,
    );
    let ana_cancel =
        AnalysisFacts::cancelled(binding.clone(), MemoryEnforcementStatus::EnforcedCgroupV2);
    let ana_inv = AnalysisFacts::invalidated(
        binding.clone(),
        &seal_err,
        MemoryEnforcementStatus::EnforcedCgroupV2,
    );

    let state_matrix: [(&DualCheckFacts, &AnalysisFacts, Option<NotEvaluatedReason>); 12] = [
        (&dual_cancel, &ana_cancel, None),
        (&dual_cancel, &ana_inv, None),
        (&dual_cancel, &clean_facts, None),
        (&dual_inv, &ana_cancel, None),
        (
            &dual_inv,
            &ana_inv,
            Some(NotEvaluatedReason::SealInvalidated),
        ),
        (
            &dual_inv,
            &clean_facts,
            Some(NotEvaluatedReason::SealInvalidated),
        ),
        (&dual_rerr, &ana_cancel, None),
        (
            &dual_rerr,
            &ana_inv,
            Some(NotEvaluatedReason::SealInvalidated),
        ),
        (
            &dual_rerr,
            &clean_facts,
            Some(NotEvaluatedReason::CheckerExecutionError),
        ),
        (&dual_ok, &ana_cancel, None),
        (
            &dual_ok,
            &ana_inv,
            Some(NotEvaluatedReason::SealInvalidated),
        ),
        (&dual_ok, &clean_facts, None), // checked as Met below
    ];
    for (idx, (d, a, expected_ne)) in state_matrix.into_iter().enumerate() {
        let out = evaluate_acceptance(&policy, d, a).unwrap();
        if idx == 11 {
            let EvaluationOutcome::Evaluated(ev) = out else {
                panic!("completed x completed must evaluate");
            };
            assert!(matches!(ev.overall(), OverallAcceptance::Met(_)));
        } else if let Some(reason) = expected_ne {
            let EvaluationOutcome::Evaluated(ev) = out else {
                panic!("cell {idx} expected NotEvaluated({reason:?})");
            };
            assert_eq!(
                ev.targets()[0].acceptance(),
                &TargetAcceptance::NotEvaluated {
                    reason,
                    resource_exhausted: false,
                },
                "cell {idx}"
            );
        } else {
            assert_eq!(out, EvaluationOutcome::Cancelled, "cell {idx}");
        }
    }

    // 3b. Exhaustive 2x4 analysis x comparison matrix (Levels 7..=9),
    //     explicitly proving Level 7 (StatementMismatch) beats Level 8 (AnalysisUnavailable).
    let mt_binding = SealBinding::new(
        sha256(b"m2x4-seal"),
        sha256(b"m2x4-proof"),
        Some(sha256(b"m2x4-stmt")),
        vec!["T0".into(), "T1".into()],
    )
    .unwrap();
    let mt_dual_ok = make_dual(
        mt_binding.clone(),
        ExecutionPlatform::HostUnisolated,
        ConRonOutcome::Accepted,
        ParanoidOutcome::Accepted,
        "",
        false,
    );
    let make_clean_spec = |name: &str, cmp: SyntheticCmpSpec| SyntheticTargetSpec {
        name: name.into(),
        standard: Vec::new(),
        has_sorry: false,
        impersonated_std: Vec::new(),
        legacy_native: Vec::new(),
        native_assumptions: Vec::new(),
        custom_assumptions: Vec::new(),
        cmp,
    };
    for proof_unavail in [None, Some(AnalysisUnavailableKind::WorkerFailed)] {
        // Match
        let f_match = build_worker_facts(
            &mt_binding,
            proof_unavail,
            &[
                make_clean_spec("T0", SyntheticCmpSpec::Match),
                make_clean_spec("T1", SyntheticCmpSpec::Match),
            ],
            &[],
        );
        let EvaluationOutcome::Evaluated(ev_m) =
            evaluate_acceptance(&policy, &mt_dual_ok, &f_match).unwrap()
        else {
            panic!("evaluated");
        };
        if proof_unavail.is_some() {
            assert_eq!(
                ev_m.targets()[0].acceptance(),
                &TargetAcceptance::NotEvaluated {
                    reason: NotEvaluatedReason::AnalysisUnavailable,
                    resource_exhausted: false,
                }
            );
        } else {
            assert!(matches!(
                ev_m.targets()[0].acceptance(),
                TargetAcceptance::Met(_)
            ));
        }

        // Mismatch + AbortedBySiblingFailure (covers both Mismatch and Aborted cells!)
        let f_mis = build_worker_facts(
            &mt_binding,
            proof_unavail,
            &[
                make_clean_spec(
                    "T0",
                    SyntheticCmpSpec::Mismatch(CompareMismatchKind::TargetTypeMismatch),
                ),
                make_clean_spec(
                    "T1",
                    SyntheticCmpSpec::AbortedBySiblingFailure(
                        "T0".into(),
                        CompareMismatchKind::TargetTypeMismatch,
                    ),
                ),
            ],
            &[],
        );
        let EvaluationOutcome::Evaluated(ev_mis) =
            evaluate_acceptance(&policy, &mt_dual_ok, &f_mis).unwrap()
        else {
            panic!("evaluated");
        };
        // Level 7 StatementMismatch beats Level 8 AnalysisUnavailable on T0!
        assert_eq!(
            ev_mis.targets()[0].acceptance(),
            &TargetAcceptance::NotMet {
                reasons: vec![NotMetReason::StatementMismatch(
                    CompareMismatchKind::TargetTypeMismatch
                )]
            }
        );
        // On T1 (AbortedBySiblingFailure): AnalysisUnavailable beats sibling abort when proof is Unavailable.
        assert_eq!(
            ev_mis.targets()[1].acceptance(),
            &TargetAcceptance::NotEvaluated {
                reason: if proof_unavail.is_some() {
                    NotEvaluatedReason::AnalysisUnavailable
                } else {
                    NotEvaluatedReason::ComparisonAbortedBySiblingFailure
                },
                resource_exhausted: false,
            }
        );

        // Unavailable
        let f_unavail = build_worker_facts(
            &mt_binding,
            proof_unavail,
            &[
                make_clean_spec(
                    "T0",
                    SyntheticCmpSpec::Unavailable(CompareUnavailableKind::NotRun),
                ),
                make_clean_spec(
                    "T1",
                    SyntheticCmpSpec::Unavailable(CompareUnavailableKind::NotRun),
                ),
            ],
            &[],
        );
        let EvaluationOutcome::Evaluated(ev_u) =
            evaluate_acceptance(&policy, &mt_dual_ok, &f_unavail).unwrap()
        else {
            panic!("evaluated");
        };
        assert_eq!(
            ev_u.targets()[0].acceptance(),
            &TargetAcceptance::NotEvaluated {
                reason: if proof_unavail.is_some() {
                    NotEvaluatedReason::AnalysisUnavailable
                } else {
                    NotEvaluatedReason::ComparisonUnavailable
                },
                resource_exhausted: false,
            }
        );
    }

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

    // 8. Exhaustive wildcard-free check of ALL 13 AnalysisUnavailableKind and ALL 16
    //    CompareUnavailableKind variants (including WorkerResourceExhausted, IndexOverflow,
    //    MemoryLimitUnenforcedForLargeExport, and ResultTooLarge on both sides).
    for ak in ALL_ANALYSIS_UNAVAILABLE_KINDS {
        let (expected_reason, expected_re) = match ak {
            AnalysisUnavailableKind::WorkerResourceExhausted => {
                (NotEvaluatedReason::AnalysisResourceExhausted, true)
            }
            AnalysisUnavailableKind::MemoryLimitUnenforcedForLargeExport => (
                NotEvaluatedReason::MemoryLimitUnenforcedForLargeExport,
                false,
            ),
            AnalysisUnavailableKind::ResultTooLarge => {
                (NotEvaluatedReason::AnalysisResultTooLarge, false)
            }
            AnalysisUnavailableKind::NotRun
            | AnalysisUnavailableKind::WorkerFailed
            | AnalysisUnavailableKind::EmptyTargets
            | AnalysisUnavailableKind::InvalidTarget
            | AnalysisUnavailableKind::DuplicateTarget
            | AnalysisUnavailableKind::MissingTarget
            | AnalysisUnavailableKind::UndeclaredConstant
            | AnalysisUnavailableKind::DuplicateLevelParam
            | AnalysisUnavailableKind::UndeclaredLevelParam
            | AnalysisUnavailableKind::ExportLoad => {
                (NotEvaluatedReason::AnalysisUnavailable, false)
            }
        };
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
                resource_exhausted: expected_re,
            },
            "analysis unavailable mapping for {ak:?}"
        );
        assert_eq!(
            ev.overall(),
            &OverallAcceptance::NotEvaluated {
                resource_exhausted: expected_re,
            },
            "overall resource_exhausted for {ak:?}"
        );
    }

    for ck in ALL_COMPARE_UNAVAILABLE_KINDS {
        let (expected_reason, expected_re) = match ck {
            CompareUnavailableKind::WorkerResourceExhausted
            | CompareUnavailableKind::IndexOverflow => {
                (NotEvaluatedReason::AnalysisResourceExhausted, true)
            }
            CompareUnavailableKind::MemoryLimitUnenforcedForLargeExport => (
                NotEvaluatedReason::MemoryLimitUnenforcedForLargeExport,
                false,
            ),
            CompareUnavailableKind::ResultTooLarge => {
                (NotEvaluatedReason::AnalysisResultTooLarge, false)
            }
            CompareUnavailableKind::NotRun
            | CompareUnavailableKind::WorkerFailed
            | CompareUnavailableKind::EmptyTargets
            | CompareUnavailableKind::InvalidTarget
            | CompareUnavailableKind::DuplicateTarget
            | CompareUnavailableKind::TargetListMismatch
            | CompareUnavailableKind::MissingStatementExport
            | CompareUnavailableKind::MissingTarget
            | CompareUnavailableKind::DuplicateLevelParam
            | CompareUnavailableKind::UndeclaredLevelParam
            | CompareUnavailableKind::UndeclaredConstant
            | CompareUnavailableKind::ExportLoad => {
                (NotEvaluatedReason::ComparisonUnavailable, false)
            }
        };
        let f = build_worker_facts(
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
                cmp: SyntheticCmpSpec::Unavailable(ck),
            }],
            &[],
        );
        let EvaluationOutcome::Evaluated(ev) = evaluate_acceptance(&policy, &dual_ok, &f).unwrap()
        else {
            panic!("evaluated");
        };
        assert_eq!(
            ev.targets()[0].acceptance(),
            &TargetAcceptance::NotEvaluated {
                reason: expected_reason,
                resource_exhausted: expected_re,
            },
            "compare unavailable mapping for {ck:?}"
        );
        assert_eq!(
            ev.overall(),
            &OverallAcceptance::NotEvaluated {
                resource_exhausted: expected_re,
            },
            "overall resource_exhausted for {ck:?}"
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

    // `[at fold position <digits>]` variant also accepted cleanly on both non-standard and sorryAx lines.
    let fold_only = "con-ron: declined: non-standard axiom (my_ax); con-leche does not support such axioms at the moment [at fold position 9] (--verified) t=0.011s\n";
    assert_eq!(
        parse_con_ron_decline_stderr(fold_only, false),
        ConRonDeclineParsed::NonStandardAxiom {
            con_ron_name: "my_ax".into(),
            tactic: None,
        }
    );
    let sorry_fold_only = "con-ron: declined: use of the sorryAx axiom in value of later [at fold position 42] (--verified) t=0.011s\n";
    assert_eq!(
        parse_con_ron_decline_stderr(sorry_fold_only, false),
        ConRonDeclineParsed::SorryAxUse {
            decl: "later".into(),
        }
    );
    // All 6 declaration kinds supported in `sorryAx` bracket locations.
    for kind in ["axiom", "def", "theorem", "opaque", "inductive", "quot"] {
        let line = format!(
            "con-ron: declined: use of the sorryAx axiom in type of decl_{kind} [at {kind} decl_{kind}, fold position 7] (--verified) t=0.011s\n"
        );
        assert_eq!(
            parse_con_ron_decline_stderr(&line, false),
            ConRonDeclineParsed::SorryAxUse {
                decl: format!("decl_{kind}"),
            },
            "should parse sorryAx kind {kind}"
        );
        let mismatch = format!(
            "con-ron: declined: use of the sorryAx axiom in type of decl_{kind} [at {kind} other_{kind}, fold position 7] (--verified) t=0.011s\n"
        );
        assert_eq!(
            parse_con_ron_decline_stderr(&mismatch, false),
            ConRonDeclineParsed::Unrecognized,
            "should reject mismatched sorryAx decl for kind {kind}"
        );
    }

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
        // Empty `at axiom ` name must fail closed rather than collapsing into `[at fold position N]`
        "con-ron: declined: non-standard axiom (my_custom_ax); con-leche does not support such axioms at the moment [at axiom , fold position 3] (--verified) t=0.010s\n",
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
    for (next_ie, i) in (37usize..).zip(2..=36usize) {
        lines.push(format!(
            r#"{{"ie":{next_ie},"app":{{"fn":{prev},"arg":{i}}}}}"#
        ));
        prev = next_ie;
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

    // Accepted + sorryAx / _native / impersonated / custom => discrepancy = true & exact reason!
    let discrepant_specs = [
        (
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
            NotMetReason::SorryAxPresent,
        ),
        (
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
            NotMetReason::NativeAxiomPresent,
        ),
        (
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
            NotMetReason::ImpersonatedStandardAxiom,
        ),
        (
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
            NotMetReason::CustomAxiomPresent,
        ),
    ];
    for (spec, expected_reason) in discrepant_specs {
        let facts = build_worker_facts(&binding, None, &[spec], &[]);
        let EvaluationOutcome::Evaluated(ev) =
            evaluate_acceptance(&policy, &dual_acc, &facts).unwrap()
        else {
            panic!("evaluated");
        };
        assert!(ev.checker_analyzer_discrepancy());
        assert!(ev.targets()[0].checker_analyzer_discrepancy());
        assert_eq!(
            ev.targets()[0].acceptance(),
            &TargetAcceptance::NotMet {
                reasons: vec![expected_reason]
            }
        );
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

    // Truncated assumptions with total_count > axioms.total_count (passing finish_bounded
    // with 32 entries on both lists, 40 assumptions vs 35 axioms) rejected as InconsistentFlags!
    let mut lines_35: Vec<String> = Vec::new();
    for i in 0..35usize {
        lines_35.push(format!(
            r#"{{"in":{},"str":{{"pre":0,"str":"ax_{i:02}"}}}}"#,
            i + 1
        ));
    }
    lines_35.push(r#"{"in":36,"str":{"pre":0,"str":"T"}}"#.into());
    lines_35.push(r#"{"ie":0,"sort":0}"#.into());
    for i in 1..=35usize {
        lines_35.push(format!(r#"{{"ie":{i},"const":{{"name":{i},"us":[]}}}}"#));
    }
    let mut prev = 1usize;
    for (next_ie, i) in (36usize..).zip(2..=35usize) {
        lines_35.push(format!(
            r#"{{"ie":{next_ie},"app":{{"fn":{prev},"arg":{i}}}}}"#
        ));
        prev = next_ie;
    }
    for i in 1..=35usize {
        lines_35.push(format!(
            r#"{{"axiom":{{"name":{i},"levelParams":[],"type":0,"isUnsafe":false}}}}"#
        ));
    }
    lines_35.push(format!(
        r#"{{"thm":{{"name":36,"levelParams":[],"type":0,"value":{prev},"all":[36]}}}}"#
    ));
    let refs_35: Vec<&str> = lines_35.iter().map(String::as_str).collect();
    let proof_35 = parse_export(&refs_35, &["T"]);
    let (m35, d35) = make_manifest(&proof_35, None, &["T"]);
    let a35 = analyze_export(&proof_35).unwrap();
    let f35 = AnalysisFacts::from_in_process_inputs(
        &m35,
        d35,
        &proof_35,
        ProofAnalysisInput::Computed(&a35),
        ComparisonInput::Unavailable {
            kind: CompareUnavailableKind::NotRun,
            note: "not run",
        },
        MemoryEnforcementStatus::EnforcedCgroupV2,
    )
    .unwrap();
    let f35_json = f35.to_worker_json().unwrap();
    let bad_as_json = f35_json.replacen(
        r#""total_count":35,"truncated":true},"axioms""#,
        r#""total_count":40,"truncated":true},"axioms""#,
        1,
    );
    assert_ne!(bad_as_json, f35_json);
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

    // Direct SealBinding::new rejection cases: empty, invalid, and duplicate target names.
    assert_eq!(
        SealBinding::new(sha256(b"s"), sha256(b"p"), None, Vec::new())
            .unwrap_err()
            .kind(),
        FactsErrorKind::EmptyTargets
    );
    for bad_target in ["", "a..b", "bad\nname"] {
        assert_eq!(
            SealBinding::new(sha256(b"s"), sha256(b"p"), None, vec![bad_target.into()])
                .unwrap_err()
                .kind(),
            FactsErrorKind::InvalidTarget
        );
    }
    assert_eq!(
        SealBinding::new(
            sha256(b"s"),
            sha256(b"p"),
            None,
            vec!["T".into(), "T".into()]
        )
        .unwrap_err()
        .kind(),
        FactsErrorKind::DuplicateTarget
    );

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
    // Same byte length and line count, different SHA-256 => SealMismatch (isolates sha256 check).
    let lines_same_a = [
        r#"{"in":1,"str":{"pre":0,"str":"T"}}"#,
        r#"{"in":2,"str":{"pre":0,"str":"extra_a"}}"#,
        r#"{"ie":0,"sort":0}"#,
        r#"{"thm":{"name":1,"levelParams":[],"type":0,"value":0,"all":[1]}}"#,
    ];
    let lines_same_b = [
        r#"{"in":1,"str":{"pre":0,"str":"T"}}"#,
        r#"{"in":2,"str":{"pre":0,"str":"extra_b"}}"#,
        r#"{"ie":0,"sort":0}"#,
        r#"{"thm":{"name":1,"levelParams":[],"type":0,"value":0,"all":[1]}}"#,
    ];
    let same_a = parse_export(&lines_same_a, &["T"]);
    let same_b = parse_export(&lines_same_b, &["T"]);
    assert_eq!(same_a.summary().bytes, same_b.summary().bytes);
    assert_eq!(same_a.summary().lines, same_b.summary().lines);
    assert_ne!(same_a.summary().sha256, same_b.summary().sha256);
    let (manifest_same_a, digest_same_a) = make_manifest(&same_a, None, &["T"]);
    let analysis_same_a = analyze_export(&same_a).unwrap();
    let analysis_same_b = analyze_export(&same_b).unwrap();
    // Both manifest and analysis belong to `same_a`, while only `proof_export` is `same_b`
    // (identical bytes & lines, differing SHA-256): isolates `summary.sha256 == manifest.proof.sha256`.
    let err_same_len_only_export = AnalysisFacts::from_in_process_inputs(
        &manifest_same_a,
        digest_same_a,
        &same_b,
        ProofAnalysisInput::Computed(&analysis_same_a),
        ComparisonInput::Unavailable {
            kind: CompareUnavailableKind::NotRun,
            note: "not run",
        },
        MemoryEnforcementStatus::EnforcedCgroupV2,
    )
    .unwrap_err();
    assert_eq!(
        err_same_len_only_export.kind(),
        FactsErrorKind::SealMismatch
    );
    let err_same_len = AnalysisFacts::from_in_process_inputs(
        &manifest_same_a,
        digest_same_a,
        &same_b,
        ProofAnalysisInput::Computed(&analysis_same_b),
        ComparisonInput::Unavailable {
            kind: CompareUnavailableKind::NotRun,
            note: "not run",
        },
        MemoryEnforcementStatus::EnforcedCgroupV2,
    )
    .unwrap_err();
    assert_eq!(err_same_len.kind(), FactsErrorKind::SealMismatch);

    // SealBinding::from_manifest validates canonical digest directly.
    assert_eq!(
        SealBinding::from_manifest(&manifest_a, sha256(b"wrong-digest"))
            .unwrap_err()
            .kind(),
        FactsErrorKind::SealMismatch
    );

    // Cross-export ExportAnalysis paired with Export A (even when T has NameId=1 on both sides,
    // or Export B references NameId=2 absent in Export A) => SealMismatch (no panic!).
    let lines_b_extra_ax = [
        r#"{"in":1,"str":{"pre":0,"str":"T"}}"#,
        r#"{"in":2,"str":{"pre":0,"str":"ax_only_in_b"}}"#,
        r#"{"ie":0,"sort":0}"#,
        r#"{"ie":1,"const":{"name":2,"us":[]}}"#,
        r#"{"axiom":{"name":2,"levelParams":[],"type":0,"isUnsafe":false}}"#,
        r#"{"thm":{"name":1,"levelParams":[],"type":0,"value":1,"all":[1]}}"#,
    ];
    let export_b_extra = parse_export(&lines_b_extra_ax, &["T"]);
    let analysis_b_extra = analyze_export(&export_b_extra).unwrap();
    for foreign_analysis in [&analysis_b, &analysis_b_extra] {
        let err = AnalysisFacts::from_in_process_inputs(
            &manifest_a,
            digest_a,
            &export_a,
            ProofAnalysisInput::Computed(foreign_analysis),
            ComparisonInput::Unavailable {
                kind: CompareUnavailableKind::NotRun,
                note: "not run",
            },
            MemoryEnforcementStatus::EnforcedCgroupV2,
        )
        .unwrap_err();
        assert_eq!(err.kind(), FactsErrorKind::SealMismatch);
    }

    // Foreign ExportComparison and foreign semantic CompareError => SealMismatch!
    let stmt_a = parse_export(
        &[
            r#"{"in":1,"str":{"pre":0,"str":"T"}}"#,
            r#"{"in":2,"str":{"pre":0,"str":"sorryAx"}}"#,
            r#"{"ie":0,"sort":0}"#,
            r#"{"ie":1,"const":{"name":2,"us":[]}}"#,
            r#"{"axiom":{"name":2,"levelParams":[],"type":0,"isUnsafe":false}}"#,
            r#"{"thm":{"name":1,"levelParams":[],"type":0,"value":1,"all":[1]}}"#,
        ],
        &["T"],
    );
    let stmt_b_match = parse_export(
        &[
            r#"{"in":1,"str":{"pre":0,"str":"T"}}"#,
            r#"{"in":2,"str":{"pre":0,"str":"sorryAx"}}"#,
            r#"{"in":3,"str":{"pre":0,"str":"unused_stmt_tag"}}"#,
            r#"{"ie":0,"sort":0}"#,
            r#"{"ie":1,"const":{"name":2,"us":[]}}"#,
            r#"{"axiom":{"name":2,"levelParams":[],"type":0,"isUnsafe":false}}"#,
            r#"{"thm":{"name":1,"levelParams":[],"type":0,"value":1,"all":[1]}}"#,
        ],
        &["T"],
    );
    let stmt_b_mismatch = parse_export(
        &[
            r#"{"in":1,"str":{"pre":0,"str":"T"}}"#,
            r#"{"in":2,"str":{"pre":0,"str":"sorryAx"}}"#,
            r#"{"il":1,"succ":0}"#,
            r#"{"ie":0,"sort":0}"#,
            r#"{"ie":1,"sort":1}"#,
            r#"{"ie":2,"const":{"name":2,"us":[]}}"#,
            r#"{"axiom":{"name":2,"levelParams":[],"type":0,"isUnsafe":false}}"#,
            r#"{"thm":{"name":1,"levelParams":[],"type":1,"value":2,"all":[1]}}"#,
        ],
        &["T"],
    );
    let (manifest_with_stmt_a, digest_with_stmt_a) =
        make_manifest(&export_a, Some(&stmt_a), &["T"]);
    let cmp_with_stmt_b = compare_exports(&export_a, &stmt_b_match).unwrap();
    let cmp_err_with_stmt_b = compare_exports(&export_a, &stmt_b_mismatch).unwrap_err();
    let cmp_with_proof_b = compare_exports(&export_b, &stmt_a).unwrap();
    assert_eq!(
        AnalysisFacts::from_in_process(
            &manifest_with_stmt_a,
            digest_with_stmt_a,
            &export_a,
            Ok(&analysis_a),
            Ok(&cmp_with_stmt_b),
            MemoryEnforcementStatus::EnforcedCgroupV2,
        )
        .unwrap_err()
        .kind(),
        FactsErrorKind::SealMismatch
    );
    assert_eq!(
        AnalysisFacts::from_in_process(
            &manifest_with_stmt_a,
            digest_with_stmt_a,
            &export_a,
            Ok(&analysis_a),
            Ok(&cmp_with_proof_b),
            MemoryEnforcementStatus::EnforcedCgroupV2,
        )
        .unwrap_err()
        .kind(),
        FactsErrorKind::SealMismatch
    );
    assert_eq!(
        AnalysisFacts::from_in_process(
            &manifest_with_stmt_a,
            digest_with_stmt_a,
            &export_a,
            Ok(&analysis_a),
            Err(&cmp_err_with_stmt_b),
            MemoryEnforcementStatus::EnforcedCgroupV2,
        )
        .unwrap_err()
        .kind(),
        FactsErrorKind::SealMismatch
    );

    // No sealed statement export (statement_sha256 == None) MUST reject computed Match
    // and semantic Mismatch in-process!
    let cmp_a_match = compare_exports(&export_a, &stmt_a).unwrap();
    assert_eq!(
        AnalysisFacts::from_in_process(
            &manifest_a,
            digest_a,
            &export_a,
            Ok(&analysis_a),
            Ok(&cmp_a_match),
            MemoryEnforcementStatus::EnforcedCgroupV2,
        )
        .unwrap_err()
        .kind(),
        FactsErrorKind::InconsistentFlags
    );
    assert_eq!(
        AnalysisFacts::from_in_process(
            &manifest_a,
            digest_a,
            &export_a,
            Ok(&analysis_a),
            Err(&cmp_err_with_stmt_b),
            MemoryEnforcementStatus::EnforcedCgroupV2,
        )
        .unwrap_err()
        .kind(),
        FactsErrorKind::SealMismatch
    );

    // Non-semantic (`Unavailable`) CompareError carrying a foreign proof_sha256 or
    // foreign statement_sha256 MUST fail closed with SealMismatch (not fall through to Ok(Unavailable)).
    let unavail_err_wrong_proof =
        compare_export_targets(&export_b, &stmt_a, &["NoSuch"]).unwrap_err();
    assert_eq!(
        unavail_err_wrong_proof.kind(),
        CompareErrorKind::MissingTarget
    );
    assert_eq!(
        AnalysisFacts::from_in_process(
            &manifest_with_stmt_a,
            digest_with_stmt_a,
            &export_a,
            Ok(&analysis_a),
            Err(&unavail_err_wrong_proof),
            MemoryEnforcementStatus::EnforcedCgroupV2,
        )
        .unwrap_err()
        .kind(),
        FactsErrorKind::SealMismatch
    );
    let unavail_err_wrong_stmt =
        compare_export_targets(&export_a, &stmt_b_match, &["NoSuch"]).unwrap_err();
    assert_eq!(
        unavail_err_wrong_stmt.kind(),
        CompareErrorKind::MissingTarget
    );
    assert_eq!(
        AnalysisFacts::from_in_process(
            &manifest_with_stmt_a,
            digest_with_stmt_a,
            &export_a,
            Ok(&analysis_a),
            Err(&unavail_err_wrong_stmt),
            MemoryEnforcementStatus::EnforcedCgroupV2,
        )
        .unwrap_err()
        .kind(),
        FactsErrorKind::SealMismatch
    );

    // In-process target-order and target-count mismatches (for both ExportAnalysis and ExportComparison).
    let two_proof = parse_export(
        &[
            r#"{"in":1,"str":{"pre":0,"str":"Alpha"}}"#,
            r#"{"in":2,"str":{"pre":0,"str":"Beta"}}"#,
            r#"{"ie":0,"sort":0}"#,
            r#"{"thm":{"name":1,"levelParams":[],"type":0,"value":0,"all":[1]}}"#,
            r#"{"thm":{"name":2,"levelParams":[],"type":0,"value":0,"all":[2]}}"#,
        ],
        &["Alpha", "Beta"],
    );
    let two_stmt = parse_export(
        &[
            r#"{"in":1,"str":{"pre":0,"str":"Alpha"}}"#,
            r#"{"in":2,"str":{"pre":0,"str":"Beta"}}"#,
            r#"{"in":3,"str":{"pre":0,"str":"sorryAx"}}"#,
            r#"{"ie":0,"sort":0}"#,
            r#"{"ie":1,"const":{"name":3,"us":[]}}"#,
            r#"{"axiom":{"name":3,"levelParams":[],"type":0,"isUnsafe":false}}"#,
            r#"{"thm":{"name":1,"levelParams":[],"type":0,"value":1,"all":[1]}}"#,
            r#"{"thm":{"name":2,"levelParams":[],"type":0,"value":1,"all":[2]}}"#,
        ],
        &["Alpha", "Beta"],
    );
    let (two_manifest, two_digest) = make_manifest(&two_proof, Some(&two_stmt), &["Alpha", "Beta"]);
    let two_ana_ok = analyze_export(&two_proof).unwrap();
    let two_ana_rev = analyze_export_targets(&two_proof, &["Beta", "Alpha"]).unwrap();
    let two_ana_sub = analyze_export_targets(&two_proof, &["Alpha"]).unwrap();
    let two_cmp_ok = compare_exports(&two_proof, &two_stmt).unwrap();
    let two_cmp_rev = compare_export_targets(&two_proof, &two_stmt, &["Beta", "Alpha"]).unwrap();
    let two_cmp_sub = compare_export_targets(&two_proof, &two_stmt, &["Alpha"]).unwrap();

    assert_eq!(
        AnalysisFacts::from_in_process(
            &two_manifest,
            two_digest,
            &two_proof,
            Ok(&two_ana_rev),
            Ok(&two_cmp_ok),
            MemoryEnforcementStatus::EnforcedCgroupV2,
        )
        .unwrap_err()
        .kind(),
        FactsErrorKind::TargetMismatch
    );
    assert_eq!(
        AnalysisFacts::from_in_process(
            &two_manifest,
            two_digest,
            &two_proof,
            Ok(&two_ana_sub),
            Ok(&two_cmp_ok),
            MemoryEnforcementStatus::EnforcedCgroupV2,
        )
        .unwrap_err()
        .kind(),
        FactsErrorKind::TargetCountMismatch
    );
    assert_eq!(
        AnalysisFacts::from_in_process(
            &two_manifest,
            two_digest,
            &two_proof,
            Ok(&two_ana_ok),
            Ok(&two_cmp_rev),
            MemoryEnforcementStatus::EnforcedCgroupV2,
        )
        .unwrap_err()
        .kind(),
        FactsErrorKind::TargetMismatch
    );
    assert_eq!(
        AnalysisFacts::from_in_process(
            &two_manifest,
            two_digest,
            &two_proof,
            Ok(&two_ana_ok),
            Ok(&two_cmp_sub),
            MemoryEnforcementStatus::EnforcedCgroupV2,
        )
        .unwrap_err()
        .kind(),
        FactsErrorKind::TargetCountMismatch
    );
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
        ("failing_target_index", JsonValue::Number("0".into())),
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
        ("failing_target_index", JsonValue::Number("0".into())),
        (
            "kind",
            JsonValue::String("aborted_by_sibling_failure".into()),
        ),
    ]);
    let aborted_wrong_index = j_obj(vec![
        (
            "failing_kind",
            JsonValue::String("target_type_mismatch".into()),
        ),
        ("failing_target", j_bt("Alpha", false, 0)),
        ("failing_target_index", JsonValue::Number("1".into())),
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
        ("failing_target_index", JsonValue::Number("0".into())),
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

    // Wrong failing_target_index => InconsistentFlags.
    assert_eq!(
        AnalysisFacts::from_worker_json_bytes(&make_cmp_json(vec![
            mismatch_alpha.clone(),
            aborted_wrong_index,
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

    // CheckerKind slot mismatch in DualCheckFacts::from_synthesized => CheckerMismatch.
    assert_eq!(
        DualCheckFacts::from_synthesized(
            binding.clone(),
            ExecutionPlatform::HostUnisolated,
            acc_syn,
            ok_par_acc(),
            ok_par_acc(),
        )
        .unwrap_err()
        .kind(),
        FactsErrorKind::CheckerMismatch
    );
    assert_eq!(
        DualCheckFacts::from_synthesized(
            binding.clone(),
            ExecutionPlatform::HostUnisolated,
            acc_syn,
            ok_cr_acc(),
            ok_cr_acc(),
        )
        .unwrap_err()
        .kind(),
        FactsErrorKind::CheckerMismatch
    );

    // con-ron Accepted requires exit 0, no signal, zero_declarations=false, stdout_truncated=false.
    for (label, mutate) in [
        (
            "con_ron_exit_2",
            (|c: &mut CheckerRunFacts| c.exit_code = Some(2)) as fn(&mut CheckerRunFacts),
        ),
        (
            "con_ron_signal_15",
            (|c: &mut CheckerRunFacts| c.signal = Some(15)) as fn(&mut CheckerRunFacts),
        ),
        (
            "con_ron_zero_declarations",
            (|c: &mut CheckerRunFacts| c.zero_declarations = true) as fn(&mut CheckerRunFacts),
        ),
        (
            "con_ron_stdout_truncated",
            (|c: &mut CheckerRunFacts| c.stdout_truncated = true) as fn(&mut CheckerRunFacts),
        ),
        (
            "con_ron_bad_stderr_sha256",
            (|c: &mut CheckerRunFacts| c.stderr_sha256 = sha256(b"wrong"))
                as fn(&mut CheckerRunFacts),
        ),
    ] {
        let mut cr = ok_cr_acc();
        mutate(&mut cr);
        let Err(err) = DualCheckFacts::from_synthesized(
            binding.clone(),
            ExecutionPlatform::HostUnisolated,
            acc_syn,
            cr,
            ok_par_acc(),
        ) else {
            panic!("variant {label} unexpectedly succeeded");
        };
        assert_eq!(
            err.kind(),
            FactsErrorKind::InconsistentFlags,
            "variant {label}"
        );
    }

    // leanchecker-paranoid Accepted requires exit 0, no signal, zero_declarations=false, valid stderr digest.
    for mutate in [
        (|p: &mut CheckerRunFacts| p.exit_code = Some(1)) as fn(&mut CheckerRunFacts),
        (|p: &mut CheckerRunFacts| p.signal = Some(9)) as fn(&mut CheckerRunFacts),
        (|p: &mut CheckerRunFacts| p.zero_declarations = true) as fn(&mut CheckerRunFacts),
        (|p: &mut CheckerRunFacts| p.stderr_sha256 = sha256(b"wrong")) as fn(&mut CheckerRunFacts),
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

    // con-ron Rejected and leanchecker-paranoid NotAccepted require exit 1 and no signal.
    let rej_syn = synthesize(ConRonOutcome::Rejected, ParanoidOutcome::Accepted);
    for (exit_code, signal) in [(Some(0), None), (Some(2), None), (Some(1), Some(9))] {
        let cr = pinned_checker_facts(CheckerKind::ConRon, exit_code, signal, "", false);
        assert_eq!(
            DualCheckFacts::from_synthesized(
                binding.clone(),
                ExecutionPlatform::HostUnisolated,
                rej_syn,
                cr,
                ok_par_acc(),
            )
            .unwrap_err()
            .kind(),
            FactsErrorKind::InconsistentFlags
        );
    }
    let na_syn = synthesize(ConRonOutcome::Accepted, ParanoidOutcome::NotAccepted);
    for (exit_code, signal) in [(Some(0), None), (Some(2), None), (Some(1), Some(9))] {
        let par = pinned_checker_facts(
            CheckerKind::LeanCheckerParanoid,
            exit_code,
            signal,
            "",
            false,
        );
        assert_eq!(
            DualCheckFacts::from_synthesized(
                binding.clone(),
                ExecutionPlatform::HostUnisolated,
                na_syn,
                ok_cr_acc(),
                par,
            )
            .unwrap_err()
            .kind(),
            FactsErrorKind::InconsistentFlags
        );
    }

    // ResourceExhausted on either checker requires exit_code=None and signal=None.
    let res_cr_syn = synthesize(ConRonOutcome::ResourceExhausted, ParanoidOutcome::Accepted);
    for (exit_code, signal) in [(Some(1), None), (None, Some(9))] {
        let cr = pinned_checker_facts(CheckerKind::ConRon, exit_code, signal, "", false);
        assert_eq!(
            DualCheckFacts::from_synthesized(
                binding.clone(),
                ExecutionPlatform::HostUnisolated,
                res_cr_syn,
                cr,
                ok_par_acc(),
            )
            .unwrap_err()
            .kind(),
            FactsErrorKind::InconsistentFlags
        );
    }
    let res_par_syn = synthesize(ConRonOutcome::Accepted, ParanoidOutcome::ResourceExhausted);
    for (exit_code, signal) in [(Some(1), None), (None, Some(9))] {
        let par = pinned_checker_facts(
            CheckerKind::LeanCheckerParanoid,
            exit_code,
            signal,
            "",
            false,
        );
        assert_eq!(
            DualCheckFacts::from_synthesized(
                binding.clone(),
                ExecutionPlatform::HostUnisolated,
                res_par_syn,
                ok_cr_acc(),
                par,
            )
            .unwrap_err()
            .kind(),
            FactsErrorKind::InconsistentFlags
        );
    }

    // Error outcome stays intentionally unconstrained (commit-gate failure can demote exit 0 to Error).
    let err_syn = synthesize(ConRonOutcome::Error, ParanoidOutcome::Accepted);
    assert!(
        DualCheckFacts::from_synthesized(
            binding,
            ExecutionPlatform::HostUnisolated,
            err_syn,
            ok_cr_acc(),
            ok_par_acc(),
        )
        .is_ok()
    );
}

#[test]
fn holds_relative_to_single_blocker_gates_and_standard_axioms() {
    let default = default_resolved();
    let no_rel = resolve_policy(None, Some(&named_spec(POLICY_RESTRICTED_NO_RELATIVE))).unwrap();
    let axiom_free = resolve_policy(None, Some(&named_spec(POLICY_AXIOM_FREE))).unwrap();
    let binding = SealBinding::new(
        sha256(b"gate-seal"),
        sha256(b"gate-proof"),
        Some(sha256(b"gate-stmt")),
        vec!["T".into()],
    )
    .unwrap();

    // 1. Single blocker: admit_relative = false alone (custom-only and native-only).
    let custom_only = build_worker_facts(
        &binding,
        None,
        &[SyntheticTargetSpec {
            name: "T".into(),
            standard: Vec::new(),
            has_sorry: false,
            impersonated_std: Vec::new(),
            legacy_native: Vec::new(),
            native_assumptions: Vec::new(),
            custom_assumptions: vec!["ax_custom".into()],
            cmp: SyntheticCmpSpec::Match,
        }],
        &[],
    );
    let dual_custom = make_dual(
        binding.clone(),
        ExecutionPlatform::HostUnisolated,
        ConRonOutcome::Declined,
        ParanoidOutcome::Accepted,
        "con-ron: declined: non-standard axiom (ax_custom); con-leche does not support such axioms at the moment [at axiom ax_custom, fold position 11] (--verified) t=0.022s\n",
        false,
    );
    let EvaluationOutcome::Evaluated(ev_rel_ok) =
        evaluate_acceptance(&default, &dual_custom, &custom_only).unwrap()
    else {
        panic!("evaluated");
    };
    assert!(matches!(
        ev_rel_ok.targets()[0].acceptance(),
        TargetAcceptance::HoldsRelativeTo(_)
    ));
    let EvaluationOutcome::Evaluated(ev_no_rel_c) =
        evaluate_acceptance(&no_rel, &dual_custom, &custom_only).unwrap()
    else {
        panic!("evaluated");
    };
    assert_eq!(
        ev_no_rel_c.targets()[0].acceptance(),
        &TargetAcceptance::NotMet {
            reasons: vec![
                NotMetReason::CustomAxiomPresent,
                NotMetReason::RelativeDisallowedByPolicy,
            ]
        }
    );

    let native_only = build_worker_facts(
        &binding,
        None,
        &[SyntheticTargetSpec {
            name: "T".into(),
            standard: Vec::new(),
            has_sorry: false,
            impersonated_std: Vec::new(),
            legacy_native: Vec::new(),
            native_assumptions: vec!["T._native.native_decide.ax_1_1".into()],
            custom_assumptions: Vec::new(),
            cmp: SyntheticCmpSpec::Match,
        }],
        &[],
    );
    let dual_native = make_dual(
        binding.clone(),
        ExecutionPlatform::HostUnisolated,
        ConRonOutcome::Declined,
        ParanoidOutcome::Accepted,
        "con-ron: declined: non-standard axiom (T._native.native_decide.ax_1_1), apparently added by the `native_decide` tactic; con-leche does not support such axioms at the moment [at axiom T._native.native_decide.ax_1_1, fold position 68] (--verified) t=0.029s\n",
        false,
    );
    let EvaluationOutcome::Evaluated(ev_no_rel_n) =
        evaluate_acceptance(&no_rel, &dual_native, &native_only).unwrap()
    else {
        panic!("evaluated");
    };
    assert_eq!(
        ev_no_rel_n.targets()[0].acceptance(),
        &TargetAcceptance::NotMet {
            reasons: vec![
                NotMetReason::NativeAxiomPresent,
                NotMetReason::RelativeDisallowedByPolicy,
            ]
        }
    );

    // 2. Single blocker: stderr_truncated = true alone through evaluate_acceptance.
    let dual_trunc_stderr = make_dual(
        binding.clone(),
        ExecutionPlatform::HostUnisolated,
        ConRonOutcome::Declined,
        ParanoidOutcome::Accepted,
        "con-ron: declined: non-standard axiom (ax_custom); con-leche does not support such axioms at the moment [at axiom ax_custom, fold position 11] (--verified) t=0.022s\n",
        true,
    );
    let EvaluationOutcome::Evaluated(ev_trunc_err) =
        evaluate_acceptance(&default, &dual_trunc_stderr, &custom_only).unwrap()
    else {
        panic!("evaluated");
    };
    assert_eq!(
        ev_trunc_err.targets()[0].acceptance(),
        &TargetAcceptance::NotMet {
            reasons: vec![
                NotMetReason::CustomAxiomPresent,
                NotMetReason::CheckerDeclined,
            ]
        }
    );
    assert!(!ev_trunc_err.checker_analyzer_discrepancy());

    // 3. Single blocker: > 32 custom assumptions WITHOUT sorryAx (con-ron names ax_00 in prefix).
    let stmt_lines = [
        r#"{"in":1,"str":{"pre":0,"str":"sorryAx"}}"#,
        r#"{"in":2,"str":{"pre":0,"str":"T"}}"#,
        r#"{"ie":0,"sort":0}"#,
        r#"{"ie":1,"const":{"name":1,"us":[]}}"#,
        r#"{"axiom":{"name":1,"levelParams":[],"type":0,"isUnsafe":false}}"#,
        r#"{"thm":{"name":2,"levelParams":[],"type":0,"value":1,"all":[2]}}"#,
    ];
    let stmt = parse_export(&stmt_lines, &["T"]);
    let mut lines_35: Vec<String> = Vec::new();
    for i in 0..35usize {
        lines_35.push(format!(
            r#"{{"in":{},"str":{{"pre":0,"str":"ax_{i:02}"}}}}"#,
            i + 1
        ));
    }
    lines_35.push(r#"{"in":36,"str":{"pre":0,"str":"T"}}"#.into());
    lines_35.push(r#"{"ie":0,"sort":0}"#.into());
    for i in 1..=35usize {
        lines_35.push(format!(r#"{{"ie":{i},"const":{{"name":{i},"us":[]}}}}"#));
    }
    let mut prev = 1usize;
    for (next_ie, i) in (36usize..).zip(2..=35usize) {
        lines_35.push(format!(
            r#"{{"ie":{next_ie},"app":{{"fn":{prev},"arg":{i}}}}}"#
        ));
        prev = next_ie;
    }
    for i in 1..=35usize {
        lines_35.push(format!(
            r#"{{"axiom":{{"name":{i},"levelParams":[],"type":0,"isUnsafe":false}}}}"#
        ));
    }
    lines_35.push(format!(
        r#"{{"thm":{{"name":36,"levelParams":[],"type":0,"value":{prev},"all":[36]}}}}"#
    ));
    let refs_35: Vec<&str> = lines_35.iter().map(String::as_str).collect();
    let proof_35 = parse_export(&refs_35, &["T"]);
    let (m35, d35) = make_manifest(&proof_35, Some(&stmt), &["T"]);
    let a35 = analyze_export(&proof_35).unwrap();
    let c35 = compare_exports(&proof_35, &stmt).unwrap();
    let f35 = AnalysisFacts::from_in_process(
        &m35,
        d35,
        &proof_35,
        Ok(&a35),
        Ok(&c35),
        MemoryEnforcementStatus::EnforcedCgroupV2,
    )
    .unwrap();
    let dual_ax00 = make_dual(
        f35.seal_binding().clone(),
        ExecutionPlatform::HostUnisolated,
        ConRonOutcome::Declined,
        ParanoidOutcome::Accepted,
        "con-ron: declined: non-standard axiom (ax_00); con-leche does not support such axioms at the moment [at axiom ax_00, fold position 11] (--verified) t=0.022s\n",
        false,
    );
    let EvaluationOutcome::Evaluated(ev_35) =
        evaluate_acceptance(&default, &dual_ax00, &f35).unwrap()
    else {
        panic!("evaluated");
    };
    assert_eq!(
        ev_35.targets()[0].acceptance(),
        &TargetAcceptance::NotMet {
            reasons: vec![
                NotMetReason::CustomAxiomPresent,
                NotMetReason::AssumptionsIncomplete,
            ]
        }
    );

    // 4. Single blocker: any_name_truncated alone (short custom axiom + 600-char custom axiom in closure).
    let long_ax = "z".repeat(600);
    let lines_long_in_closure = [
        r#"{"in":1,"str":{"pre":0,"str":"ax_short"}}"#.to_string(),
        format!(r#"{{"in":2,"str":{{"pre":0,"str":"{long_ax}"}}}}"#),
        r#"{"in":3,"str":{"pre":0,"str":"T"}}"#.to_string(),
        r#"{"ie":0,"sort":0}"#.to_string(),
        r#"{"ie":1,"const":{"name":1,"us":[]}}"#.to_string(),
        r#"{"ie":2,"const":{"name":2,"us":[]}}"#.to_string(),
        r#"{"ie":3,"app":{"fn":1,"arg":2}}"#.to_string(),
        r#"{"axiom":{"name":1,"levelParams":[],"type":0,"isUnsafe":false}}"#.to_string(),
        r#"{"axiom":{"name":2,"levelParams":[],"type":0,"isUnsafe":false}}"#.to_string(),
        r#"{"thm":{"name":3,"levelParams":[],"type":0,"value":3,"all":[3]}}"#.to_string(),
    ];
    let refs_lic: Vec<&str> = lines_long_in_closure.iter().map(String::as_str).collect();
    let proof_lic = parse_export(&refs_lic, &["T"]);
    let (m_lic, d_lic) = make_manifest(&proof_lic, Some(&stmt), &["T"]);
    let a_lic = analyze_export(&proof_lic).unwrap();
    let c_lic = compare_exports(&proof_lic, &stmt).unwrap();
    let f_lic = AnalysisFacts::from_in_process(
        &m_lic,
        d_lic,
        &proof_lic,
        Ok(&a_lic),
        Ok(&c_lic),
        MemoryEnforcementStatus::EnforcedCgroupV2,
    )
    .unwrap();
    let dual_short = make_dual(
        f_lic.seal_binding().clone(),
        ExecutionPlatform::HostUnisolated,
        ConRonOutcome::Declined,
        ParanoidOutcome::Accepted,
        "con-ron: declined: non-standard axiom (ax_short); con-leche does not support such axioms at the moment [at axiom ax_short, fold position 11] (--verified) t=0.022s\n",
        false,
    );
    let EvaluationOutcome::Evaluated(ev_lic) =
        evaluate_acceptance(&default, &dual_short, &f_lic).unwrap()
    else {
        panic!("evaluated");
    };
    assert_eq!(
        ev_lic.targets()[0].acceptance(),
        &TargetAcceptance::NotMet {
            reasons: vec![
                NotMetReason::CustomAxiomPresent,
                NotMetReason::AssumptionsIncomplete,
            ]
        }
    );

    // 5. All three standard axioms individually: Met under krino.default, DisallowedStandardAxiom under krino.axiom-free.
    let dual_acc = make_dual(
        binding.clone(),
        ExecutionPlatform::HostUnisolated,
        ConRonOutcome::Accepted,
        ParanoidOutcome::Accepted,
        "",
        false,
    );
    for std_kind in [
        StandardAxiomKind::Propext,
        StandardAxiomKind::ClassicalChoice,
        StandardAxiomKind::QuotSound,
    ] {
        let std_facts = build_worker_facts(
            &binding,
            None,
            &[SyntheticTargetSpec {
                name: "T".into(),
                standard: vec![std_kind],
                has_sorry: false,
                impersonated_std: Vec::new(),
                legacy_native: Vec::new(),
                native_assumptions: Vec::new(),
                custom_assumptions: Vec::new(),
                cmp: SyntheticCmpSpec::Match,
            }],
            &[],
        );
        let EvaluationOutcome::Evaluated(ev_def) =
            evaluate_acceptance(&default, &dual_acc, &std_facts).unwrap()
        else {
            panic!("evaluated");
        };
        assert!(matches!(ev_def.overall(), OverallAcceptance::Met(_)));
        let EvaluationOutcome::Evaluated(ev_af) =
            evaluate_acceptance(&axiom_free, &dual_acc, &std_facts).unwrap()
        else {
            panic!("evaluated");
        };
        assert_eq!(
            ev_af.targets()[0].acceptance(),
            &TargetAcceptance::NotMet {
                reasons: vec![NotMetReason::DisallowedStandardAxiom(std_kind)]
            }
        );
    }

    // 6. Declined Case (b): impersonated propext + standard axiom shape mismatch line -> [ImpersonatedStandardAxiom], discrepancy=false.
    let imp_facts = build_worker_facts(
        &binding,
        None,
        &[SyntheticTargetSpec {
            name: "T".into(),
            standard: Vec::new(),
            has_sorry: false,
            impersonated_std: vec!["propext".into()],
            legacy_native: Vec::new(),
            native_assumptions: Vec::new(),
            custom_assumptions: Vec::new(),
            cmp: SyntheticCmpSpec::Match,
        }],
        &[],
    );
    for stderr in [
        "con-ron: declined: standard axiom shape mismatch [at axiom propext, fold position 11] (--verified) t=0.022s\n",
        // Defensive synthetic NonStandardAxiom branch: never misreport ExportDeclinedByOtherDeclaration.
        "con-ron: declined: non-standard axiom (propext); con-leche does not support such axioms at the moment [at axiom propext, fold position 11] (--verified) t=0.022s\n",
    ] {
        let dual_imp = make_dual(
            binding.clone(),
            ExecutionPlatform::HostUnisolated,
            ConRonOutcome::Declined,
            ParanoidOutcome::Accepted,
            stderr,
            false,
        );
        let EvaluationOutcome::Evaluated(ev_imp) =
            evaluate_acceptance(&default, &dual_imp, &imp_facts).unwrap()
        else {
            panic!("evaluated");
        };
        assert_eq!(
            ev_imp.targets()[0].acceptance(),
            &TargetAcceptance::NotMet {
                reasons: vec![NotMetReason::ImpersonatedStandardAxiom]
            }
        );
        assert!(!ev_imp.checker_analyzer_discrepancy());
    }

    // Defensive synthetic NonStandardAxiom branch for in-closure legacy-native axiom.
    let leg_facts = build_worker_facts(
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
    let dual_leg_syn = make_dual(
        binding,
        ExecutionPlatform::HostUnisolated,
        ConRonOutcome::Declined,
        ParanoidOutcome::Accepted,
        "con-ron: declined: non-standard axiom (Lean.trustCompiler); con-leche does not support such axioms at the moment [at axiom Lean.trustCompiler, fold position 11] (--verified) t=0.022s\n",
        false,
    );
    let EvaluationOutcome::Evaluated(ev_leg_syn) =
        evaluate_acceptance(&default, &dual_leg_syn, &leg_facts).unwrap()
    else {
        panic!("evaluated");
    };
    assert_eq!(
        ev_leg_syn.targets()[0].acceptance(),
        &TargetAcceptance::NotMet {
            reasons: vec![NotMetReason::LegacyNativeAxiom]
        }
    );
    assert!(!ev_leg_syn.checker_analyzer_discrepancy());
}

#[test]
fn in_process_real_export_legacy_native_sets_pre_truncation_flag_and_verdict() {
    let proof = parse_export(
        &[
            r#"{"in":1,"str":{"pre":0,"str":"Lean"}}"#,
            r#"{"in":2,"str":{"pre":1,"str":"trustCompiler"}}"#,
            r#"{"in":3,"str":{"pre":0,"str":"T"}}"#,
            r#"{"ie":0,"sort":0}"#,
            r#"{"ie":1,"const":{"name":2,"us":[]}}"#,
            r#"{"axiom":{"name":2,"levelParams":[],"type":0,"isUnsafe":false}}"#,
            r#"{"thm":{"name":3,"levelParams":[],"type":0,"value":1,"all":[3]}}"#,
        ],
        &["T"],
    );
    let stmt = parse_export(
        &[
            r#"{"in":1,"str":{"pre":0,"str":"sorryAx"}}"#,
            r#"{"in":2,"str":{"pre":0,"str":"T"}}"#,
            r#"{"ie":0,"sort":0}"#,
            r#"{"ie":1,"const":{"name":1,"us":[]}}"#,
            r#"{"axiom":{"name":1,"levelParams":[],"type":0,"isUnsafe":false}}"#,
            r#"{"thm":{"name":2,"levelParams":[],"type":0,"value":1,"all":[2]}}"#,
        ],
        &["T"],
    );
    let (manifest, seal_digest) = make_manifest(&proof, Some(&stmt), &["T"]);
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
    // Evaluate directly on the in-process facts BEFORE JSON round-trip as well, so
    // any regression dropping `has_legacy_native` is caught by verdict evaluation directly.
    let dual_direct = make_dual(
        facts.seal_binding().clone(),
        ExecutionPlatform::HostUnisolated,
        ConRonOutcome::Accepted,
        ParanoidOutcome::Accepted,
        "",
        false,
    );
    let EvaluationOutcome::Evaluated(ev_direct) =
        evaluate_acceptance(&default_resolved(), &dual_direct, &facts).unwrap()
    else {
        panic!("evaluated");
    };
    assert_eq!(
        ev_direct.targets()[0].acceptance(),
        &TargetAcceptance::NotMet {
            reasons: vec![NotMetReason::LegacyNativeAxiom]
        }
    );
    assert!(!ev_direct.checker_analyzer_discrepancy());

    let json = facts.to_worker_json().unwrap();
    let decoded = AnalysisFacts::from_worker_json_bytes(json.as_bytes()).unwrap();
    assert_eq!(facts, decoded);
    let krino_check::facts::AnalysisRunState::Completed {
        proof_analysis: krino_check::facts::ProofAnalysisOutcome::Computed { targets, .. },
        ..
    } = decoded.state()
    else {
        panic!("computed");
    };
    assert!(targets[0].has_legacy_native());
    assert_eq!(targets[0].legacy_native_con_ron_names().len(), 1);
    assert_eq!(
        targets[0].legacy_native_con_ron_names()[0].as_str(),
        "Lean.trustCompiler"
    );

    let dual = make_dual(
        decoded.seal_binding().clone(),
        ExecutionPlatform::HostUnisolated,
        ConRonOutcome::Accepted,
        ParanoidOutcome::Accepted,
        "",
        false,
    );
    let EvaluationOutcome::Evaluated(ev) =
        evaluate_acceptance(&default_resolved(), &dual, &decoded).unwrap()
    else {
        panic!("evaluated");
    };
    assert_eq!(
        ev.targets()[0].acceptance(),
        &TargetAcceptance::NotMet {
            reasons: vec![NotMetReason::LegacyNativeAxiom]
        }
    );
    assert!(!ev.checker_analyzer_discrepancy());
}

#[test]
fn worker_json_rejects_cross_list_class_name_statement_and_canonical_contradictions() {
    let binding = SealBinding::new(
        sha256(b"contra-seal"),
        sha256(b"contra-proof"),
        Some(sha256(b"contra-stmt")),
        vec!["T".into()],
    )
    .unwrap();
    let encode_raw = |root: JsonValue| jcs::canonicalize_value(&root).unwrap().into_bytes();
    let seal_json = |stmt: Option<Digest>, targets: &[&str]| {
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
                stmt.map_or(JsonValue::Null, |d| JsonValue::String(d.to_hex())),
            ),
            (
                "targets",
                JsonValue::Array(
                    targets
                        .iter()
                        .map(|t| JsonValue::String((*t).into()))
                        .collect(),
                ),
            ),
        ])
    };
    let wrap_root = |stmt: Option<Digest>, pa: JsonValue, cmp: Vec<JsonValue>| {
        encode_raw(j_obj(vec![
            (
                "memory_enforcement",
                JsonValue::String(MemoryEnforcementStatus::EnforcedCgroupV2.as_str().into()),
            ),
            (
                "schema",
                JsonValue::String(ANALYSIS_WORKER_RESULT_SCHEMA.into()),
            ),
            ("seal_binding", seal_json(stmt, &["T"])),
            (
                "state",
                j_obj(vec![
                    ("comparison_targets", JsonValue::Array(cmp)),
                    ("kind", JsonValue::String("completed".into())),
                    ("proof_analysis", pa),
                ]),
            ),
        ]))
    };
    let match_cmp = || {
        vec![j_obj(vec![
            ("compared_dep_count", JsonValue::Number("1".into())),
            ("kind", JsonValue::String("match".into())),
            ("proposition_text", j_bt("Prop", false, 0)),
            (
                "target_type_digest",
                JsonValue::String(sha256(b"T").to_hex()),
            ),
        ])]
    };
    let empty_bounded = || {
        j_obj(vec![
            ("entries", JsonValue::Array(Vec::new())),
            ("full_sequence_sha256", JsonValue::Null),
            ("total_count", JsonValue::Number("0".into())),
            ("truncated", JsonValue::Bool(false)),
        ])
    };
    let empty_assumptions = || {
        j_obj(vec![
            ("any_name_truncated", JsonValue::Bool(false)),
            ("entries", JsonValue::Array(Vec::new())),
            ("full_sequence_sha256", JsonValue::Null),
            ("total_count", JsonValue::Number("0".into())),
            ("truncated", JsonValue::Bool(false)),
        ])
    };
    let propext_hex = expected_standard_axiom_digest(StandardAxiomKind::Propext).to_hex();
    let propext_entry = || {
        j_obj(vec![
            ("canonical_digest", JsonValue::String(propext_hex.clone())),
            (
                "class",
                j_obj(vec![
                    ("kind", JsonValue::String("standard".into())),
                    ("standard", JsonValue::String("propext".into())),
                ]),
            ),
            ("con_ron_name", j_bt("propext", false, 0)),
            ("name", j_bt("propext", false, 0)),
        ])
    };

    // Counterexample A: 32 duplicate propext entries claiming total_count=1000 while all other counts are 0.
    let raw_a = wrap_root(
        binding.statement_sha256(),
        j_obj(vec![
            ("export_non_standard_axioms", empty_bounded()),
            ("kind", JsonValue::String("computed".into())),
            (
                "targets",
                JsonValue::Array(vec![j_obj(vec![
                    ("assumptions", empty_assumptions()),
                    (
                        "axioms",
                        j_obj(vec![
                            ("entries", JsonValue::Array(vec![propext_entry(); 32])),
                            (
                                "full_sequence_sha256",
                                JsonValue::String(sha256(b"seq").to_hex()),
                            ),
                            ("total_count", JsonValue::Number("1000".into())),
                            ("truncated", JsonValue::Bool(true)),
                        ]),
                    ),
                    ("has_custom_other", JsonValue::Bool(false)),
                    ("has_impersonated_standard", JsonValue::Bool(false)),
                    ("has_legacy_native", JsonValue::Bool(false)),
                    ("has_native", JsonValue::Bool(false)),
                    ("has_sorry_ax", JsonValue::Bool(false)),
                    (
                        "impersonated_standard_con_ron_names",
                        JsonValue::Array(Vec::new()),
                    ),
                    ("legacy_native_con_ron_names", JsonValue::Array(Vec::new())),
                    ("sorry_direct_users", empty_bounded()),
                    (
                        "standard_axioms_used",
                        JsonValue::Array(vec![JsonValue::String("propext".into())]),
                    ),
                    ("target", j_bt("T", false, 0)),
                    (
                        "target_name_sha256",
                        JsonValue::String(sha256(b"T").to_hex()),
                    ),
                ])]),
            ),
        ]),
        match_cmp(),
    );
    assert_eq!(
        AnalysisFacts::from_worker_json_bytes(&raw_a)
            .unwrap_err()
            .kind(),
        FactsErrorKind::InconsistentFlags
    );

    // Counterexample B: untruncated axioms=[A, B] while assumptions=[A] drops B.
    let valid_ab = build_worker_facts(
        &binding,
        None,
        &[SyntheticTargetSpec {
            name: "T".into(),
            standard: Vec::new(),
            has_sorry: false,
            impersonated_std: Vec::new(),
            legacy_native: Vec::new(),
            native_assumptions: Vec::new(),
            custom_assumptions: vec!["ax_a".into(), "ax_b".into()],
            cmp: SyntheticCmpSpec::Match,
        }],
        &[],
    )
    .to_worker_json()
    .unwrap();
    let mut parsed_ab: JsonValue = krino_check::json::parse_json(&valid_ab, 64).unwrap();
    if let JsonValue::Object(ref mut root) = parsed_ab
        && let Some(JsonValue::Object(state)) = root.get_mut("state")
        && let Some(JsonValue::Object(pa)) = state.get_mut("proof_analysis")
        && let Some(JsonValue::Array(targets)) = pa.get_mut("targets")
        && let JsonValue::Object(t0) = &mut targets[0]
        && let Some(JsonValue::Object(asmp)) = t0.get_mut("assumptions")
    {
        if let Some(JsonValue::Array(entries)) = asmp.get_mut("entries") {
            entries.pop();
        }
        asmp.insert("total_count".into(), JsonValue::Number("1".into()));
    }
    let raw_b = encode_raw(parsed_ab);
    assert_eq!(
        AnalysisFacts::from_worker_json_bytes(&raw_b)
            .unwrap_err()
            .kind(),
        FactsErrorKind::InconsistentFlags
    );

    // Counterexample E: target assumptions total_count=40 > export_non_standard_axioms.total_count=32.
    let mut lines_40: Vec<String> = Vec::new();
    for i in 0..40usize {
        lines_40.push(format!(
            r#"{{"in":{},"str":{{"pre":0,"str":"ax_{i:02}"}}}}"#,
            i + 1
        ));
    }
    lines_40.push(r#"{"in":41,"str":{"pre":0,"str":"T"}}"#.into());
    lines_40.push(r#"{"ie":0,"sort":0}"#.into());
    for i in 1..=40usize {
        lines_40.push(format!(r#"{{"ie":{i},"const":{{"name":{i},"us":[]}}}}"#));
    }
    let mut prev = 1usize;
    for (next_ie, i) in (41usize..).zip(2..=40usize) {
        lines_40.push(format!(
            r#"{{"ie":{next_ie},"app":{{"fn":{prev},"arg":{i}}}}}"#
        ));
        prev = next_ie;
    }
    for i in 1..=40usize {
        lines_40.push(format!(
            r#"{{"axiom":{{"name":{i},"levelParams":[],"type":0,"isUnsafe":false}}}}"#
        ));
    }
    lines_40.push(format!(
        r#"{{"thm":{{"name":41,"levelParams":[],"type":0,"value":{prev},"all":[41]}}}}"#
    ));
    let refs_40: Vec<&str> = lines_40.iter().map(String::as_str).collect();
    let proof_40 = parse_export(&refs_40, &["T"]);
    let (m40, d40) = make_manifest(&proof_40, None, &["T"]);
    let a40 = analyze_export(&proof_40).unwrap();
    let f40 = AnalysisFacts::from_in_process_inputs(
        &m40,
        d40,
        &proof_40,
        ProofAnalysisInput::Computed(&a40),
        ComparisonInput::Unavailable {
            kind: CompareUnavailableKind::NotRun,
            note: "not run",
        },
        MemoryEnforcementStatus::EnforcedCgroupV2,
    )
    .unwrap();
    let mut v40 = krino_check::json::parse_json(&f40.to_worker_json().unwrap(), 64).unwrap();
    if let JsonValue::Object(ref mut root) = v40
        && let Some(JsonValue::Object(state)) = root.get_mut("state")
        && let Some(JsonValue::Object(pa)) = state.get_mut("proof_analysis")
        && let Some(JsonValue::Object(ens)) = pa.get_mut("export_non_standard_axioms")
    {
        if let Some(JsonValue::Array(entries)) = ens.get_mut("entries") {
            entries.truncate(32);
        }
        ens.insert("total_count".into(), JsonValue::Number("32".into()));
    }
    assert_eq!(
        AnalysisFacts::from_worker_json_bytes(&encode_raw(v40))
            .unwrap_err()
            .kind(),
        FactsErrorKind::InconsistentFlags
    );

    // Counterexample F: standard_axioms_used=["propext"] while export_non_standard_axioms also lists "propext".
    let std_p = build_worker_facts(
        &binding,
        None,
        &[SyntheticTargetSpec {
            name: "T".into(),
            standard: vec![StandardAxiomKind::Propext],
            has_sorry: false,
            impersonated_std: Vec::new(),
            legacy_native: Vec::new(),
            native_assumptions: Vec::new(),
            custom_assumptions: Vec::new(),
            cmp: SyntheticCmpSpec::Match,
        }],
        &[],
    )
    .to_worker_json()
    .unwrap();
    let mut vf = krino_check::json::parse_json(&std_p, 64).unwrap();
    if let JsonValue::Object(ref mut root) = vf
        && let Some(JsonValue::Object(state)) = root.get_mut("state")
        && let Some(JsonValue::Object(pa)) = state.get_mut("proof_analysis")
        && let Some(JsonValue::Object(ens)) = pa.get_mut("export_non_standard_axioms")
    {
        ens.insert(
            "entries".into(),
            JsonValue::Array(vec![j_obj(vec![
                ("con_ron_name", j_bt("propext", false, 0)),
                ("display_name", j_bt("propext", false, 0)),
            ])]),
        );
        ens.insert("total_count".into(), JsonValue::Number("1".into()));
    }
    assert_eq!(
        AnalysisFacts::from_worker_json_bytes(&encode_raw(vf))
            .unwrap_err()
            .kind(),
        FactsErrorKind::InconsistentFlags
    );

    // Counterexample C: Lean.ofReduceBool disguised as Standard(Propext).
    let raw_c = std_p.replace(r#""text":"propext""#, r#""text":"Lean.ofReduceBool""#);
    assert_eq!(
        AnalysisFacts::from_worker_json_bytes(raw_c.as_bytes())
            .unwrap_err()
            .kind(),
        FactsErrorKind::InconsistentFlags
    );

    // Counterexample D: Lean.ofReduceBool disguised as ordinary custom assumption.
    let valid_cus = build_worker_facts(
        &binding,
        None,
        &[SyntheticTargetSpec {
            name: "T".into(),
            standard: Vec::new(),
            has_sorry: false,
            impersonated_std: Vec::new(),
            legacy_native: Vec::new(),
            native_assumptions: Vec::new(),
            custom_assumptions: vec!["harmless".into()],
            cmp: SyntheticCmpSpec::Match,
        }],
        &[],
    )
    .to_worker_json()
    .unwrap();
    let raw_d = valid_cus.replace(r#""text":"harmless""#, r#""text":"Lean.ofReduceBool""#);
    assert_eq!(
        AnalysisFacts::from_worker_json_bytes(raw_d.as_bytes())
            .unwrap_err()
            .kind(),
        FactsErrorKind::InconsistentFlags
    );

    // Mismatched display name vs con_ron_name ({name:"harmless", con_ron_name:"evil"}).
    let raw_split = valid_cus.replacen(
        r#""con_ron_name":{"omitted_chars":0,"text":"harmless","truncated":false}"#,
        r#""con_ron_name":{"omitted_chars":0,"text":"evil","truncated":false}"#,
        3,
    );
    assert_eq!(
        AnalysisFacts::from_worker_json_bytes(raw_split.as_bytes())
            .unwrap_err()
            .kind(),
        FactsErrorKind::InconsistentFlags
    );

    // Non-standard name inside impersonated_standard_con_ron_names (["bar"]).
    let valid_imp = build_worker_facts(
        &binding,
        None,
        &[SyntheticTargetSpec {
            name: "T".into(),
            standard: Vec::new(),
            has_sorry: false,
            impersonated_std: vec!["propext".into()],
            legacy_native: Vec::new(),
            native_assumptions: Vec::new(),
            custom_assumptions: Vec::new(),
            cmp: SyntheticCmpSpec::Match,
        }],
        &[],
    )
    .to_worker_json()
    .unwrap();
    let raw_bad_imp = valid_imp.replace(r#""text":"propext""#, r#""text":"bar""#);
    assert_eq!(
        AnalysisFacts::from_worker_json_bytes(raw_bad_imp.as_bytes())
            .unwrap_err()
            .kind(),
        FactsErrorKind::InconsistentFlags
    );

    // Missing statement_sha256 (null) with Match or Mismatch rejected; Unavailable accepted!
    let raw_no_stmt_match = valid_cus.replacen(
        &format!(
            r#""statement_sha256":"{}""#,
            binding.statement_sha256().unwrap().to_hex()
        ),
        r#""statement_sha256":null"#,
        1,
    );
    assert_eq!(
        AnalysisFacts::from_worker_json_bytes(raw_no_stmt_match.as_bytes())
            .unwrap_err()
            .kind(),
        FactsErrorKind::InconsistentFlags
    );
    let binding_no_stmt = SealBinding::new(
        sha256(b"ns-seal"),
        sha256(b"ns-proof"),
        None,
        vec!["T".into()],
    )
    .unwrap();
    let ok_no_stmt = build_worker_facts(
        &binding_no_stmt,
        None,
        &[SyntheticTargetSpec {
            name: "T".into(),
            standard: Vec::new(),
            has_sorry: false,
            impersonated_std: Vec::new(),
            legacy_native: Vec::new(),
            native_assumptions: Vec::new(),
            custom_assumptions: Vec::new(),
            cmp: SyntheticCmpSpec::Unavailable(CompareUnavailableKind::MissingStatementExport),
        }],
        &[],
    );
    assert!(
        AnalysisFacts::from_worker_json_bytes(ok_no_stmt.to_worker_json().unwrap().as_bytes())
            .is_ok()
    );

    // Non-canonical standard_axioms_used order rejected as NotCanonical.
    let two_std = build_worker_facts(
        &binding,
        None,
        &[SyntheticTargetSpec {
            name: "T".into(),
            standard: vec![
                StandardAxiomKind::ClassicalChoice,
                StandardAxiomKind::Propext,
            ],
            has_sorry: false,
            impersonated_std: Vec::new(),
            legacy_native: Vec::new(),
            native_assumptions: Vec::new(),
            custom_assumptions: Vec::new(),
            cmp: SyntheticCmpSpec::Match,
        }],
        &[],
    )
    .to_worker_json()
    .unwrap();
    let bad_std_order = two_std.replacen(
        r#"["Classical.choice","propext"]"#,
        r#"["propext","Classical.choice"]"#,
        1,
    );
    assert_ne!(bad_std_order, two_std);
    assert_eq!(
        AnalysisFacts::from_worker_json_bytes(bad_std_order.as_bytes())
            .unwrap_err()
            .kind(),
        FactsErrorKind::NotCanonical
    );

    // Truncated BoundedText missing `…[N more characters]` or `…[truncated]` suffix rejected.
    let bad_name_suffix = valid_cus.replacen(
        r#"{"omitted_chars":0,"text":"T","truncated":false}"#,
        r#"{"omitted_chars":999,"text":"T","truncated":true}"#,
        1,
    );
    assert_eq!(
        AnalysisFacts::from_worker_json_bytes(bad_name_suffix.as_bytes())
            .unwrap_err()
            .kind(),
        FactsErrorKind::InconsistentFlags
    );
    let bad_prop_suffix = valid_cus.replacen(
        r#""proposition_text":{"omitted_chars":0,"text":"Prop","truncated":false}"#,
        r#""proposition_text":{"omitted_chars":0,"text":"Prop","truncated":true}"#,
        1,
    );
    assert_eq!(
        AnalysisFacts::from_worker_json_bytes(bad_prop_suffix.as_bytes())
            .unwrap_err()
            .kind(),
        FactsErrorKind::InconsistentFlags
    );

    // Two >512-char targets sharing identical 512-char prefix & total length:
    // index 1 mismatch must not swap with index 0, and swapping targets in JSON fails with TargetMismatch.
    let prefix_515 = "a".repeat(515);
    let t_long_a = format!("{prefix_515}A");
    let t_long_b = format!("{prefix_515}B");
    let proof_2long = parse_export(
        &[
            &format!(r#"{{"in":1,"str":{{"pre":0,"str":"{t_long_a}"}}}}"#),
            &format!(r#"{{"in":2,"str":{{"pre":0,"str":"{t_long_b}"}}}}"#),
            r#"{"il":1,"succ":0}"#,
            r#"{"ie":0,"sort":0}"#,
            r#"{"ie":1,"sort":1}"#,
            r#"{"thm":{"name":1,"levelParams":[],"type":0,"value":0,"all":[1]}}"#,
            r#"{"thm":{"name":2,"levelParams":[],"type":0,"value":0,"all":[2]}}"#,
        ],
        &[&t_long_a, &t_long_b],
    );
    let stmt_2long = parse_export(
        &[
            &format!(r#"{{"in":1,"str":{{"pre":0,"str":"{t_long_a}"}}}}"#),
            &format!(r#"{{"in":2,"str":{{"pre":0,"str":"{t_long_b}"}}}}"#),
            r#"{"in":3,"str":{"pre":0,"str":"sorryAx"}}"#,
            r#"{"il":1,"succ":0}"#,
            r#"{"ie":0,"sort":0}"#,
            r#"{"ie":1,"sort":1}"#,
            r#"{"ie":2,"const":{"name":3,"us":[]}}"#,
            r#"{"axiom":{"name":3,"levelParams":[],"type":0,"isUnsafe":false}}"#,
            r#"{"thm":{"name":1,"levelParams":[],"type":0,"value":2,"all":[1]}}"#,
            // Only the SECOND long target mismatches!
            r#"{"thm":{"name":2,"levelParams":[],"type":1,"value":2,"all":[2]}}"#,
        ],
        &[&t_long_a, &t_long_b],
    );
    let (m2l, d2l) = make_manifest(&proof_2long, Some(&stmt_2long), &[&t_long_a, &t_long_b]);
    let a2l = analyze_export(&proof_2long).unwrap();
    let cmp_err_2l = compare_exports(&proof_2long, &stmt_2long).unwrap_err();
    assert_eq!(cmp_err_2l.target_index(), Some(1));
    let f2l = AnalysisFacts::from_in_process(
        &m2l,
        d2l,
        &proof_2long,
        Ok(&a2l),
        Err(&cmp_err_2l),
        MemoryEnforcementStatus::EnforcedCgroupV2,
    )
    .unwrap();
    let f2l_json = f2l.to_worker_json().unwrap();
    let f2l_dec = AnalysisFacts::from_worker_json_bytes(f2l_json.as_bytes()).unwrap();
    assert_eq!(f2l, f2l_dec);
    let krino_check::facts::AnalysisRunState::Completed {
        comparison_targets, ..
    } = f2l_dec.state()
    else {
        panic!("completed");
    };
    assert!(matches!(
        comparison_targets[0],
        krino_check::facts::TargetComparisonFact::AbortedBySiblingFailure {
            failing_target_index: 1,
            ..
        }
    ));
    assert!(matches!(
        comparison_targets[1],
        krino_check::facts::TargetComparisonFact::Mismatch { .. }
    ));

    // Swapping target_name_sha256 between the two identical-prefix >512-char targets fails as TargetMismatch.
    let sha_a = sha256(t_long_a.as_bytes()).to_hex();
    let sha_b = sha256(t_long_b.as_bytes()).to_hex();
    let swapped_2l = f2l_json
        .replacen(&sha_a, "__TMP_SHA__", 1)
        .replacen(&sha_b, &sha_a, 1)
        .replacen("__TMP_SHA__", &sha_b, 1);
    assert_eq!(
        AnalysisFacts::from_worker_json_bytes(swapped_2l.as_bytes())
            .unwrap_err()
            .kind(),
        FactsErrorKind::TargetMismatch
    );

    // Isolated guard tests (each bypasses every other check so only one guard catches it):
    // (1) Partition count identity alone: truncated 32 distinct entries with assumptions.total_count=35
    //     vs axioms.total_count=40 (all other flags/counts zero, export total_count=40).
    let mut v40_part = krino_check::json::parse_json(&f40.to_worker_json().unwrap(), 64).unwrap();
    if let JsonValue::Object(ref mut root) = v40_part
        && let Some(JsonValue::Object(state)) = root.get_mut("state")
        && let Some(JsonValue::Object(pa)) = state.get_mut("proof_analysis")
        && let Some(JsonValue::Array(targets)) = pa.get_mut("targets")
        && let JsonValue::Object(t0) = &mut targets[0]
        && let Some(JsonValue::Object(asmp)) = t0.get_mut("assumptions")
    {
        asmp.insert("total_count".into(), JsonValue::Number("35".into()));
    }
    assert_eq!(
        AnalysisFacts::from_worker_json_bytes(&encode_raw(v40_part))
            .unwrap_err()
            .kind(),
        FactsErrorKind::InconsistentFlags
    );

    // (2) Element-wise projection check alone: axioms=[ax_a, ax_b], assumptions=[ax_b, ax_a]
    //     (same total_count=2, distinct names, valid export full set).
    let mut v_rev = krino_check::json::parse_json(&valid_ab, 64).unwrap();
    if let JsonValue::Object(ref mut root) = v_rev
        && let Some(JsonValue::Object(state)) = root.get_mut("state")
        && let Some(JsonValue::Object(pa)) = state.get_mut("proof_analysis")
        && let Some(JsonValue::Array(targets)) = pa.get_mut("targets")
        && let JsonValue::Object(t0) = &mut targets[0]
        && let Some(JsonValue::Object(asmp)) = t0.get_mut("assumptions")
        && let Some(JsonValue::Array(entries)) = asmp.get_mut("entries")
    {
        entries.reverse();
    }
    assert_eq!(
        AnalysisFacts::from_worker_json_bytes(&encode_raw(v_rev))
            .unwrap_err()
            .kind(),
        FactsErrorKind::InconsistentFlags
    );

    // (3) Duplicate untruncated name rejection alone: axioms=[ax_a, ax_a] AND assumptions=[ax_a, ax_a]
    //     (passes partition count 2==2 and element projection).
    let mut v_dup = krino_check::json::parse_json(&valid_ab, 64).unwrap();
    if let JsonValue::Object(ref mut root) = v_dup
        && let Some(JsonValue::Object(state)) = root.get_mut("state")
        && let Some(JsonValue::Object(pa)) = state.get_mut("proof_analysis")
        && let Some(JsonValue::Array(targets)) = pa.get_mut("targets")
        && let JsonValue::Object(t0) = &mut targets[0]
    {
        if let Some(JsonValue::Object(ax)) = t0.get_mut("axioms")
            && let Some(JsonValue::Array(entries)) = ax.get_mut("entries")
        {
            entries[1] = entries[0].clone();
        }
        if let Some(JsonValue::Object(asmp)) = t0.get_mut("assumptions")
            && let Some(JsonValue::Array(entries)) = asmp.get_mut("entries")
        {
            entries[1] = entries[0].clone();
        }
    }
    assert_eq!(
        AnalysisFacts::from_worker_json_bytes(&encode_raw(v_dup))
            .unwrap_err()
            .kind(),
        FactsErrorKind::InconsistentFlags
    );

    // (4) assumption_kind_matches_name alone: truncated axioms=[Classical.choice, ax_00..ax_30]
    //     (32 entries, total_count=33) while assumptions=[ax_00..ax_30, Lean.ofReduceBool]
    //     (32 entries, total_count=32): index 31 never passes through parse_axiom_fact.
    let choice_hex = expected_standard_axiom_digest(StandardAxiomKind::ClassicalChoice).to_hex();
    let mut ax_32_with_choice = vec![j_obj(vec![
        ("canonical_digest", JsonValue::String(choice_hex)),
        (
            "class",
            j_obj(vec![
                ("kind", JsonValue::String("standard".into())),
                ("standard", JsonValue::String("Classical.choice".into())),
            ]),
        ),
        ("con_ron_name", j_bt("Classical.choice", false, 0)),
        ("name", j_bt("Classical.choice", false, 0)),
    ])];
    let mut asmp_32_bad_tail = Vec::new();
    let mut ens_32_bad_tail = vec![j_obj(vec![
        ("con_ron_name", j_bt("Lean.ofReduceBool", false, 0)),
        ("display_name", j_bt("Lean.ofReduceBool", false, 0)),
    ])];
    for i in 0..31usize {
        let nm = format!("ax_{i:02}");
        let dig = sha256(nm.as_bytes()).to_hex();
        ax_32_with_choice.push(j_obj(vec![
            ("canonical_digest", JsonValue::String(dig.clone())),
            (
                "class",
                j_obj(vec![
                    ("impersonated_standard", JsonValue::Bool(false)),
                    ("kind", JsonValue::String("other".into())),
                    ("legacy_native", JsonValue::Bool(false)),
                ]),
            ),
            ("con_ron_name", j_bt(&nm, false, 0)),
            ("name", j_bt(&nm, false, 0)),
        ]));
        asmp_32_bad_tail.push(j_obj(vec![
            ("canonical_digest", JsonValue::String(dig)),
            ("con_ron_name", j_bt(&nm, false, 0)),
            ("kind", JsonValue::String("custom".into())),
            ("name", j_bt(&nm, false, 0)),
        ]));
        ens_32_bad_tail.push(j_obj(vec![
            ("con_ron_name", j_bt(&nm, false, 0)),
            ("display_name", j_bt(&nm, false, 0)),
        ]));
    }
    asmp_32_bad_tail.push(j_obj(vec![
        (
            "canonical_digest",
            JsonValue::String(sha256(b"leg-tail").to_hex()),
        ),
        ("con_ron_name", j_bt("Lean.ofReduceBool", false, 0)),
        ("kind", JsonValue::String("custom".into())),
        ("name", j_bt("Lean.ofReduceBool", false, 0)),
    ]));
    let raw_tail_kind = wrap_root(
        binding.statement_sha256(),
        j_obj(vec![
            (
                "export_non_standard_axioms",
                j_obj(vec![
                    ("entries", JsonValue::Array(ens_32_bad_tail)),
                    ("full_sequence_sha256", JsonValue::Null),
                    ("total_count", JsonValue::Number("32".into())),
                    ("truncated", JsonValue::Bool(false)),
                ]),
            ),
            ("kind", JsonValue::String("computed".into())),
            (
                "targets",
                JsonValue::Array(vec![j_obj(vec![
                    (
                        "assumptions",
                        j_obj(vec![
                            ("any_name_truncated", JsonValue::Bool(false)),
                            ("entries", JsonValue::Array(asmp_32_bad_tail)),
                            ("full_sequence_sha256", JsonValue::Null),
                            ("total_count", JsonValue::Number("32".into())),
                            ("truncated", JsonValue::Bool(false)),
                        ]),
                    ),
                    (
                        "axioms",
                        j_obj(vec![
                            ("entries", JsonValue::Array(ax_32_with_choice)),
                            (
                                "full_sequence_sha256",
                                JsonValue::String(sha256(b"seq33").to_hex()),
                            ),
                            ("total_count", JsonValue::Number("33".into())),
                            ("truncated", JsonValue::Bool(true)),
                        ]),
                    ),
                    ("has_custom_other", JsonValue::Bool(true)),
                    ("has_impersonated_standard", JsonValue::Bool(false)),
                    ("has_legacy_native", JsonValue::Bool(false)),
                    ("has_native", JsonValue::Bool(false)),
                    ("has_sorry_ax", JsonValue::Bool(false)),
                    (
                        "impersonated_standard_con_ron_names",
                        JsonValue::Array(Vec::new()),
                    ),
                    ("legacy_native_con_ron_names", JsonValue::Array(Vec::new())),
                    ("sorry_direct_users", empty_bounded()),
                    (
                        "standard_axioms_used",
                        JsonValue::Array(vec![JsonValue::String("Classical.choice".into())]),
                    ),
                    ("target", j_bt("T", false, 0)),
                    (
                        "target_name_sha256",
                        JsonValue::String(sha256(b"T").to_hex()),
                    ),
                ])]),
            ),
        ]),
        match_cmp(),
    );
    assert_eq!(
        AnalysisFacts::from_worker_json_bytes(&raw_tail_kind)
            .unwrap_err()
            .kind(),
        FactsErrorKind::InconsistentFlags
    );

    // (5) impersonated_standard_con_ron_names allowlist alone: truncated axioms=[ax_00..ax_31]
    //     (total_count=33, truncated=true) while impersonated_standard_con_ron_names=["bar"]
    //     never appears inside axioms.entries (so parse_axiom_fact never sees "bar").
    let mut ax_32_only_cus = Vec::new();
    let mut asmp_32_only_cus = Vec::new();
    let mut ens_33_with_bar = Vec::new();
    for i in 0..32usize {
        let nm = format!("ax_{i:02}");
        let dig = sha256(nm.as_bytes()).to_hex();
        ax_32_only_cus.push(j_obj(vec![
            ("canonical_digest", JsonValue::String(dig.clone())),
            (
                "class",
                j_obj(vec![
                    ("impersonated_standard", JsonValue::Bool(false)),
                    ("kind", JsonValue::String("other".into())),
                    ("legacy_native", JsonValue::Bool(false)),
                ]),
            ),
            ("con_ron_name", j_bt(&nm, false, 0)),
            ("name", j_bt(&nm, false, 0)),
        ]));
        asmp_32_only_cus.push(j_obj(vec![
            ("canonical_digest", JsonValue::String(dig)),
            ("con_ron_name", j_bt(&nm, false, 0)),
            ("kind", JsonValue::String("custom".into())),
            ("name", j_bt(&nm, false, 0)),
        ]));
        ens_33_with_bar.push(j_obj(vec![
            ("con_ron_name", j_bt(&nm, false, 0)),
            ("display_name", j_bt(&nm, false, 0)),
        ]));
    }
    ens_33_with_bar.push(j_obj(vec![
        ("con_ron_name", j_bt("bar", false, 0)),
        ("display_name", j_bt("bar", false, 0)),
    ]));
    let raw_bar_allowlist = wrap_root(
        binding.statement_sha256(),
        j_obj(vec![
            (
                "export_non_standard_axioms",
                j_obj(vec![
                    ("entries", JsonValue::Array(ens_33_with_bar)),
                    ("full_sequence_sha256", JsonValue::Null),
                    ("total_count", JsonValue::Number("33".into())),
                    ("truncated", JsonValue::Bool(false)),
                ]),
            ),
            ("kind", JsonValue::String("computed".into())),
            (
                "targets",
                JsonValue::Array(vec![j_obj(vec![
                    (
                        "assumptions",
                        j_obj(vec![
                            ("any_name_truncated", JsonValue::Bool(false)),
                            ("entries", JsonValue::Array(asmp_32_only_cus)),
                            ("full_sequence_sha256", JsonValue::Null),
                            ("total_count", JsonValue::Number("32".into())),
                            ("truncated", JsonValue::Bool(false)),
                        ]),
                    ),
                    (
                        "axioms",
                        j_obj(vec![
                            ("entries", JsonValue::Array(ax_32_only_cus)),
                            (
                                "full_sequence_sha256",
                                JsonValue::String(sha256(b"seq33b").to_hex()),
                            ),
                            ("total_count", JsonValue::Number("33".into())),
                            ("truncated", JsonValue::Bool(true)),
                        ]),
                    ),
                    ("has_custom_other", JsonValue::Bool(true)),
                    ("has_impersonated_standard", JsonValue::Bool(true)),
                    ("has_legacy_native", JsonValue::Bool(false)),
                    ("has_native", JsonValue::Bool(false)),
                    ("has_sorry_ax", JsonValue::Bool(false)),
                    (
                        "impersonated_standard_con_ron_names",
                        JsonValue::Array(vec![j_bt("bar", false, 0)]),
                    ),
                    ("legacy_native_con_ron_names", JsonValue::Array(Vec::new())),
                    ("sorry_direct_users", empty_bounded()),
                    ("standard_axioms_used", JsonValue::Array(Vec::new())),
                    ("target", j_bt("T", false, 0)),
                    (
                        "target_name_sha256",
                        JsonValue::String(sha256(b"T").to_hex()),
                    ),
                ])]),
            ),
        ]),
        match_cmp(),
    );
    assert_eq!(
        AnalysisFacts::from_worker_json_bytes(&raw_bar_allowlist)
            .unwrap_err()
            .kind(),
        FactsErrorKind::InconsistentFlags
    );

    // (6) legacy_native_con_ron_names allowlist alone: truncated axioms=[ax_00..ax_31]
    //     (total_count=33) with legacy_native_con_ron_names=["bar"] present in export_non_standard_axioms.
    let mut v_leg_allow =
        krino_check::json::parse_json(std::str::from_utf8(&raw_bar_allowlist).unwrap(), 64)
            .unwrap();
    if let JsonValue::Object(ref mut root) = v_leg_allow
        && let Some(JsonValue::Object(state)) = root.get_mut("state")
        && let Some(JsonValue::Object(pa)) = state.get_mut("proof_analysis")
        && let Some(JsonValue::Array(targets)) = pa.get_mut("targets")
        && let JsonValue::Object(t0) = &mut targets[0]
    {
        t0.insert("has_impersonated_standard".into(), JsonValue::Bool(false));
        t0.insert(
            "impersonated_standard_con_ron_names".into(),
            JsonValue::Array(Vec::new()),
        );
        t0.insert("has_legacy_native".into(), JsonValue::Bool(true));
        t0.insert(
            "legacy_native_con_ron_names".into(),
            JsonValue::Array(vec![j_bt("bar", false, 0)]),
        );
    }
    assert_eq!(
        AnalysisFacts::from_worker_json_bytes(&encode_raw(v_leg_allow))
            .unwrap_err()
            .kind(),
        FactsErrorKind::InconsistentFlags
    );

    // (7) Allowlist strict ascending order alone (both impersonated_standard_con_ron_names
    //     and legacy_native_con_ron_names), using valid allowlisted names in descending order
    //     while axioms.entries holds 32 custom entries (total_count=34, truncated=true).
    for (is_imp, pair) in [
        (true, ["propext", "Classical.choice"]),
        (false, ["Lean.trustCompiler", "Lean.ofReduceBool"]),
    ] {
        let mut v_ord =
            krino_check::json::parse_json(std::str::from_utf8(&raw_bar_allowlist).unwrap(), 64)
                .unwrap();
        if let JsonValue::Object(ref mut root) = v_ord
            && let Some(JsonValue::Object(state)) = root.get_mut("state")
            && let Some(JsonValue::Object(pa)) = state.get_mut("proof_analysis")
        {
            if let Some(JsonValue::Object(ens)) = pa.get_mut("export_non_standard_axioms") {
                if let Some(JsonValue::Array(entries)) = ens.get_mut("entries") {
                    entries.pop(); // drop "bar"
                    for nm in pair {
                        entries.push(j_obj(vec![
                            ("con_ron_name", j_bt(nm, false, 0)),
                            ("display_name", j_bt(nm, false, 0)),
                        ]));
                    }
                }
                ens.insert("total_count".into(), JsonValue::Number("34".into()));
            }
            if let Some(JsonValue::Array(targets)) = pa.get_mut("targets")
                && let JsonValue::Object(t0) = &mut targets[0]
            {
                if let Some(JsonValue::Object(ax)) = t0.get_mut("axioms") {
                    ax.insert("total_count".into(), JsonValue::Number("34".into()));
                }
                t0.insert("has_impersonated_standard".into(), JsonValue::Bool(is_imp));
                t0.insert("has_legacy_native".into(), JsonValue::Bool(!is_imp));
                let arr = JsonValue::Array(pair.iter().map(|nm| j_bt(nm, false, 0)).collect());
                if is_imp {
                    t0.insert("impersonated_standard_con_ron_names".into(), arr);
                    t0.insert(
                        "legacy_native_con_ron_names".into(),
                        JsonValue::Array(Vec::new()),
                    );
                } else {
                    t0.insert(
                        "impersonated_standard_con_ron_names".into(),
                        JsonValue::Array(Vec::new()),
                    );
                    t0.insert("legacy_native_con_ron_names".into(), arr);
                }
            }
        }
        assert_eq!(
            AnalysisFacts::from_worker_json_bytes(&encode_raw(v_ord))
                .unwrap_err()
                .kind(),
            FactsErrorKind::InconsistentFlags,
            "descending allowlist must fail (is_imp={is_imp})"
        );
    }

    // (8) Standard-vs-impersonated disjointness alone with TRUNCATED export_non_standard_axioms
    //     (so the `!export.is_truncated()` standard-vs-export guard does not shadow it):
    //     both same-target and cross-target (T0 genuine propext, T1 impersonated propext).
    let truncated_dummy_export = || {
        let entries: Vec<JsonValue> = (0..128usize)
            .map(|i| {
                let nm = format!("dummy_{i:03}");
                j_obj(vec![
                    ("con_ron_name", j_bt(&nm, false, 0)),
                    ("display_name", j_bt(&nm, false, 0)),
                ])
            })
            .collect();
        j_obj(vec![
            ("entries", JsonValue::Array(entries)),
            (
                "full_sequence_sha256",
                JsonValue::String(sha256(b"dummy-129").to_hex()),
            ),
            ("total_count", JsonValue::Number("129".into())),
            ("truncated", JsonValue::Bool(true)),
        ])
    };
    let propext_hex = expected_standard_axiom_digest(StandardAxiomKind::Propext).to_hex();
    let std_propext_entry = || {
        j_obj(vec![
            ("canonical_digest", JsonValue::String(propext_hex.clone())),
            (
                "class",
                j_obj(vec![
                    ("kind", JsonValue::String("standard".into())),
                    ("standard", JsonValue::String("propext".into())),
                ]),
            ),
            ("con_ron_name", j_bt("propext", false, 0)),
            ("name", j_bt("propext", false, 0)),
        ])
    };
    let imp_propext_entry = || {
        j_obj(vec![
            (
                "canonical_digest",
                JsonValue::String(sha256(b"fake-propext").to_hex()),
            ),
            (
                "class",
                j_obj(vec![
                    ("impersonated_standard", JsonValue::Bool(true)),
                    ("kind", JsonValue::String("other".into())),
                    ("legacy_native", JsonValue::Bool(false)),
                ]),
            ),
            ("con_ron_name", j_bt("propext", false, 0)),
            ("name", j_bt("propext", false, 0)),
        ])
    };
    // (8a) Same-target genuine + impersonated `propext` (truncated axioms so impersonated is in tail).
    let mut same_tgt_ax = vec![std_propext_entry()];
    let mut same_tgt_asmp = Vec::new();
    for i in 0..31usize {
        let nm = format!("ax_{i:02}");
        let dig = sha256(nm.as_bytes()).to_hex();
        same_tgt_ax.push(j_obj(vec![
            ("canonical_digest", JsonValue::String(dig.clone())),
            (
                "class",
                j_obj(vec![
                    ("impersonated_standard", JsonValue::Bool(false)),
                    ("kind", JsonValue::String("other".into())),
                    ("legacy_native", JsonValue::Bool(false)),
                ]),
            ),
            ("con_ron_name", j_bt(&nm, false, 0)),
            ("name", j_bt(&nm, false, 0)),
        ]));
        same_tgt_asmp.push(j_obj(vec![
            ("canonical_digest", JsonValue::String(dig)),
            ("con_ron_name", j_bt(&nm, false, 0)),
            ("kind", JsonValue::String("custom".into())),
            ("name", j_bt(&nm, false, 0)),
        ]));
    }
    let raw_same_std_imp = wrap_root(
        binding.statement_sha256(),
        j_obj(vec![
            ("export_non_standard_axioms", truncated_dummy_export()),
            ("kind", JsonValue::String("computed".into())),
            (
                "targets",
                JsonValue::Array(vec![j_obj(vec![
                    (
                        "assumptions",
                        j_obj(vec![
                            ("any_name_truncated", JsonValue::Bool(false)),
                            ("entries", JsonValue::Array(same_tgt_asmp)),
                            ("full_sequence_sha256", JsonValue::Null),
                            ("total_count", JsonValue::Number("31".into())),
                            ("truncated", JsonValue::Bool(false)),
                        ]),
                    ),
                    (
                        "axioms",
                        j_obj(vec![
                            ("entries", JsonValue::Array(same_tgt_ax)),
                            (
                                "full_sequence_sha256",
                                JsonValue::String(sha256(b"same-si").to_hex()),
                            ),
                            ("total_count", JsonValue::Number("33".into())),
                            ("truncated", JsonValue::Bool(true)),
                        ]),
                    ),
                    ("has_custom_other", JsonValue::Bool(true)),
                    ("has_impersonated_standard", JsonValue::Bool(true)),
                    ("has_legacy_native", JsonValue::Bool(false)),
                    ("has_native", JsonValue::Bool(false)),
                    ("has_sorry_ax", JsonValue::Bool(false)),
                    (
                        "impersonated_standard_con_ron_names",
                        JsonValue::Array(vec![j_bt("propext", false, 0)]),
                    ),
                    ("legacy_native_con_ron_names", JsonValue::Array(Vec::new())),
                    ("sorry_direct_users", empty_bounded()),
                    (
                        "standard_axioms_used",
                        JsonValue::Array(vec![JsonValue::String("propext".into())]),
                    ),
                    ("target", j_bt("T", false, 0)),
                    (
                        "target_name_sha256",
                        JsonValue::String(sha256(b"T").to_hex()),
                    ),
                ])]),
            ),
        ]),
        match_cmp(),
    );
    assert_eq!(
        AnalysisFacts::from_worker_json_bytes(&raw_same_std_imp)
            .unwrap_err()
            .kind(),
        FactsErrorKind::InconsistentFlags
    );
    // (8b) Cross-target genuine `propext` (T0) + impersonated `propext` (T1), truncated export:
    //      passes per-target checks and is caught EXCLUSIVELY by cross-target `all_std` vs `all_imp`.
    let raw_cross_std_imp = encode_raw(j_obj(vec![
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
            seal_json(binding.statement_sha256(), &["T0", "T1"]),
        ),
        (
            "state",
            j_obj(vec![
                (
                    "comparison_targets",
                    JsonValue::Array(vec![match_cmp().remove(0), match_cmp().remove(0)]),
                ),
                ("kind", JsonValue::String("completed".into())),
                (
                    "proof_analysis",
                    j_obj(vec![
                        ("export_non_standard_axioms", truncated_dummy_export()),
                        ("kind", JsonValue::String("computed".into())),
                        (
                            "targets",
                            JsonValue::Array(vec![
                                j_obj(vec![
                                    (
                                        "assumptions",
                                        j_obj(vec![
                                            ("any_name_truncated", JsonValue::Bool(false)),
                                            ("entries", JsonValue::Array(Vec::new())),
                                            ("full_sequence_sha256", JsonValue::Null),
                                            ("total_count", JsonValue::Number("0".into())),
                                            ("truncated", JsonValue::Bool(false)),
                                        ]),
                                    ),
                                    (
                                        "axioms",
                                        j_obj(vec![
                                            (
                                                "entries",
                                                JsonValue::Array(vec![std_propext_entry()]),
                                            ),
                                            ("full_sequence_sha256", JsonValue::Null),
                                            ("total_count", JsonValue::Number("1".into())),
                                            ("truncated", JsonValue::Bool(false)),
                                        ]),
                                    ),
                                    ("has_custom_other", JsonValue::Bool(false)),
                                    ("has_impersonated_standard", JsonValue::Bool(false)),
                                    ("has_legacy_native", JsonValue::Bool(false)),
                                    ("has_native", JsonValue::Bool(false)),
                                    ("has_sorry_ax", JsonValue::Bool(false)),
                                    (
                                        "impersonated_standard_con_ron_names",
                                        JsonValue::Array(Vec::new()),
                                    ),
                                    ("legacy_native_con_ron_names", JsonValue::Array(Vec::new())),
                                    ("sorry_direct_users", empty_bounded()),
                                    (
                                        "standard_axioms_used",
                                        JsonValue::Array(vec![JsonValue::String("propext".into())]),
                                    ),
                                    ("target", j_bt("T0", false, 0)),
                                    (
                                        "target_name_sha256",
                                        JsonValue::String(sha256(b"T0").to_hex()),
                                    ),
                                ]),
                                j_obj(vec![
                                    (
                                        "assumptions",
                                        j_obj(vec![
                                            ("any_name_truncated", JsonValue::Bool(false)),
                                            ("entries", JsonValue::Array(Vec::new())),
                                            ("full_sequence_sha256", JsonValue::Null),
                                            ("total_count", JsonValue::Number("0".into())),
                                            ("truncated", JsonValue::Bool(false)),
                                        ]),
                                    ),
                                    (
                                        "axioms",
                                        j_obj(vec![
                                            (
                                                "entries",
                                                JsonValue::Array(vec![imp_propext_entry()]),
                                            ),
                                            ("full_sequence_sha256", JsonValue::Null),
                                            ("total_count", JsonValue::Number("1".into())),
                                            ("truncated", JsonValue::Bool(false)),
                                        ]),
                                    ),
                                    ("has_custom_other", JsonValue::Bool(false)),
                                    ("has_impersonated_standard", JsonValue::Bool(true)),
                                    ("has_legacy_native", JsonValue::Bool(false)),
                                    ("has_native", JsonValue::Bool(false)),
                                    ("has_sorry_ax", JsonValue::Bool(false)),
                                    (
                                        "impersonated_standard_con_ron_names",
                                        JsonValue::Array(vec![j_bt("propext", false, 0)]),
                                    ),
                                    ("legacy_native_con_ron_names", JsonValue::Array(Vec::new())),
                                    ("sorry_direct_users", empty_bounded()),
                                    ("standard_axioms_used", JsonValue::Array(Vec::new())),
                                    ("target", j_bt("T1", false, 0)),
                                    (
                                        "target_name_sha256",
                                        JsonValue::String(sha256(b"T1").to_hex()),
                                    ),
                                ]),
                            ]),
                        ),
                    ]),
                ),
            ]),
        ),
    ]));
    assert_eq!(
        AnalysisFacts::from_worker_json_bytes(&raw_cross_std_imp)
            .unwrap_err()
            .kind(),
        FactsErrorKind::InconsistentFlags
    );

    // (9) Complete (untruncated) export_non_standard_axioms missing a target's non-standard
    //     entry (sorryAx, assumption, impersonated, legacy-native) while total_count=1 still
    //     satisfies `target_ns <= export_non_standard_axioms.total_count()`.
    for (label, spec) in [
        (
            "missing_sorry",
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
        ),
        (
            "missing_assumption",
            SyntheticTargetSpec {
                name: "T".into(),
                standard: Vec::new(),
                has_sorry: false,
                impersonated_std: Vec::new(),
                legacy_native: Vec::new(),
                native_assumptions: Vec::new(),
                custom_assumptions: vec!["ax_custom".into()],
                cmp: SyntheticCmpSpec::Match,
            },
        ),
        (
            "missing_impersonated",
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
        ),
        (
            "missing_legacy",
            SyntheticTargetSpec {
                name: "T".into(),
                standard: Vec::new(),
                has_sorry: false,
                impersonated_std: Vec::new(),
                legacy_native: vec!["Lean.trustCompiler".into()],
                native_assumptions: Vec::new(),
                custom_assumptions: Vec::new(),
                cmp: SyntheticCmpSpec::Match,
            },
        ),
    ] {
        let base_ok = build_worker_facts(&binding, None, &[spec], &[])
            .to_worker_json()
            .unwrap();
        let mut val = krino_check::json::parse_json(&base_ok, 64).unwrap();
        if let JsonValue::Object(ref mut root) = val
            && let Some(JsonValue::Object(state)) = root.get_mut("state")
            && let Some(JsonValue::Object(pa)) = state.get_mut("proof_analysis")
            && let Some(JsonValue::Object(ens)) = pa.get_mut("export_non_standard_axioms")
        {
            ens.insert(
                "entries".into(),
                JsonValue::Array(vec![j_obj(vec![
                    ("con_ron_name", j_bt("unrelated_ax", false, 0)),
                    ("display_name", j_bt("unrelated_ax", false, 0)),
                ])]),
            );
        }
        assert_eq!(
            AnalysisFacts::from_worker_json_bytes(&encode_raw(val))
                .unwrap_err()
                .kind(),
            FactsErrorKind::InconsistentFlags,
            "complete export inclusion must catch {label}"
        );
    }

    // (10) Truncated `(display_name, con_ron_name)` pair mismatch alone: both sides are
    //      validly truncated 512-char texts with exact suffix, matching across axioms,
    //      assumptions, and export_non_standard_axioms, differing only from each other.
    let trunc_a = format!("{}\u{2026}[10 more characters]", "a".repeat(512));
    let trunc_b = format!("{}\u{2026}[10 more characters]", "b".repeat(512));
    let trunc_dig = sha256(b"trunc-pair-dig").to_hex();
    let raw_trunc_pair = wrap_root(
        binding.statement_sha256(),
        j_obj(vec![
            (
                "export_non_standard_axioms",
                j_obj(vec![
                    (
                        "entries",
                        JsonValue::Array(vec![j_obj(vec![
                            ("con_ron_name", j_bt(&trunc_b, true, 10)),
                            ("display_name", j_bt(&trunc_a, true, 10)),
                        ])]),
                    ),
                    (
                        "full_sequence_sha256",
                        JsonValue::String(sha256(b"exp-seq").to_hex()),
                    ),
                    ("total_count", JsonValue::Number("1".into())),
                    ("truncated", JsonValue::Bool(true)),
                ]),
            ),
            ("kind", JsonValue::String("computed".into())),
            (
                "targets",
                JsonValue::Array(vec![j_obj(vec![
                    (
                        "assumptions",
                        j_obj(vec![
                            ("any_name_truncated", JsonValue::Bool(true)),
                            (
                                "entries",
                                JsonValue::Array(vec![j_obj(vec![
                                    ("canonical_digest", JsonValue::String(trunc_dig.clone())),
                                    ("con_ron_name", j_bt(&trunc_b, true, 10)),
                                    ("kind", JsonValue::String("custom".into())),
                                    ("name", j_bt(&trunc_a, true, 10)),
                                ])]),
                            ),
                            ("full_sequence_sha256", JsonValue::Null),
                            ("total_count", JsonValue::Number("1".into())),
                            ("truncated", JsonValue::Bool(false)),
                        ]),
                    ),
                    (
                        "axioms",
                        j_obj(vec![
                            (
                                "entries",
                                JsonValue::Array(vec![j_obj(vec![
                                    ("canonical_digest", JsonValue::String(trunc_dig)),
                                    (
                                        "class",
                                        j_obj(vec![
                                            ("impersonated_standard", JsonValue::Bool(false)),
                                            ("kind", JsonValue::String("other".into())),
                                            ("legacy_native", JsonValue::Bool(false)),
                                        ]),
                                    ),
                                    ("con_ron_name", j_bt(&trunc_b, true, 10)),
                                    ("name", j_bt(&trunc_a, true, 10)),
                                ])]),
                            ),
                            ("full_sequence_sha256", JsonValue::Null),
                            ("total_count", JsonValue::Number("1".into())),
                            ("truncated", JsonValue::Bool(false)),
                        ]),
                    ),
                    ("has_custom_other", JsonValue::Bool(true)),
                    ("has_impersonated_standard", JsonValue::Bool(false)),
                    ("has_legacy_native", JsonValue::Bool(false)),
                    ("has_native", JsonValue::Bool(false)),
                    ("has_sorry_ax", JsonValue::Bool(false)),
                    (
                        "impersonated_standard_con_ron_names",
                        JsonValue::Array(Vec::new()),
                    ),
                    ("legacy_native_con_ron_names", JsonValue::Array(Vec::new())),
                    ("sorry_direct_users", empty_bounded()),
                    ("standard_axioms_used", JsonValue::Array(Vec::new())),
                    ("target", j_bt("T", false, 0)),
                    (
                        "target_name_sha256",
                        JsonValue::String(sha256(b"T").to_hex()),
                    ),
                ])]),
            ),
        ]),
        match_cmp(),
    );
    assert_eq!(
        AnalysisFacts::from_worker_json_bytes(&raw_trunc_pair)
            .unwrap_err()
            .kind(),
        FactsErrorKind::InconsistentFlags
    );
}

#[test]
fn honest_real_export_round_trip_covers_truncation_keywords_root_num_and_quoted_legacy() {
    // Build a single honest export exercising EVERY tricky legitimate name & bound
    // simultaneously: >32 assumptions (35), >128 export non-standard axioms (135),
    // >512-char name, root-numeric 505-char name (display truncated, con_ron untruncated),
    // root-numeric 600-char name (both truncated), single reserved keyword `Prop`,
    // root numeric `[Num(42), Str("ax")]`, and single-segment quoted `«Lean.ofReduceBool»`
    // (NOT legacy native!).
    let mut lines: Vec<String> = Vec::new();
    let mut next_in = 1usize;
    let mut used_ax_ids: Vec<usize> = Vec::new();
    let mut push_name = |body: String| {
        let id = next_in;
        next_in += 1;
        lines.push(format!(r#"{{"in":{id},{body}}}"#));
        id
    };

    // 1. Reserved keyword single-segment axiom `Prop`
    let id_kw = push_name(r#""str":{"pre":0,"str":"Prop"}"#.to_string());
    used_ax_ids.push(id_kw);
    // 2. Root numeric `[Num(42), Str("ax")]`
    let id_num42 = push_name(r#""num":{"pre":0,"i":42}"#.to_string());
    let id_root_num = push_name(format!(r#""str":{{"pre":{id_num42},"str":"ax"}}"#));
    used_ax_ids.push(id_root_num);
    // 3. Single-segment quoted `Lean.ofReduceBool` (NOT legacy native!)
    let id_quoted_leg = push_name(r#""str":{"pre":0,"str":"Lean.ofReduceBool"}"#.to_string());
    used_ax_ids.push(id_quoted_leg);
    // 4. Plain >512-char axiom name (both display and con_ron truncated identically)
    let long_plain = "p".repeat(600);
    let id_long_plain = push_name(format!(r#""str":{{"pre":0,"str":"{long_plain}"}}"#));
    used_ax_ids.push(id_long_plain);
    // 5. Root-numeric 505-char name: display truncated (`[anonymous].7.qqq...`), con_ron NOT truncated (`7.qqq...`)!
    let id_num7 = push_name(r#""num":{"pre":0,"i":7}"#.to_string());
    let mid_505 = "q".repeat(505);
    let id_root_num_asym = push_name(format!(r#""str":{{"pre":{id_num7},"str":"{mid_505}"}}"#));
    used_ax_ids.push(id_root_num_asym);
    // 6. Root-numeric 600-char name: BOTH display and con_ron truncated with `[anonymous].` offset!
    let long_600 = "r".repeat(600);
    let id_root_num_both = push_name(format!(r#""str":{{"pre":{id_num7},"str":"{long_600}"}}"#));
    used_ax_ids.push(id_root_num_both);
    // 7. 30 more ordinary custom axioms so target has 36 (>32) assumptions
    for i in 0..30usize {
        let id = push_name(format!(r#""str":{{"pre":0,"str":"used_ax_{i:02}"}}"#));
        used_ax_ids.push(id);
    }
    // 8. 105 unused axioms so total export_non_standard_axioms = 141 (>128)
    let mut unused_ax_ids = Vec::new();
    for i in 0..105usize {
        let id = push_name(format!(r#""str":{{"pre":0,"str":"unused_ax_{i:03}"}}"#));
        unused_ax_ids.push(id);
    }
    let id_target = push_name(r#""str":{"pre":0,"str":"HonestT"}"#.to_string());

    // Expressions
    lines.push(r#"{"ie":0,"sort":0}"#.into());
    let mut next_ie = 1usize;
    let mut const_ies = Vec::new();
    for &ax_id in &used_ax_ids {
        lines.push(format!(
            r#"{{"ie":{next_ie},"const":{{"name":{ax_id},"us":[]}}}}"#
        ));
        const_ies.push(next_ie);
        next_ie += 1;
    }
    let mut acc_ie = const_ies[0];
    for &cie in &const_ies[1..] {
        lines.push(format!(
            r#"{{"ie":{next_ie},"app":{{"fn":{acc_ie},"arg":{cie}}}}}"#
        ));
        acc_ie = next_ie;
        next_ie += 1;
    }

    // Declarations
    for &ax_id in used_ax_ids.iter().chain(&unused_ax_ids) {
        lines.push(format!(
            r#"{{"axiom":{{"name":{ax_id},"levelParams":[],"type":0,"isUnsafe":false}}}}"#
        ));
    }
    lines.push(format!(
        r#"{{"thm":{{"name":{id_target},"levelParams":[],"type":0,"value":{acc_ie},"all":[{id_target}]}}}}"#
    ));

    let stmt = parse_export(
        &[
            r#"{"in":1,"str":{"pre":0,"str":"sorryAx"}}"#,
            r#"{"in":2,"str":{"pre":0,"str":"HonestT"}}"#,
            r#"{"ie":0,"sort":0}"#,
            r#"{"ie":1,"const":{"name":1,"us":[]}}"#,
            r#"{"axiom":{"name":1,"levelParams":[],"type":0,"isUnsafe":false}}"#,
            r#"{"thm":{"name":2,"levelParams":[],"type":0,"value":1,"all":[2]}}"#,
        ],
        &["HonestT"],
    );
    let refs: Vec<&str> = lines.iter().map(String::as_str).collect();
    let proof = parse_export(&refs, &["HonestT"]);
    let (manifest, seal_digest) = make_manifest(&proof, Some(&stmt), &["HonestT"]);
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

    // Must encode and decode cleanly with zero false-positive rejections!
    let json = facts.to_worker_json().unwrap();
    let decoded = AnalysisFacts::from_worker_json_bytes(json.as_bytes()).unwrap();
    assert_eq!(facts, decoded);
    assert_eq!(decoded.to_worker_json().unwrap(), json);

    let krino_check::facts::AnalysisRunState::Completed {
        proof_analysis:
            krino_check::facts::ProofAnalysisOutcome::Computed {
                targets,
                export_non_standard_axioms,
            },
        ..
    } = decoded.state()
    else {
        panic!("computed");
    };
    let tf = &targets[0];
    assert!(tf.has_custom_other());
    assert!(!tf.has_legacy_native());
    assert!(tf.assumptions().is_truncated());
    assert!(tf.assumptions().any_name_truncated());
    assert_eq!(tf.assumptions().total_count(), 36);
    assert!(export_non_standard_axioms.is_truncated());
    assert_eq!(export_non_standard_axioms.total_count(), 141);

    // Also test a small untruncated export containing ONLY the special-name axioms
    // (Prop, [Num(42), Str("ax")], «Lean.ofReduceBool», and asymmetric root-numeric 505-char)
    // so every single one appears inside the visible untruncated entries slice and passes strict decode!
    let small_lines = [
        r#"{"in":1,"str":{"pre":0,"str":"Prop"}}"#.to_string(),
        r#"{"in":2,"num":{"pre":0,"i":42}}"#.to_string(),
        r#"{"in":3,"str":{"pre":2,"str":"ax"}}"#.to_string(),
        r#"{"in":4,"str":{"pre":0,"str":"Lean.ofReduceBool"}}"#.to_string(),
        r#"{"in":5,"num":{"pre":0,"i":7}}"#.to_string(),
        format!(r#"{{"in":6,"str":{{"pre":5,"str":"{mid_505}"}}}}"#),
        r#"{"in":7,"str":{"pre":0,"str":"HonestT"}}"#.to_string(),
        r#"{"ie":0,"sort":0}"#.to_string(),
        r#"{"ie":1,"const":{"name":1,"us":[]}}"#.to_string(),
        r#"{"ie":2,"const":{"name":3,"us":[]}}"#.to_string(),
        r#"{"ie":3,"const":{"name":4,"us":[]}}"#.to_string(),
        r#"{"ie":4,"const":{"name":6,"us":[]}}"#.to_string(),
        r#"{"ie":5,"app":{"fn":1,"arg":2}}"#.to_string(),
        r#"{"ie":6,"app":{"fn":5,"arg":3}}"#.to_string(),
        r#"{"ie":7,"app":{"fn":6,"arg":4}}"#.to_string(),
        r#"{"axiom":{"name":1,"levelParams":[],"type":0,"isUnsafe":false}}"#.to_string(),
        r#"{"axiom":{"name":3,"levelParams":[],"type":0,"isUnsafe":false}}"#.to_string(),
        r#"{"axiom":{"name":4,"levelParams":[],"type":0,"isUnsafe":false}}"#.to_string(),
        r#"{"axiom":{"name":6,"levelParams":[],"type":0,"isUnsafe":false}}"#.to_string(),
        r#"{"thm":{"name":7,"levelParams":[],"type":0,"value":7,"all":[7]}}"#.to_string(),
    ];
    let small_refs: Vec<&str> = small_lines.iter().map(String::as_str).collect();
    let small_proof = parse_export(&small_refs, &["HonestT"]);
    let (sm, sd) = make_manifest(&small_proof, Some(&stmt), &["HonestT"]);
    let sa = analyze_export(&small_proof).unwrap();
    let sc = compare_exports(&small_proof, &stmt).unwrap();
    let sf = AnalysisFacts::from_in_process(
        &sm,
        sd,
        &small_proof,
        Ok(&sa),
        Ok(&sc),
        MemoryEnforcementStatus::EnforcedCgroupV2,
    )
    .unwrap();
    let sf_json = sf.to_worker_json().unwrap();
    let sf_dec = AnalysisFacts::from_worker_json_bytes(sf_json.as_bytes()).unwrap();
    assert_eq!(sf, sf_dec);
    let krino_check::facts::AnalysisRunState::Completed {
        proof_analysis: krino_check::facts::ProofAnalysisOutcome::Computed { targets: st, .. },
        ..
    } = sf_dec.state()
    else {
        panic!("computed");
    };
    assert!(!st[0].has_legacy_native());
    assert!(st[0].has_custom_other());
    assert!(st[0].assumptions().any_name_truncated());
    let names: Vec<(&str, &str)> = st[0]
        .assumptions()
        .entries()
        .iter()
        .map(|e| (e.name().as_str(), e.con_ron_name().as_str()))
        .collect();
    assert!(names.contains(&("\u{00AB}Prop\u{00BB}", "Prop")));
    assert!(names.contains(&("[anonymous].42.ax", "42.ax")));
    assert!(names.contains(&(
        "\u{00AB}Lean.ofReduceBool\u{00BB}",
        "\u{00AB}Lean.ofReduceBool\u{00BB}"
    )));
}

struct ScratchDir(PathBuf);
impl ScratchDir {
    fn new(tag: &str) -> Self {
        static CTR: AtomicU64 = AtomicU64::new(0);
        let n = CTR.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!("{tag}-{}-{n}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).expect("create scratch dir");
        Self(dir)
    }
}
impl Drop for ScratchDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

#[test]
fn handoff_two_step_snapshot_and_export_load_error_path_redaction() {
    let sentinel = "krino-secret-host-path-sentinel-98765";
    let root = ScratchDir::new(sentinel);
    let bundle_dir = root.0.join("bundle");
    let private_dir = root.0.join("private");
    fs::create_dir(&bundle_dir).unwrap();
    fs::create_dir(&private_dir).unwrap();

    let proof_bytes = build_export_bytes(&[
        r#"{"in":1,"str":{"pre":0,"str":"T"}}"#,
        r#"{"ie":0,"sort":0}"#,
        r#"{"thm":{"name":1,"levelParams":[],"type":0,"value":0,"all":[1]}}"#,
    ]);
    let stmt_bytes = build_export_bytes(&[
        r#"{"in":1,"str":{"pre":0,"str":"sorryAx"}}"#,
        r#"{"in":2,"str":{"pre":0,"str":"T"}}"#,
        r#"{"ie":0,"sort":0}"#,
        r#"{"ie":1,"const":{"name":1,"us":[]}}"#,
        r#"{"axiom":{"name":1,"levelParams":[],"type":0,"isUnsafe":false}}"#,
        r#"{"thm":{"name":2,"levelParams":[],"type":0,"value":1,"all":[2]}}"#,
    ]);
    let sealed = seal_export_bundle(&SealBundleRequest {
        output_dir: &bundle_dir,
        proof_filename: "proof.ndjson",
        proof_bytes: &proof_bytes,
        statement: Some(("statement.ndjson", &stmt_bytes)),
        targets: &["T"],
        rewrite_spans: None,
        source_sha256: sha256(b"theorem T : Prop := Prop\n"),
        exporter_sha256: sha256(b"exporter"),
        compile_job_id: 7,
        limits: ExportLimits::default(),
    })
    .unwrap();
    let handoff = open_for_check(
        &sealed.manifest_path,
        &bundle_dir,
        &private_dir,
        sealed.seal_digest,
        ExportLimits::default(),
    )
    .unwrap();

    // 1. Two-step ProofAnalysisSnapshot::from_handoff -> drop(proof_export) -> compare_handoff -> from_in_process_parts
    //    matches single-step AnalysisFacts::from_handoff byte-for-byte.
    let (proof_export, analysis) =
        analyze_handoff_proof(&handoff, ExportLimits::default()).unwrap();
    let snapshot = ProofAnalysisSnapshot::from_handoff(
        &handoff,
        &proof_export,
        ProofAnalysisInput::Computed(&analysis),
    )
    .unwrap();
    let single_cmp = compare_handoff(&handoff, ExportLimits::default()).unwrap();
    let via_single = AnalysisFacts::from_handoff(
        &handoff,
        &proof_export,
        Ok(&analysis),
        Ok(&single_cmp),
        MemoryEnforcementStatus::EnforcedCgroupV2,
    )
    .unwrap();
    drop(proof_export);
    let two_step_cmp = compare_handoff(&handoff, ExportLimits::default()).unwrap();
    let via_parts = AnalysisFacts::from_in_process_parts(
        snapshot,
        ComparisonInput::Computed(&two_step_cmp),
        MemoryEnforcementStatus::EnforcedCgroupV2,
    )
    .unwrap();
    assert_eq!(via_single, via_parts);

    // 2. Tamper private statement copy -> compare_handoff returns ExportLoad error whose
    //    raw message contains the sentinel host path, while AnalysisFacts JSON MUST NOT leak it!
    let stmt_path = handoff.statement_path().unwrap().to_path_buf();
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        fs::set_permissions(&stmt_path, fs::Permissions::from_mode(0o600)).unwrap();
    }
    let mut bad_stmt = stmt_bytes.clone();
    bad_stmt.push(b'\n');
    fs::write(&stmt_path, &bad_stmt).unwrap();
    let stmt_err = compare_handoff(&handoff, ExportLimits::default()).unwrap_err();
    assert!(
        stmt_err.message().contains(sentinel),
        "sanity check: raw ExportLoad error contains host path"
    );
    let (proof_export2, analysis2) =
        analyze_handoff_proof(&handoff, ExportLimits::default()).unwrap();
    let stmt_err_facts = AnalysisFacts::from_handoff(
        &handoff,
        &proof_export2,
        Ok(&analysis2),
        Err(&stmt_err),
        MemoryEnforcementStatus::EnforcedCgroupV2,
    )
    .unwrap();
    let stmt_err_json = stmt_err_facts.to_worker_json().unwrap();
    assert!(
        !stmt_err_json.contains(sentinel),
        "statement ExportLoad note leaked host path: {stmt_err_json}"
    );
    assert!(AnalysisFacts::from_worker_json_bytes(stmt_err_json.as_bytes()).is_ok());

    // 3. Tamper private proof copy -> analyze_handoff_proof returns ExportLoad error containing
    //    host path, while AnalysisFacts JSON MUST NOT leak it!
    let proof_path = handoff.proof_path().to_path_buf();
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        fs::set_permissions(&proof_path, fs::Permissions::from_mode(0o600)).unwrap();
    }
    let mut bad_proof = proof_bytes.clone();
    bad_proof.push(b'\n');
    fs::write(&proof_path, &bad_proof).unwrap();
    let proof_err = analyze_handoff_proof(&handoff, ExportLimits::default()).unwrap_err();
    assert!(
        proof_err.message().contains(sentinel),
        "sanity check: raw proof ExportLoad error contains host path"
    );
    let proof_err_facts = AnalysisFacts::from_handoff(
        &handoff,
        &proof_export2,
        Err(&proof_err),
        Err(&stmt_err),
        MemoryEnforcementStatus::EnforcedCgroupV2,
    )
    .unwrap();
    let proof_err_json = proof_err_facts.to_worker_json().unwrap();
    assert!(
        !proof_err_json.contains(sentinel),
        "proof ExportLoad note leaked host path: {proof_err_json}"
    );
    assert!(AnalysisFacts::from_worker_json_bytes(proof_err_json.as_bytes()).is_ok());
}

#[test]
fn holds_relative_to_contents_union_native_and_ordering_directed() {
    let default = default_resolved();
    let device_constructive = resolve_policy(
        Some(&named_spec(POLICY_STRICT_CONSTRUCTIVE)),
        Some(&named_spec(POLICY_DEVICE_DEFAULT)),
    )
    .unwrap();

    let assert_token = |tok: &krino_check::verdict::RelativeToken,
                        expected: &[(&str, &str, AssumptionKind, Digest)]| {
        let got: Vec<_> = tok
            .assumptions()
            .iter()
            .map(|a| {
                assert!(!a.name().is_truncated());
                assert!(!a.con_ron_name().is_truncated());
                (
                    a.name().as_str(),
                    a.con_ron_name().as_str(),
                    a.kind(),
                    a.canonical_digest(),
                )
            })
            .collect();
        assert_eq!(got.as_slice(), expected);
    };
    let assert_stored =
        |stored: &[krino_check::verdict::StoredRelativeAssumption],
         expected: &[(&str, &str, AssumptionKind, Digest)]| {
            let got: Vec<_> = stored
                .iter()
                .map(|a| {
                    assert!(!a.name_truncated);
                    (a.name.as_str(), a.kind, a.canonical_digest)
                })
                .collect();
            let exp: Vec<_> = expected
                .iter()
                .map(|&(name, _, kind, dig)| (name, kind, dig))
                .collect();
            assert_eq!(got, exp);
        };

    // 1. Native-only positive under `krino.default`: full assumption fields + `to_stored()`.
    let b1 = SealBinding::new(
        sha256(b"rel-nat-seal"),
        sha256(b"rel-nat-proof"),
        Some(sha256(b"rel-nat-stmt")),
        vec!["T".into()],
    )
    .unwrap();
    let nat_name = "T._native.native_decide.ax_1_1";
    let nat_dig = sha256(format!("nat:{nat_name}").as_bytes());
    let nat_facts = build_worker_facts(
        &b1,
        None,
        &[SyntheticTargetSpec {
            name: "T".into(),
            standard: Vec::new(),
            has_sorry: false,
            impersonated_std: Vec::new(),
            legacy_native: Vec::new(),
            native_assumptions: vec![nat_name.into()],
            custom_assumptions: Vec::new(),
            cmp: SyntheticCmpSpec::Match,
        }],
        &[],
    );
    let nat_dual = make_dual(
        b1.clone(),
        ExecutionPlatform::HostUnisolated,
        ConRonOutcome::Declined,
        ParanoidOutcome::Accepted,
        "con-ron: declined: non-standard axiom (T._native.native_decide.ax_1_1), apparently added by the `native_decide` tactic; con-leche does not support such axioms at the moment [at axiom T._native.native_decide.ax_1_1, fold position 68] (--verified) t=0.029s\n",
        false,
    );
    let EvaluationOutcome::Evaluated(ev_nat) =
        evaluate_acceptance(&default, &nat_dual, &nat_facts).unwrap()
    else {
        panic!("evaluated");
    };
    let expected_nat = [(nat_name, nat_name, AssumptionKind::Native, nat_dig)];
    let TargetAcceptance::HoldsRelativeTo(t_tok) = ev_nat.targets()[0].acceptance() else {
        panic!(
            "expected native HoldsRelativeTo, got {:?}",
            ev_nat.targets()[0].acceptance()
        );
    };
    assert_token(t_tok, &expected_nat);
    let OverallAcceptance::HoldsRelativeTo(o_tok) = ev_nat.overall() else {
        panic!("expected overall HoldsRelativeTo");
    };
    assert_token(o_tok, &expected_nat);
    let StoredTargetAcceptance::HoldsRelativeTo {
        assumptions: t_stored,
    } = ev_nat.targets()[0].acceptance().to_stored()
    else {
        panic!("stored target HoldsRelativeTo");
    };
    assert_stored(&t_stored, &expected_nat);
    let StoredOverallAcceptance::HoldsRelativeTo {
        assumptions: o_stored,
    } = ev_nat.overall().to_stored()
    else {
        panic!("stored overall HoldsRelativeTo");
    };
    assert_stored(&o_stored, &expected_nat);
    assert!(!ev_nat.checker_analyzer_discrepancy());

    // 2. Single target with BOTH custom and native assumptions; `con-ron` names ONLY one
    //    (tested for both citations) -> BOTH assumptions must be listed with full fields.
    let cus_name = "ax_custom";
    let cus_dig = sha256(format!("cus:{cus_name}").as_bytes());
    let both_facts = build_worker_facts(
        &b1,
        None,
        &[SyntheticTargetSpec {
            name: "T".into(),
            standard: Vec::new(),
            has_sorry: false,
            impersonated_std: Vec::new(),
            legacy_native: Vec::new(),
            native_assumptions: vec![nat_name.into()],
            custom_assumptions: vec![cus_name.into()],
            cmp: SyntheticCmpSpec::Match,
        }],
        &[],
    );
    // ASCII order: 'T' < 'a', so `T._native...` sorts before `ax_custom`.
    let expected_both = [
        (nat_name, nat_name, AssumptionKind::Native, nat_dig),
        (cus_name, cus_name, AssumptionKind::Custom, cus_dig),
    ];
    for stderr in [
        "con-ron: declined: non-standard axiom (ax_custom); con-leche does not support such axioms at the moment [at axiom ax_custom, fold position 11] (--verified) t=0.022s\n",
        "con-ron: declined: non-standard axiom (T._native.native_decide.ax_1_1), apparently added by the `native_decide` tactic; con-leche does not support such axioms at the moment [at axiom T._native.native_decide.ax_1_1, fold position 68] (--verified) t=0.029s\n",
    ] {
        let dual_both = make_dual(
            b1.clone(),
            ExecutionPlatform::HostUnisolated,
            ConRonOutcome::Declined,
            ParanoidOutcome::Accepted,
            stderr,
            false,
        );
        let EvaluationOutcome::Evaluated(ev_both) =
            evaluate_acceptance(&default, &dual_both, &both_facts).unwrap()
        else {
            panic!("evaluated");
        };
        let TargetAcceptance::HoldsRelativeTo(t_tok) = ev_both.targets()[0].acceptance() else {
            panic!("expected target HoldsRelativeTo");
        };
        assert_token(t_tok, &expected_both);
        let OverallAcceptance::HoldsRelativeTo(o_tok) = ev_both.overall() else {
            panic!("expected overall HoldsRelativeTo");
        };
        assert_token(o_tok, &expected_both);
        let StoredTargetAcceptance::HoldsRelativeTo {
            assumptions: t_stored,
        } = ev_both.targets()[0].acceptance().to_stored()
        else {
            panic!("stored target");
        };
        assert_stored(&t_stored, &expected_both);
        let StoredOverallAcceptance::HoldsRelativeTo {
            assumptions: o_stored,
        } = ev_both.overall().to_stored()
        else {
            panic!("stored overall");
        };
        assert_stored(&o_stored, &expected_both);
    }

    // 3. Dual-target deduplicated sorted union in OverallAcceptance::HoldsRelativeTo:
    //    (a) T1=[ax_1], T2=[ax_1, ax_2], con-ron names ax_1 -> overall=[ax_1, ax_2]
    //    (b) T1=[ax_custom, ax_b], T2=[ax_custom, ax_c], con-ron names ax_custom -> overall=[ax_b, ax_c, ax_custom]
    let b2 = SealBinding::new(
        sha256(b"rel-union-seal"),
        sha256(b"rel-union-proof"),
        Some(sha256(b"rel-union-stmt")),
        vec!["T1".into(), "T2".into()],
    )
    .unwrap();
    let d_ax1 = sha256(b"cus:ax_1");
    let d_ax2 = sha256(b"cus:ax_2");
    let union1_facts = build_worker_facts(
        &b2,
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
                custom_assumptions: vec!["ax_1".into(), "ax_2".into()],
                cmp: SyntheticCmpSpec::Match,
            },
        ],
        &[],
    );
    let union1_dual = make_dual(
        b2.clone(),
        ExecutionPlatform::HostUnisolated,
        ConRonOutcome::Declined,
        ParanoidOutcome::Accepted,
        "con-ron: declined: non-standard axiom (ax_1); con-leche does not support such axioms at the moment [at axiom ax_1, fold position 4] (--verified) t=0.011s\n",
        false,
    );
    let EvaluationOutcome::Evaluated(ev_u1) =
        evaluate_acceptance(&default, &union1_dual, &union1_facts).unwrap()
    else {
        panic!("evaluated");
    };
    let exp_u1_t1 = [("ax_1", "ax_1", AssumptionKind::Custom, d_ax1)];
    let exp_u1_all = [
        ("ax_1", "ax_1", AssumptionKind::Custom, d_ax1),
        ("ax_2", "ax_2", AssumptionKind::Custom, d_ax2),
    ];
    let TargetAcceptance::HoldsRelativeTo(u1_t1) = ev_u1.targets()[0].acceptance() else {
        panic!("T1 HoldsRelativeTo");
    };
    let TargetAcceptance::HoldsRelativeTo(u1_t2) = ev_u1.targets()[1].acceptance() else {
        panic!("T2 HoldsRelativeTo");
    };
    let OverallAcceptance::HoldsRelativeTo(u1_all) = ev_u1.overall() else {
        panic!("overall HoldsRelativeTo");
    };
    assert_token(u1_t1, &exp_u1_t1);
    assert_token(u1_t2, &exp_u1_all);
    assert_token(u1_all, &exp_u1_all);
    let StoredOverallAcceptance::HoldsRelativeTo {
        assumptions: u1_stored,
    } = ev_u1.overall().to_stored()
    else {
        panic!("stored overall");
    };
    assert_stored(&u1_stored, &exp_u1_all);

    // Second union case where neither target alone has the full union (catches keeping only
    // first target OR only last target!).
    let d_axb = sha256(b"cus:ax_b");
    let d_axc = sha256(b"cus:ax_c");
    let union2_facts = build_worker_facts(
        &b2,
        None,
        &[
            SyntheticTargetSpec {
                name: "T1".into(),
                standard: Vec::new(),
                has_sorry: false,
                impersonated_std: Vec::new(),
                legacy_native: Vec::new(),
                native_assumptions: Vec::new(),
                custom_assumptions: vec!["ax_custom".into(), "ax_b".into()],
                cmp: SyntheticCmpSpec::Match,
            },
            SyntheticTargetSpec {
                name: "T2".into(),
                standard: Vec::new(),
                has_sorry: false,
                impersonated_std: Vec::new(),
                legacy_native: Vec::new(),
                native_assumptions: Vec::new(),
                custom_assumptions: vec!["ax_custom".into(), "ax_c".into()],
                cmp: SyntheticCmpSpec::Match,
            },
        ],
        &[],
    );
    let union2_dual = make_dual(
        b2.clone(),
        ExecutionPlatform::HostUnisolated,
        ConRonOutcome::Declined,
        ParanoidOutcome::Accepted,
        "con-ron: declined: non-standard axiom (ax_custom); con-leche does not support such axioms at the moment [at axiom ax_custom, fold position 4] (--verified) t=0.011s\n",
        false,
    );
    let EvaluationOutcome::Evaluated(ev_u2) =
        evaluate_acceptance(&default, &union2_dual, &union2_facts).unwrap()
    else {
        panic!("evaluated");
    };
    let exp_u2_t1 = [
        ("ax_b", "ax_b", AssumptionKind::Custom, d_axb),
        ("ax_custom", "ax_custom", AssumptionKind::Custom, cus_dig),
    ];
    let exp_u2_t2 = [
        ("ax_c", "ax_c", AssumptionKind::Custom, d_axc),
        ("ax_custom", "ax_custom", AssumptionKind::Custom, cus_dig),
    ];
    let exp_u2_all = [
        ("ax_b", "ax_b", AssumptionKind::Custom, d_axb),
        ("ax_c", "ax_c", AssumptionKind::Custom, d_axc),
        ("ax_custom", "ax_custom", AssumptionKind::Custom, cus_dig),
    ];
    let TargetAcceptance::HoldsRelativeTo(u2_t1) = ev_u2.targets()[0].acceptance() else {
        panic!("T1 HoldsRelativeTo");
    };
    let TargetAcceptance::HoldsRelativeTo(u2_t2) = ev_u2.targets()[1].acceptance() else {
        panic!("T2 HoldsRelativeTo");
    };
    let OverallAcceptance::HoldsRelativeTo(u2_all) = ev_u2.overall() else {
        panic!("overall HoldsRelativeTo");
    };
    assert_token(u2_t1, &exp_u2_t1);
    assert_token(u2_t2, &exp_u2_t2);
    assert_token(u2_all, &exp_u2_all);
    let StoredOverallAcceptance::HoldsRelativeTo {
        assumptions: u2_stored,
    } = ev_u2.overall().to_stored()
    else {
        panic!("stored overall");
    };
    assert_stored(&u2_stored, &exp_u2_all);

    // 4. Dual-target `StandardAxiomShapeMismatch` case (c): T1 clean, T2 uses impersonated
    //    `propext` -> T1 gets [ExportDeclinedByOtherDeclaration], T2 gets [ImpersonatedStandardAxiom],
    //    discrepancy=false on both targets and overall.
    let shape_c_facts = build_worker_facts(
        &b2,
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
                impersonated_std: vec!["propext".into()],
                legacy_native: Vec::new(),
                native_assumptions: Vec::new(),
                custom_assumptions: Vec::new(),
                cmp: SyntheticCmpSpec::Match,
            },
        ],
        &[],
    );
    let shape_c_dual = make_dual(
        b2,
        ExecutionPlatform::HostUnisolated,
        ConRonOutcome::Declined,
        ParanoidOutcome::Accepted,
        "con-ron: declined: standard axiom shape mismatch [at axiom propext, fold position 11] (--verified) t=0.022s\n",
        false,
    );
    let EvaluationOutcome::Evaluated(ev_sc) =
        evaluate_acceptance(&default, &shape_c_dual, &shape_c_facts).unwrap()
    else {
        panic!("evaluated");
    };
    assert_eq!(
        ev_sc.targets()[0].acceptance(),
        &TargetAcceptance::NotMet {
            reasons: vec![NotMetReason::ExportDeclinedByOtherDeclaration]
        }
    );
    assert_eq!(
        ev_sc.targets()[1].acceptance(),
        &TargetAcceptance::NotMet {
            reasons: vec![NotMetReason::ImpersonatedStandardAxiom]
        }
    );
    assert!(!ev_sc.targets()[0].checker_analyzer_discrepancy());
    assert!(!ev_sc.targets()[1].checker_analyzer_discrepancy());
    assert!(!ev_sc.checker_analyzer_discrepancy());

    // 5. Directed 5-reason Block A coexistence verifying exact total order:
    //    PlatformNotSatisfied < SorryAxPresent < ImpersonatedStandardAxiom
    //    < LegacyNativeAxiom < DisallowedStandardAxiom(ClassicalChoice).
    let five_facts = build_worker_facts(
        &b1,
        None,
        &[SyntheticTargetSpec {
            name: "T".into(),
            standard: vec![StandardAxiomKind::ClassicalChoice],
            has_sorry: true,
            impersonated_std: vec!["propext".into()],
            legacy_native: vec!["Lean.trustCompiler".into()],
            native_assumptions: Vec::new(),
            custom_assumptions: Vec::new(),
            cmp: SyntheticCmpSpec::Match,
        }],
        &[],
    );
    let five_dual = make_dual(
        b1,
        ExecutionPlatform::HostUnisolated,
        ConRonOutcome::Accepted,
        ParanoidOutcome::Accepted,
        "",
        false,
    );
    let EvaluationOutcome::Evaluated(ev_five) =
        evaluate_acceptance(&device_constructive, &five_dual, &five_facts).unwrap()
    else {
        panic!("evaluated");
    };
    assert_eq!(
        ev_five.targets()[0].acceptance(),
        &TargetAcceptance::NotMet {
            reasons: vec![
                NotMetReason::PlatformNotSatisfied,
                NotMetReason::SorryAxPresent,
                NotMetReason::ImpersonatedStandardAxiom,
                NotMetReason::LegacyNativeAxiom,
                NotMetReason::DisallowedStandardAxiom(StandardAxiomKind::ClassicalChoice),
            ]
        }
    );
}
