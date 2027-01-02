//! Acceptance policy v0: data model, seven named policies, strict `Named` vs.
//! `Inline` input separation, partial order and lattice infimum (`meet`),
//! three-layer policy resolution, and canonical JCS policy digesting.
//!
//! Canonical policy digests hash strictly the nine semantic fields of
//! [`AcceptancePolicy`] via [`crate::jcs::canonicalize_value`] and exclude
//! composition provenance (`composed_from`), so distinct layer combinations
//! yielding identical effective requirements produce the exact same digest.

use std::collections::BTreeSet;
use std::error::Error;
use std::fmt;

use crate::analyze::StandardAxiomKind;
use crate::checker::CheckerKind;
use crate::facts::ExecutionPlatform;
use crate::jcs;
use crate::json::JsonValue;
use crate::sha256::{self, Digest};

/// Policy schema version supported by this implementation.
pub const POLICY_VERSION: u32 = 0;
/// Maximum byte/character length for inline acceptance policy names.
pub const MAX_POLICY_NAME_LEN: usize = 64;
/// Synthetic policy name assigned when `meet_policies` produces requirements
/// strictly stricter than both inputs.
pub const COMPOSED_POLICY_NAME: &str = "krino.composed";
/// Reserved name prefix exclusively for built-in and composed krino policies.
pub const RESERVED_POLICY_PREFIX: &str = "krino.";

pub const POLICY_DEFAULT: &str = "krino.default";
pub const POLICY_CONSTRUCTIVE: &str = "krino.constructive";
pub const POLICY_AXIOM_FREE: &str = "krino.axiom-free";
pub const POLICY_RESTRICTED_NO_RELATIVE: &str = "krino.restricted-no-relative";
pub const POLICY_STRICT_CONSTRUCTIVE: &str = "krino.strict-constructive";
pub const POLICY_STRICT_AXIOM_FREE: &str = "krino.strict-axiom-free";
pub const POLICY_DEVICE_DEFAULT: &str = "krino.device-default";

/// All seven built-in named acceptance policies for version `0`.
pub const ALL_NAMED_POLICIES: [&str; 7] = [
    POLICY_DEFAULT,
    POLICY_CONSTRUCTIVE,
    POLICY_AXIOM_FREE,
    POLICY_RESTRICTED_NO_RELATIVE,
    POLICY_STRICT_CONSTRUCTIVE,
    POLICY_STRICT_AXIOM_FREE,
    POLICY_DEVICE_DEFAULT,
];

define_str_enum!(
    "Minimum execution isolation platform (`Host < Device`).",
    PolicyPlatform,
    ALL_POLICY_PLATFORMS,
    2,
    {
        Host => "host",
        Device => "device",
    }
);

impl PolicyPlatform {
    /// Returns `true` iff `execution_platform` meets or exceeds this minimum
    /// isolation requirement.
    pub const fn satisfied_by(self, execution_platform: ExecutionPlatform) -> bool {
        match (self, execution_platform) {
            (Self::Host, ExecutionPlatform::HostUnisolated)
            | (Self::Host, ExecutionPlatform::DeviceIsolated)
            | (Self::Device, ExecutionPlatform::DeviceIsolated) => true,
            (Self::Device, ExecutionPlatform::HostUnisolated) => false,
        }
    }
}

/// Pure semantic representation of an acceptance policy v0 (9 canonical fields;
/// excludes composition provenance from JCS hashing).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct AcceptancePolicy {
    pub name: String,
    pub version: u32,
    pub allowed_axioms: BTreeSet<StandardAxiomKind>,
    pub require_checkers: BTreeSet<CheckerKind>,
    pub forbid_admitted: bool,
    pub forbid_native: bool,
    pub require_statement_match: bool,
    pub admit_relative: bool,
    pub require_platform: PolicyPlatform,
}

impl AcceptancePolicy {
    /// Returns the built-in `krino.default` v0 acceptance policy.
    pub fn default_policy() -> Self {
        lookup_named_policy(POLICY_DEFAULT, POLICY_VERSION).expect("built-in default policy")
    }

    /// Returns `true` iff `self` and `other` impose identical requirements on
    /// all seven semantic enforcement fields (ignoring `name` and `version`).
    pub fn requirements_eq(&self, other: &Self) -> bool {
        self.allowed_axioms == other.allowed_axioms
            && self.require_checkers == other.require_checkers
            && self.forbid_admitted == other.forbid_admitted
            && self.forbid_native == other.forbid_native
            && self.require_statement_match == other.require_statement_match
            && self.admit_relative == other.admit_relative
            && self.require_platform == other.require_platform
    }

    /// Converts the nine semantic fields into a canonical [`JsonValue`] object.
    pub fn to_jcs_value(&self) -> JsonValue {
        let mut axioms: Vec<&str> = self
            .allowed_axioms
            .iter()
            .copied()
            .map(StandardAxiomKind::as_str)
            .collect();
        let mut checkers: Vec<&str> = self
            .require_checkers
            .iter()
            .copied()
            .map(CheckerKind::binary_name)
            .collect();
        axioms.sort_unstable();
        checkers.sort_unstable();
        let jstr = |value: &str| JsonValue::String(value.to_string());
        let jarr = |items: Vec<&str>| JsonValue::Array(items.into_iter().map(jstr).collect());
        jmap!(
            "admit_relative" => JsonValue::Bool(self.admit_relative),
            "allowed_axioms" => jarr(axioms),
            "forbid_admitted" => JsonValue::Bool(self.forbid_admitted),
            "forbid_native" => JsonValue::Bool(self.forbid_native),
            "name" => jstr(&self.name),
            "require_checkers" => jarr(checkers),
            "require_platform" => jstr(self.require_platform.as_str()),
            "require_statement_match" => JsonValue::Bool(self.require_statement_match),
            "version" => JsonValue::Number(self.version.to_string()),
        )
    }

    /// Serializes the nine semantic fields into compact canonical JCS JSON.
    pub fn to_canonical_json(&self) -> String {
        jcs::canonicalize_value(&self.to_jcs_value())
            .expect("AcceptancePolicy JCS fields are ASCII keys and safe integers")
    }

    /// Computes the SHA-256 digest of [`Self::to_canonical_json`].
    pub fn digest(&self) -> Digest {
        sha256::sha256(self.to_canonical_json().as_bytes())
    }
}

/// Error returned when looking up, validating, or resolving an acceptance policy.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PolicyError {
    UnknownPolicy {
        name: String,
    },
    UnknownVersion {
        name: String,
        version: u32,
    },
    DigestMismatch {
        name: String,
        expected: Digest,
        actual: Digest,
    },
    InvalidName {
        name: String,
    },
    ReservedNamePrefix {
        name: String,
    },
    LoosensDefault {
        name: String,
        fields: Vec<&'static str>,
    },
}

impl fmt::Display for PolicyError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::UnknownPolicy { name } => write!(f, "unknown named policy {name:?}"),
            Self::UnknownVersion { name, version } => {
                write!(f, "unsupported policy version {version} for {name:?}")
            }
            Self::DigestMismatch {
                name,
                expected,
                actual,
            } => write!(
                f,
                "policy digest mismatch for {name:?}: expected {expected}, got {actual}"
            ),
            Self::InvalidName { name } => write!(f, "invalid inline policy name {name:?}"),
            Self::ReservedNamePrefix { name } => {
                write!(
                    f,
                    "inline policy name {name:?} uses reserved prefix {RESERVED_POLICY_PREFIX:?}"
                )
            }
            Self::LoosensDefault { name, fields } => write!(
                f,
                "inline policy {name:?} loosens krino.default on fields: {}",
                fields.join(", ")
            ),
        }
    }
}

impl Error for PolicyError {}

/// Looks up one of the seven built-in named acceptance policies for version `0`.
pub fn lookup_named_policy(name: &str, version: u32) -> Result<AcceptancePolicy, PolicyError> {
    use {PolicyPlatform as P, StandardAxiomKind as S};
    const ALL_STD: &[S] = &[S::Propext, S::ClassicalChoice, S::QuotSound];
    const CONSTRUCTIVE_STD: &[S] = &[S::Propext, S::QuotSound];
    let (axioms, admit_relative, require_platform) = match name {
        POLICY_DEFAULT => (ALL_STD, true, P::Host),
        POLICY_CONSTRUCTIVE => (CONSTRUCTIVE_STD, true, P::Host),
        POLICY_AXIOM_FREE => (&[][..], true, P::Host),
        POLICY_RESTRICTED_NO_RELATIVE => (ALL_STD, false, P::Host),
        POLICY_STRICT_CONSTRUCTIVE => (CONSTRUCTIVE_STD, false, P::Host),
        POLICY_STRICT_AXIOM_FREE => (&[][..], false, P::Host),
        POLICY_DEVICE_DEFAULT => (ALL_STD, true, P::Device),
        _ => {
            return Err(PolicyError::UnknownPolicy {
                name: name.to_string(),
            });
        }
    };
    if version != POLICY_VERSION {
        return Err(PolicyError::UnknownVersion {
            name: name.to_string(),
            version,
        });
    }
    Ok(AcceptancePolicy {
        name: name.to_string(),
        version: POLICY_VERSION,
        allowed_axioms: axioms.iter().copied().collect(),
        require_checkers: CheckerKind::ALL.into_iter().collect(),
        forbid_admitted: true,
        forbid_native: true,
        require_statement_match: true,
        admit_relative,
        require_platform,
    })
}

/// Returns `true` iff policy `a` is stricter than or equal to policy `b` on
/// every semantic requirement field (`a <= b` in the policy partial order).
pub fn stricter_or_equal(a: &AcceptancePolicy, b: &AcceptancePolicy) -> bool {
    a.allowed_axioms.is_subset(&b.allowed_axioms)
        && a.require_checkers.is_superset(&b.require_checkers)
        && a.forbid_admitted >= b.forbid_admitted
        && a.forbid_native >= b.forbid_native
        && a.require_statement_match >= b.require_statement_match
        && a.admit_relative <= b.admit_relative
        && a.require_platform >= b.require_platform
}

/// Computes the lattice infimum (`meet`) of policies `a` and `b`.
///
/// The resulting policy and its canonical digest are strictly commutative,
/// associative, and idempotent.
pub fn meet_policies(a: &AcceptancePolicy, b: &AcceptancePolicy) -> AcceptancePolicy {
    fn name_priority(name: &str) -> (u8, &str) {
        let tier = if name == COMPOSED_POLICY_NAME {
            2
        } else if name.starts_with(RESERVED_POLICY_PREFIX) {
            0
        } else {
            1
        };
        (tier, name)
    }

    let mut result = AcceptancePolicy {
        name: COMPOSED_POLICY_NAME.to_string(),
        version: POLICY_VERSION,
        allowed_axioms: a
            .allowed_axioms
            .intersection(&b.allowed_axioms)
            .copied()
            .collect(),
        require_checkers: a
            .require_checkers
            .union(&b.require_checkers)
            .copied()
            .collect(),
        forbid_admitted: a.forbid_admitted || b.forbid_admitted,
        forbid_native: a.forbid_native || b.forbid_native,
        require_statement_match: a.require_statement_match || b.require_statement_match,
        admit_relative: a.admit_relative && b.admit_relative,
        require_platform: a.require_platform.max(b.require_platform),
    };
    result.name = match (result.requirements_eq(a), result.requirements_eq(b)) {
        (true, true) if name_priority(&a.name) <= name_priority(&b.name) => a.name.clone(),
        (true, true) | (false, true) => b.name.clone(),
        (true, false) => a.name.clone(),
        (false, false) => COMPOSED_POLICY_NAME.to_string(),
    };
    result
}

/// Inline caller-defined policy input validated strictly against `krino.default`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct InlinePolicyInput {
    pub name: String,
    pub version: u32,
    pub allowed_axioms: Vec<String>,
    pub require_checkers: BTreeSet<CheckerKind>,
    pub forbid_admitted: bool,
    pub forbid_native: bool,
    pub require_statement_match: bool,
    pub admit_relative: bool,
    pub require_platform: PolicyPlatform,
}

/// Strictly separated policy input forms: either a reference to a built-in
/// named policy or an inline policy definition.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PolicySpec {
    Named {
        name: String,
        version: u32,
        expected_digest: Option<Digest>,
    },
    Inline(InlinePolicyInput),
}

define_unit_enum!(
    "Configuration layer contributing a policy to three-layer resolution.",
    PolicyLayer {
        Default => "default",
        Document => "document",
        Restricted => "restricted",
    }
);

define_unit_enum!(
    "Input form used to specify a policy at a layer.",
    PolicyInputKind {
        Named => "named",
        Inline => "inline",
    }
);

/// Provenance reference recording one contributing policy layer.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PolicySourceRef {
    pub layer: PolicyLayer,
    pub input_kind: PolicyInputKind,
    pub name: String,
    pub version: u32,
    pub digest: Digest,
}

/// Diagnostic record retained when a document-layer inline policy attempted to
/// loosen `krino.default` and was rejected in favor of `meet(default, restricted)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RejectedDocumentPolicy {
    pub input_kind: PolicyInputKind,
    pub name: String,
    pub loosened_fields: Vec<&'static str>,
}

/// Opaque, validated effective acceptance policy produced exclusively by
/// [`resolve_policy`].
///
/// All fields are private so callers cannot forge a [`ResolvedPolicy`] that
/// loosens `krino.default` or carries a mismatched digest.
///
/// ```compile_fail,E0451
/// use krino_check::policy::{AcceptancePolicy, ResolvedPolicy};
///
/// let default = AcceptancePolicy::default_policy();
/// let _forged = ResolvedPolicy {
///     effective: default.clone(),
///     digest: default.digest(),
///     composed_from: Vec::new(),
///     rejected_document_policy: None,
/// };
/// ```
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ResolvedPolicy {
    effective: AcceptancePolicy,
    digest: Digest,
    composed_from: Vec<PolicySourceRef>,
    rejected_document_policy: Option<RejectedDocumentPolicy>,
}

impl ResolvedPolicy {
    /// Returns the effective acceptance policy after three-layer composition.
    pub fn effective(&self) -> &AcceptancePolicy {
        &self.effective
    }

    /// Returns the canonical JCS SHA-256 digest of [`Self::effective`].
    pub const fn digest(&self) -> Digest {
        self.digest
    }

    /// Returns the contributing policy layers in deterministic order.
    pub fn composed_from(&self) -> &[PolicySourceRef] {
        &self.composed_from
    }

    /// Returns details of a document-layer inline policy that was rejected for
    /// attempting to loosen `krino.default`, if any.
    pub fn rejected_document_policy(&self) -> Option<&RejectedDocumentPolicy> {
        self.rejected_document_policy.as_ref()
    }
}

/// Returns `true` iff `name` is 1..=64 ASCII characters in `[a-z0-9._-]`.
fn is_valid_inline_policy_name(name: &str) -> bool {
    !name.is_empty()
        && name.len() <= MAX_POLICY_NAME_LEN
        && name.bytes().all(|b| {
            b.is_ascii_lowercase() || b.is_ascii_digit() || matches!(b, b'.' | b'_' | b'-')
        })
}

fn validate_spec(
    spec: &PolicySpec,
    default: &AcceptancePolicy,
) -> Result<(AcceptancePolicy, PolicyInputKind), PolicyError> {
    let input = match spec {
        PolicySpec::Named {
            name,
            version,
            expected_digest,
        } => {
            let policy = lookup_named_policy(name, *version)?;
            if let Some(expected) = *expected_digest {
                let actual = policy.digest();
                if actual != expected {
                    return Err(PolicyError::DigestMismatch {
                        name: name.clone(),
                        expected,
                        actual,
                    });
                }
            }
            return Ok((policy, PolicyInputKind::Named));
        }
        PolicySpec::Inline(input) => input,
    };

    let name = input.name.clone();
    if !is_valid_inline_policy_name(&name) {
        return Err(PolicyError::InvalidName { name });
    }
    if name.starts_with(RESERVED_POLICY_PREFIX) {
        return Err(PolicyError::ReservedNamePrefix { name });
    }
    if input.version != POLICY_VERSION {
        return Err(PolicyError::UnknownVersion {
            name,
            version: input.version,
        });
    }

    let mut allowed_axioms = BTreeSet::new();
    let mut has_unknown_axiom = false;
    for axiom_name in &input.allowed_axioms {
        if let Some(kind) = StandardAxiomKind::from_str_name(axiom_name) {
            allowed_axioms.insert(kind);
        } else {
            has_unknown_axiom = true;
        }
    }
    let missing_checker = !input
        .require_checkers
        .is_superset(&default.require_checkers);
    let checks = [
        (has_unknown_axiom, "allowed_axioms"),
        (missing_checker, "require_checkers"),
        (!input.forbid_admitted, "forbid_admitted"),
        (!input.forbid_native, "forbid_native"),
        (!input.require_statement_match, "require_statement_match"),
    ];
    let loosened_fields: Vec<&'static str> = checks
        .into_iter()
        .filter_map(|(loosened, field)| loosened.then_some(field))
        .collect();
    if !loosened_fields.is_empty() {
        return Err(PolicyError::LoosensDefault {
            name,
            fields: loosened_fields,
        });
    }

    let policy = AcceptancePolicy {
        name,
        version: POLICY_VERSION,
        allowed_axioms,
        require_checkers: input.require_checkers.clone(),
        forbid_admitted: input.forbid_admitted,
        forbid_native: input.forbid_native,
        require_statement_match: input.require_statement_match,
        admit_relative: input.admit_relative,
        require_platform: input.require_platform,
    };
    Ok((policy, PolicyInputKind::Inline))
}

/// Resolves the three-layer acceptance policy (`default`, optional `document`,
/// optional `restricted`).
pub fn resolve_policy(
    document: Option<&PolicySpec>,
    restricted: Option<&PolicySpec>,
) -> Result<ResolvedPolicy, PolicyError> {
    let default = AcceptancePolicy::default_policy();
    let validated_restricted = restricted
        .map(|spec| validate_spec(spec, &default))
        .transpose()?;

    let mut rejected_document_policy = None;
    let validated_document = match document {
        None => None,
        Some(spec) => match validate_spec(spec, &default) {
            Ok(valid) => Some(valid),
            Err(PolicyError::LoosensDefault { name, fields })
                if matches!(spec, PolicySpec::Inline(_)) =>
            {
                rejected_document_policy = Some(RejectedDocumentPolicy {
                    input_kind: PolicyInputKind::Inline,
                    name,
                    loosened_fields: fields,
                });
                None
            }
            Err(err) => return Err(err),
        },
    };

    let make_ref = |layer, input_kind, policy: &AcceptancePolicy| PolicySourceRef {
        layer,
        input_kind,
        name: policy.name.clone(),
        version: policy.version,
        digest: policy.digest(),
    };
    let mut composed_from = vec![make_ref(
        PolicyLayer::Default,
        PolicyInputKind::Named,
        &default,
    )];
    let mut effective = default;
    for (layer, item) in [
        (PolicyLayer::Document, validated_document),
        (PolicyLayer::Restricted, validated_restricted),
    ] {
        if let Some((policy, input_kind)) = item {
            composed_from.push(make_ref(layer, input_kind, &policy));
            effective = meet_policies(&effective, &policy);
        }
    }
    let digest = effective.digest();
    Ok(ResolvedPolicy {
        effective,
        digest,
        composed_from,
        rejected_document_policy,
    })
}
