//! Cross-process checking and analysis fact types, pre-truncation flags, hard
//! caps, and strict canonical JCS serialization (`krino.analysis-worker-result/0`).

use std::collections::{BTreeSet, HashSet};

use crate::analyze::{
    AnalysisError, AnalysisErrorKind, AxiomClass, ExportAnalysis, StandardAxiomKind,
    TargetAxiomAnalysis, expected_standard_axiom_digest, has_native_segment,
    is_legacy_native_axiom_name, match_standard_axiom_name,
};
use crate::checker::{CheckerKind, ConRonOutcome, ParanoidOutcome, SynthesisResult};
use crate::compare::{CompareError, CompareErrorKind, ExportComparison};
use crate::export::{NameComponent, ParsedExport, is_valid_target_name};
use crate::jcs::{self, JCS_MAX_SAFE_INT};
use crate::json::{JsonObj, JsonValue, is_nat_decimal};
use crate::render::{
    BoundedText, MAX_RENDERED_NAME_CHARS, MAX_RENDERED_PROPOSITION_CHARS, OwnedNameComponent,
    is_display_unsafe_char, parse_rendered_display_name, render_name_bounded,
    render_name_components_bounded, render_name_con_ron_bounded,
    render_name_con_ron_components_bounded, truncate_diagnostic_text,
};
use crate::seal::{CheckedHandoff, SealError, SealErrorKind, SealManifest};
use crate::sha256::{Digest, Sha256, sha256};

pub const ANALYSIS_WORKER_RESULT_SCHEMA: &str = "krino.analysis-worker-result/0";
pub const MAX_RECORD_TARGETS: usize = 64;
pub const MAX_AXIOMS_PER_TARGET: usize = 32;
pub const MAX_ASSUMPTIONS_PER_TARGET: usize = 32;
pub const MAX_SORRY_USERS_PER_TARGET: usize = 32;
pub const MAX_EXPORT_NON_STANDARD_AXIOMS: usize = 128;
pub const MAX_ANALYSIS_RESULT_BYTES: usize = 3 * 1024 * 1024;
const MAX_SAFE_U64: u64 = JCS_MAX_SAFE_INT as u64;
const SEQ_DIGEST_DOMAIN: &[u8] = b"krino.facts-seq/0\0";

define_str_enum!(
    "Controlled host dual-checker runner failure code (no host paths).",
    DualCheckRunnerErrorKind,
    ALL_DUAL_CHECK_RUNNER_ERROR_KINDS,
    3,
    {
        InvalidConfig => "invalid_config",
        UnwiredDispatch => "unwired_dispatch",
        JobLayerError => "job_layer_error",
    }
);

define_str_enum!(
    "Execution isolation platform (caller-asserted; not authenticated by `krino-check`).",
    ExecutionPlatform,
    ALL_EXECUTION_PLATFORMS,
    2,
    {
        HostUnisolated => "host-unisolated",
        DeviceIsolated => "device-isolated",
    }
);

define_str_enum!(
    "Analysis worker memory enforcement status.",
    MemoryEnforcementStatus,
    ALL_MEMORY_ENFORCEMENT_STATUSES,
    3,
    {
        EnforcedCgroupV2 => "enforced_cgroup_v2",
        UnenforcedNoCgroup => "unenforced_no_cgroup",
        WorkerOnlyUnconfirmedByHost => "worker_only_unconfirmed_by_host",
    }
);

define_unit_enum!(
    "Structured rejection kind for fact validation and worker JSON decoding.",
    FactsErrorKind {
        EmptyTargets => "empty_targets",
        InvalidTarget => "invalid_target",
        DuplicateTarget => "duplicate_target",
        TooManyTargets => "too_many_targets",
        SealMismatch => "seal_mismatch",
        ResultTooLarge => "result_too_large",
        InvalidJson => "invalid_json",
        NotCanonical => "not_canonical",
        UnknownSchema => "unknown_schema",
        InvalidSchema => "invalid_schema",
        InvalidDigest => "invalid_digest",
        InvalidField => "invalid_field",
        InconsistentFlags => "inconsistent_flags",
        CheckerMismatch => "checker_mismatch",
        TargetCountMismatch => "target_count_mismatch",
        TargetMismatch => "target_mismatch",
    }
);

define_error!(
    "Error returned when constructing, validating, or decoding checking/analysis facts.",
    FactsError,
    FactsErrorKind
);

use FactsErrorKind as F;
type Res<T> = Result<T, FactsError>;

fn ferr(kind: F, msg: impl Into<String>) -> FactsError {
    FactsError::new(kind, msg)
}

fn req(ok: bool, kind: F) -> Res<()> {
    ok.then_some(()).ok_or_else(|| ferr(kind, kind.to_string()))
}

/// Validated cryptographic seal binding shared across dual-checker and analysis facts.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct SealBinding {
    seal_digest: Digest,
    proof_sha256: Digest,
    statement_sha256: Option<Digest>,
    targets: Vec<String>,
}

impl SealBinding {
    /// Constructs a validated [`SealBinding`], rejecting empty, over-cap (`> 64`),
    /// invalid, or duplicate target names.
    pub fn new(
        seal_digest: Digest,
        proof_sha256: Digest,
        statement_sha256: Option<Digest>,
        targets: Vec<String>,
    ) -> Result<Self, FactsError> {
        req(!targets.is_empty(), F::EmptyTargets)?;
        req(targets.len() <= MAX_RECORD_TARGETS, F::TooManyTargets)?;
        let mut seen = HashSet::with_capacity(targets.len());
        for target in &targets {
            req(is_valid_target_name(target), F::InvalidTarget)?;
            req(seen.insert(target.as_str()), F::DuplicateTarget)?;
        }
        Ok(Self {
            seal_digest,
            proof_sha256,
            statement_sha256,
            targets,
        })
    }

    /// Constructs a validated [`SealBinding`] from a [`SealManifest`] and its
    /// canonical `seal_digest`, recomputing the canonical JCS manifest digest
    /// and rejecting mismatches with [`FactsErrorKind::SealMismatch`].
    pub fn from_manifest(manifest: &SealManifest, seal_digest: Digest) -> Result<Self, FactsError> {
        let (_, computed) = manifest
            .to_canonical_json()
            .map_err(|e| ferr(F::InvalidField, e.to_string()))?;
        req(seal_digest == computed, F::SealMismatch)?;
        Self::new(
            seal_digest,
            manifest.proof.sha256,
            manifest.statement.as_ref().map(|s| s.sha256),
            manifest.targets.clone(),
        )
    }

    /// Constructs a validated [`SealBinding`] directly from a [`CheckedHandoff`].
    pub fn from_handoff(handoff: &CheckedHandoff) -> Result<Self, FactsError> {
        Self::from_manifest(handoff.manifest(), handoff.seal_digest())
    }

    pub const fn seal_digest(&self) -> Digest {
        self.seal_digest
    }
    pub const fn proof_sha256(&self) -> Digest {
        self.proof_sha256
    }
    pub const fn statement_sha256(&self) -> Option<Digest> {
        self.statement_sha256
    }
    pub fn targets(&self) -> &[String] {
        &self.targets
    }
}

/// Per-checker execution facts captured by the checking runner.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CheckerRunFacts {
    pub checker: CheckerKind,
    pub pinned_revision: Option<String>,
    pub verified_binary_sha256: Option<Digest>,
    pub exit_code: Option<i32>,
    pub signal: Option<i32>,
    pub zero_declarations: bool,
    pub stdout_sha256: Digest,
    pub stdout_truncated: bool,
    /// Runner-retained `stderr` text (possibly truncated at the runner's drain cap).
    pub stderr: String,
    /// SHA-256 digest computed over the runner-retained `stderr` text (not raw
    /// pre-capture bytes when `stderr_truncated` is `true`). When
    /// `stderr_truncated` is `false`, [`DualCheckFacts::from_synthesized`]
    /// verifies `sha256(stderr.as_bytes()) == stderr_sha256`.
    pub stderr_sha256: Digest,
    pub stderr_truncated: bool,
    pub argv_sanitized: Vec<String>,
    pub sanitized_notes: Vec<String>,
}

impl CheckerRunFacts {
    /// Returns `true` iff both `pinned_revision` and `verified_binary_sha256`
    /// match the compiled pinned constants for `self.checker`.
    pub fn is_pinned_verified(&self) -> bool {
        self.pinned_revision.as_deref() == Some(self.checker.pinned_revision())
            && self.verified_binary_sha256 == Some(self.checker.expected_digest())
    }
}

/// Terminal execution state recorded inside [`DualCheckFacts`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DualCheckRunState {
    Completed {
        synthesis: SynthesisResult,
        con_ron: Box<CheckerRunFacts>,
        leanchecker_paranoid: Box<CheckerRunFacts>,
    },
    Invalidated {
        error_kind: SealErrorKind,
    },
    RunnerError {
        kind: DualCheckRunnerErrorKind,
    },
    Cancelled,
}

/// Validated dual-checker execution facts bound to a [`SealBinding`].
///
/// All fields are private so callers cannot forge [`DualCheckFacts`] without
/// passing through the validated constructors.
///
/// ```compile_fail,E0451
/// use krino_check::facts::{DualCheckFacts, DualCheckRunState, ExecutionPlatform, SealBinding};
/// use krino_check::sha256::sha256;
///
/// let binding = SealBinding::new(sha256(b"s"), sha256(b"p"), None, vec!["T".into()]).unwrap();
/// let _forged = DualCheckFacts {
///     seal_binding: binding,
///     platform: ExecutionPlatform::HostUnisolated,
///     state: DualCheckRunState::Cancelled,
/// };
/// ```
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DualCheckFacts {
    seal_binding: SealBinding,
    platform: ExecutionPlatform,
    state: DualCheckRunState,
}

impl DualCheckFacts {
    /// Constructs completed dual-checker facts from a live [`SynthesisResult`]
    /// and both per-checker fact records, validating checker kinds, exit-status
    /// consistency, and untruncated `stderr` digests:
    /// - `con-ron` `Accepted`: exit `0`, no signal, `!zero_declarations`, `!stdout_truncated`.
    /// - `con-ron` `Declined`: exit `2`, no signal.
    /// - `con-ron` `Rejected` / `leanchecker-paranoid` `NotAccepted`: exit `1`, no signal.
    /// - `leanchecker-paranoid` `Accepted`: exit `0`, no signal, `!zero_declarations`.
    /// - Either `ResourceExhausted`: `exit_code == None` and `signal == None`.
    /// - `Error` is intentionally unconstrained because host commit-gate failure
    ///   can demote an exit-`0` run to `Error`.
    /// - For both checkers, `!stderr_truncated` requires `sha256(stderr) == stderr_sha256`.
    pub fn from_synthesized(
        seal_binding: SealBinding,
        platform: ExecutionPlatform,
        synthesis: SynthesisResult,
        con_ron: CheckerRunFacts,
        leanchecker_paranoid: CheckerRunFacts,
    ) -> Result<Self, FactsError> {
        req(
            con_ron.checker == CheckerKind::ConRon
                && leanchecker_paranoid.checker == CheckerKind::LeanCheckerParanoid,
            F::CheckerMismatch,
        )?;
        let con_ron_ok = match synthesis.con_ron() {
            ConRonOutcome::Accepted => {
                con_ron.exit_code == Some(0)
                    && con_ron.signal.is_none()
                    && !con_ron.zero_declarations
                    && !con_ron.stdout_truncated
            }
            ConRonOutcome::Declined => con_ron.exit_code == Some(2) && con_ron.signal.is_none(),
            ConRonOutcome::Rejected => con_ron.exit_code == Some(1) && con_ron.signal.is_none(),
            ConRonOutcome::ResourceExhausted => {
                con_ron.exit_code.is_none() && con_ron.signal.is_none()
            }
            ConRonOutcome::Error => true,
        };
        let paranoid_ok = match synthesis.leanchecker_paranoid() {
            ParanoidOutcome::Accepted => {
                leanchecker_paranoid.exit_code == Some(0)
                    && leanchecker_paranoid.signal.is_none()
                    && !leanchecker_paranoid.zero_declarations
            }
            ParanoidOutcome::NotAccepted => {
                leanchecker_paranoid.exit_code == Some(1) && leanchecker_paranoid.signal.is_none()
            }
            ParanoidOutcome::ResourceExhausted => {
                leanchecker_paranoid.exit_code.is_none() && leanchecker_paranoid.signal.is_none()
            }
            ParanoidOutcome::Error => true,
        };
        let stderr_ok = (con_ron.stderr_truncated
            || sha256(con_ron.stderr.as_bytes()) == con_ron.stderr_sha256)
            && (leanchecker_paranoid.stderr_truncated
                || sha256(leanchecker_paranoid.stderr.as_bytes())
                    == leanchecker_paranoid.stderr_sha256);
        req(con_ron_ok && paranoid_ok && stderr_ok, F::InconsistentFlags)?;
        Ok(Self {
            seal_binding,
            platform,
            state: DualCheckRunState::Completed {
                synthesis,
                con_ron: Box::new(con_ron),
                leanchecker_paranoid: Box::new(leanchecker_paranoid),
            },
        })
    }

    /// Records a post-check seal invalidation using only the path-free
    /// [`SealErrorKind`] of `error`.
    pub fn invalidated(
        seal_binding: SealBinding,
        platform: ExecutionPlatform,
        error: &SealError,
    ) -> Self {
        Self {
            seal_binding,
            platform,
            state: DualCheckRunState::Invalidated {
                error_kind: error.kind(),
            },
        }
    }

    /// Records a host dual-checker runner failure using a closed path-free code.
    pub fn runner_error(
        seal_binding: SealBinding,
        platform: ExecutionPlatform,
        kind: DualCheckRunnerErrorKind,
    ) -> Self {
        Self {
            seal_binding,
            platform,
            state: DualCheckRunState::RunnerError { kind },
        }
    }

    pub fn cancelled(seal_binding: SealBinding, platform: ExecutionPlatform) -> Self {
        Self {
            seal_binding,
            platform,
            state: DualCheckRunState::Cancelled,
        }
    }

    pub fn seal_binding(&self) -> &SealBinding {
        &self.seal_binding
    }
    pub const fn platform(&self) -> ExecutionPlatform {
        self.platform
    }
    pub fn state(&self) -> &DualCheckRunState {
        &self.state
    }
    pub fn synthesis(&self) -> Option<SynthesisResult> {
        match &self.state {
            DualCheckRunState::Completed { synthesis, .. } => Some(*synthesis),
            DualCheckRunState::Invalidated { .. }
            | DualCheckRunState::RunnerError { .. }
            | DualCheckRunState::Cancelled => None,
        }
    }
    pub fn both_pinned_verified(&self) -> bool {
        match &self.state {
            DualCheckRunState::Completed {
                con_ron,
                leanchecker_paranoid,
                ..
            } => con_ron.is_pinned_verified() && leanchecker_paranoid.is_pinned_verified(),
            DualCheckRunState::Invalidated { .. }
            | DualCheckRunState::RunnerError { .. }
            | DualCheckRunState::Cancelled => false,
        }
    }
}

define_str_enum!(
    "Category of a relative assumption.",
    AssumptionKind,
    ALL_ASSUMPTION_KINDS,
    2,
    {
        Native => "native",
        Custom => "custom",
    }
);

define_str_enum!(
    "Exact 14 semantic statement-comparison mismatch kinds.",
    CompareMismatchKind,
    ALL_COMPARE_MISMATCH_KINDS,
    14,
    {
        TargetKindMismatch => "target_kind_mismatch",
        StatementNotAHole => "statement_not_a_hole",
        TargetLevelParamsMismatch => "target_level_params_mismatch",
        TargetTypeMismatch => "target_type_mismatch",
        DepKindMismatch => "dep_kind_mismatch",
        DepLevelParamsMismatch => "dep_level_params_mismatch",
        DepTypeMismatch => "dep_type_mismatch",
        DefValueMismatch => "def_value_mismatch",
        DefHintsMismatch => "def_hints_mismatch",
        OpaqueValueMismatch => "opaque_value_mismatch",
        InductiveMismatch => "inductive_mismatch",
        QuotKindMismatch => "quot_kind_mismatch",
        DepOnlyInProof => "dep_only_in_proof",
        DepOnlyInStatement => "dep_only_in_statement",
    }
);

define_str_enum!(
    "Non-semantic statement-comparison unavailability kinds.",
    CompareUnavailableKind,
    ALL_COMPARE_UNAVAILABLE_KINDS,
    16,
    {
        NotRun => "not_run",
        WorkerResourceExhausted => "worker_resource_exhausted",
        MemoryLimitUnenforcedForLargeExport => "memory_limit_unenforced_for_large_export",
        ResultTooLarge => "result_too_large",
        WorkerFailed => "worker_failed",
        EmptyTargets => "empty_targets",
        InvalidTarget => "invalid_target",
        DuplicateTarget => "duplicate_target",
        TargetListMismatch => "target_list_mismatch",
        MissingStatementExport => "missing_statement_export",
        MissingTarget => "missing_target",
        DuplicateLevelParam => "duplicate_level_param",
        UndeclaredLevelParam => "undeclared_level_param",
        UndeclaredConstant => "undeclared_constant",
        ExportLoad => "export_load",
        IndexOverflow => "index_overflow",
    }
);

macro_rules! map_cmp_kind {
    ($v:expr; ok { $($ok:ident),+ }; err { $($err:ident),+ }) => {
        match $v {
            $( CompareErrorKind::$ok => Ok(CompareMismatchKind::$ok), )+
            $( CompareErrorKind::$err => Err(CompareUnavailableKind::$err), )+
            CompareErrorKind::ExportLoad(_) => Err(CompareUnavailableKind::ExportLoad),
        }
    };
}

/// Exhaustively classifies all 25 [`CompareErrorKind`] variants (wildcard-free).
pub const fn classify_compare_error_kind(
    kind: CompareErrorKind,
) -> Result<CompareMismatchKind, CompareUnavailableKind> {
    map_cmp_kind!(kind;
        ok {
            TargetKindMismatch, StatementNotAHole, TargetLevelParamsMismatch,
            TargetTypeMismatch, DepKindMismatch, DepLevelParamsMismatch,
            DepTypeMismatch, DefValueMismatch, DefHintsMismatch,
            OpaqueValueMismatch, InductiveMismatch, QuotKindMismatch,
            DepOnlyInProof, DepOnlyInStatement
        };
        err {
            EmptyTargets, InvalidTarget, DuplicateTarget, TargetListMismatch,
            MissingStatementExport, MissingTarget, DuplicateLevelParam,
            UndeclaredLevelParam, UndeclaredConstant, IndexOverflow
        }
    )
}

define_str_enum!(
    "Proof-side analysis unavailability kinds.",
    AnalysisUnavailableKind,
    ALL_ANALYSIS_UNAVAILABLE_KINDS,
    13,
    {
        NotRun => "not_run",
        WorkerResourceExhausted => "worker_resource_exhausted",
        MemoryLimitUnenforcedForLargeExport => "memory_limit_unenforced_for_large_export",
        ResultTooLarge => "result_too_large",
        WorkerFailed => "worker_failed",
        EmptyTargets => "empty_targets",
        InvalidTarget => "invalid_target",
        DuplicateTarget => "duplicate_target",
        MissingTarget => "missing_target",
        UndeclaredConstant => "undeclared_constant",
        DuplicateLevelParam => "duplicate_level_param",
        UndeclaredLevelParam => "undeclared_level_param",
        ExportLoad => "export_load",
    }
);

macro_rules! map_ana_kind {
    ($v:expr; $($id:ident),+) => {
        match $v {
            $( AnalysisErrorKind::$id => Self::$id, )+
            AnalysisErrorKind::ExportLoad(_) => Self::ExportLoad,
        }
    };
}

impl AnalysisUnavailableKind {
    /// Exhaustively maps every [`AnalysisErrorKind`] variant (wildcard-free).
    pub const fn from_analysis_error_kind(kind: AnalysisErrorKind) -> Self {
        map_ana_kind!(
            kind;
            EmptyTargets, InvalidTarget, DuplicateTarget, MissingTarget,
            UndeclaredConstant, DuplicateLevelParam, UndeclaredLevelParam
        )
    }
}

/// One classified axiom entry serialized across the worker boundary.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AxiomFact {
    name: BoundedText,
    con_ron_name: BoundedText,
    class: AxiomClass,
    canonical_digest: Option<Digest>,
}

impl AxiomFact {
    pub fn name(&self) -> &BoundedText {
        &self.name
    }
    pub fn con_ron_name(&self) -> &BoundedText {
        &self.con_ron_name
    }
    pub const fn class(&self) -> AxiomClass {
        self.class
    }
    pub const fn canonical_digest(&self) -> Option<Digest> {
        self.canonical_digest
    }
}

/// One relative-assumption entry (`Native` or ordinary custom `Other`) in a
/// target's proof-side closure.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AssumptionFact {
    name: BoundedText,
    con_ron_name: BoundedText,
    kind: AssumptionKind,
    canonical_digest: Digest,
}

impl AssumptionFact {
    pub fn name(&self) -> &BoundedText {
        &self.name
    }
    pub fn con_ron_name(&self) -> &BoundedText {
        &self.con_ron_name
    }
    pub const fn kind(&self) -> AssumptionKind {
        self.kind
    }
    pub const fn canonical_digest(&self) -> Digest {
        self.canonical_digest
    }
}

/// One non-standard axiom declared anywhere in the proof-side export.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExportNonStandardAxiomEntry {
    display_name: BoundedText,
    con_ron_name: BoundedText,
}

impl ExportNonStandardAxiomEntry {
    pub fn display_name(&self) -> &BoundedText {
        &self.display_name
    }
    pub fn con_ron_name(&self) -> &BoundedText {
        &self.con_ron_name
    }
}

/// Bounded sequence carrying exact total count, truncation flag, and full-sequence digest.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BoundedList<T> {
    entries: Vec<T>,
    total_count: u64,
    truncated: bool,
    full_sequence_sha256: Option<Digest>,
}

impl<T> BoundedList<T> {
    pub fn entries(&self) -> &[T] {
        &self.entries
    }
    pub const fn total_count(&self) -> u64 {
        self.total_count
    }
    pub const fn is_truncated(&self) -> bool {
        self.truncated
    }
    pub const fn full_sequence_sha256(&self) -> Option<Digest> {
        self.full_sequence_sha256
    }
}

pub type BoundedAxiomList = BoundedList<AxiomFact>;
pub type BoundedSorryUserList = BoundedList<BoundedText>;
pub type BoundedExportNonStandardAxioms = BoundedList<ExportNonStandardAxiomEntry>;

/// Bounded per-target list of relative assumptions, also recording whether any
/// assumption name was truncated across the full untruncated target closure.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BoundedAssumptionList {
    inner: BoundedList<AssumptionFact>,
    any_name_truncated: bool,
}

impl BoundedAssumptionList {
    pub fn entries(&self) -> &[AssumptionFact] {
        self.inner.entries()
    }
    pub const fn total_count(&self) -> u64 {
        self.inner.total_count()
    }
    pub const fn is_truncated(&self) -> bool {
        self.inner.is_truncated()
    }
    pub const fn full_sequence_sha256(&self) -> Option<Digest> {
        self.inner.full_sequence_sha256()
    }
    pub const fn any_name_truncated(&self) -> bool {
        self.any_name_truncated
    }
}

/// Per-target proof-side axiom facts carrying pre-truncation flags computed
/// from the full untruncated target closure alongside bounded display lists.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TargetAxiomFacts {
    target: BoundedText,
    target_name_sha256: Digest,
    standard_axioms_used: BTreeSet<StandardAxiomKind>,
    has_sorry_ax: bool,
    has_impersonated_standard: bool,
    has_legacy_native: bool,
    has_native: bool,
    has_custom_other: bool,
    impersonated_standard_con_ron_names: Vec<BoundedText>,
    legacy_native_con_ron_names: Vec<BoundedText>,
    axioms: BoundedAxiomList,
    assumptions: BoundedAssumptionList,
    sorry_direct_users: BoundedSorryUserList,
}

impl TargetAxiomFacts {
    pub fn target(&self) -> &BoundedText {
        &self.target
    }
    /// SHA-256 of the full untruncated raw target name string from `seal_binding.targets()`.
    pub const fn target_name_sha256(&self) -> Digest {
        self.target_name_sha256
    }
    pub fn standard_axioms_used(&self) -> &BTreeSet<StandardAxiomKind> {
        &self.standard_axioms_used
    }
    pub const fn has_sorry_ax(&self) -> bool {
        self.has_sorry_ax
    }
    pub const fn has_impersonated_standard(&self) -> bool {
        self.has_impersonated_standard
    }
    pub const fn has_legacy_native(&self) -> bool {
        self.has_legacy_native
    }
    pub const fn has_native(&self) -> bool {
        self.has_native
    }
    pub const fn has_custom_other(&self) -> bool {
        self.has_custom_other
    }
    pub fn impersonated_standard_con_ron_names(&self) -> &[BoundedText] {
        &self.impersonated_standard_con_ron_names
    }
    pub fn legacy_native_con_ron_names(&self) -> &[BoundedText] {
        &self.legacy_native_con_ron_names
    }
    pub fn axioms(&self) -> &BoundedAxiomList {
        &self.axioms
    }
    pub fn assumptions(&self) -> &BoundedAssumptionList {
        &self.assumptions
    }
    pub fn sorry_direct_users(&self) -> &BoundedSorryUserList {
        &self.sorry_direct_users
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TargetComparisonFact {
    Match {
        proposition_text: BoundedText,
        target_type_digest: Digest,
        compared_dep_count: u64,
    },
    Mismatch {
        kind: CompareMismatchKind,
        subject: Option<BoundedText>,
        note: BoundedText,
    },
    AbortedBySiblingFailure {
        failing_target_index: usize,
        failing_target: BoundedText,
        failing_kind: CompareMismatchKind,
    },
    Unavailable {
        kind: CompareUnavailableKind,
        note: BoundedText,
    },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ProofAnalysisOutcome {
    Computed {
        targets: Vec<TargetAxiomFacts>,
        export_non_standard_axioms: BoundedExportNonStandardAxioms,
    },
    Unavailable {
        kind: AnalysisUnavailableKind,
        note: BoundedText,
    },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum AnalysisRunState {
    Completed {
        proof_analysis: ProofAnalysisOutcome,
        comparison_targets: Vec<TargetComparisonFact>,
    },
    Invalidated {
        note: BoundedText,
    },
    Cancelled,
}

pub enum ProofAnalysisInput<'a> {
    Computed(&'a ExportAnalysis),
    Error(&'a AnalysisError),
    Unavailable {
        kind: AnalysisUnavailableKind,
        note: &'a str,
    },
}

pub enum ComparisonInput<'a> {
    Computed(&'a ExportComparison),
    Error(&'a CompareError),
    Unavailable {
        kind: CompareUnavailableKind,
        note: &'a str,
    },
}

/// Validated cross-process proof-analysis and statement-comparison facts bound
/// to a [`SealBinding`].
///
/// All fields are private so untrusted or inconsistent analysis payloads cannot
/// be constructed outside the validated constructors and strict canonical JCS
/// decoder.
///
/// ```compile_fail,E0451
/// use krino_check::facts::{
///     AnalysisFacts, AnalysisRunState, MemoryEnforcementStatus, SealBinding,
/// };
/// use krino_check::sha256::sha256;
///
/// let binding = SealBinding::new(sha256(b"s"), sha256(b"p"), None, vec!["T".into()]).unwrap();
/// let _forged = AnalysisFacts {
///     seal_binding: binding,
///     memory_enforcement: MemoryEnforcementStatus::EnforcedCgroupV2,
///     state: AnalysisRunState::Cancelled,
/// };
/// ```
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AnalysisFacts {
    seal_binding: SealBinding,
    memory_enforcement: MemoryEnforcementStatus,
    state: AnalysisRunState,
}

fn trunc_note(s: &str) -> BoundedText {
    truncate_diagnostic_text(s, MAX_RENDERED_NAME_CHARS)
}

/// Validated proof-side analysis snapshot detached from [`ParsedExport`].
///
/// Allows isolated workers to finish proof-side axiom analysis and name
/// rendering, drop `ParsedExport` to cap peak memory, run statement comparison,
/// and then assemble [`AnalysisFacts`] via [`AnalysisFacts::from_in_process_parts`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProofAnalysisSnapshot {
    seal_binding: SealBinding,
    expected_targets: Vec<BoundedText>,
    proof_analysis: ProofAnalysisOutcome,
}

impl ProofAnalysisSnapshot {
    /// Builds a validated proof-analysis snapshot directly from a [`CheckedHandoff`]
    /// and its retained `proof_export`.
    pub fn from_handoff(
        handoff: &CheckedHandoff,
        proof_export: &ParsedExport,
        analysis: ProofAnalysisInput<'_>,
    ) -> Result<Self, FactsError> {
        Self::from_in_process(
            handoff.manifest(),
            handoff.seal_digest(),
            proof_export,
            analysis,
        )
    }

    /// Builds a validated proof-analysis snapshot from a [`SealManifest`], its
    /// `seal_digest`, and `proof_export`.
    ///
    /// Prefer [`Self::from_handoff`] when a live [`CheckedHandoff`] is in scope;
    /// this entry point supports callers holding only a parsed manifest and
    /// retained proof export. Verifies `seal_digest`, `proof_export` digest/size/lines,
    /// and `ExportAnalysis::proof_sha256()` against `manifest.proof`.
    pub fn from_in_process(
        manifest: &SealManifest,
        seal_digest: Digest,
        proof_export: &ParsedExport,
        analysis: ProofAnalysisInput<'_>,
    ) -> Result<Self, FactsError> {
        let seal_binding = SealBinding::from_manifest(manifest, seal_digest)?;
        let summary = proof_export.summary();
        req(
            summary.sha256 == manifest.proof.sha256
                && summary.bytes == manifest.proof.bytes
                && summary.lines == manifest.proof.lines,
            F::SealMismatch,
        )?;
        if let ProofAnalysisInput::Computed(export_analysis) = analysis {
            req(
                export_analysis.proof_sha256() == manifest.proof.sha256,
                F::SealMismatch,
            )?;
        }
        let expected_targets: Vec<BoundedText> = seal_binding
            .targets()
            .iter()
            .map(|target| {
                proof_export.resolve_target(target).map_or_else(
                    || render_dotted(target),
                    |id| render_name_bounded(proof_export, id),
                )
            })
            .collect();
        let proof_analysis = build_proof_outcome(&seal_binding, proof_export, analysis)?;
        Ok(Self {
            seal_binding,
            expected_targets,
            proof_analysis,
        })
    }

    pub fn seal_binding(&self) -> &SealBinding {
        &self.seal_binding
    }
}

impl AnalysisFacts {
    /// Builds [`AnalysisFacts`] directly from a [`CheckedHandoff`], retained
    /// `proof_export`, and in-process `analyze`/`compare` results.
    pub fn from_handoff(
        handoff: &CheckedHandoff,
        proof_export: &ParsedExport,
        analysis: Result<&ExportAnalysis, &AnalysisError>,
        comparison: Result<&ExportComparison, &CompareError>,
        memory_enforcement: MemoryEnforcementStatus,
    ) -> Result<Self, FactsError> {
        Self::from_in_process(
            handoff.manifest(),
            handoff.seal_digest(),
            proof_export,
            analysis,
            comparison,
            memory_enforcement,
        )
    }

    /// Combines a validated [`ProofAnalysisSnapshot`] (produced before dropping
    /// `proof_export`) with statement comparison results, verifying that
    /// `comparison` digests match the snapshot's [`SealBinding`] and rejecting
    /// non-`Unavailable` comparison states when `statement_sha256` is `None`.
    pub fn from_in_process_parts(
        snapshot: ProofAnalysisSnapshot,
        comparison: ComparisonInput<'_>,
        memory_enforcement: MemoryEnforcementStatus,
    ) -> Result<Self, FactsError> {
        let comparison_targets = build_cmp_targets(
            &snapshot.seal_binding,
            &snapshot.expected_targets,
            comparison,
        )?;
        Ok(Self {
            seal_binding: snapshot.seal_binding,
            memory_enforcement,
            state: AnalysisRunState::Completed {
                proof_analysis: snapshot.proof_analysis,
                comparison_targets,
            },
        })
    }

    /// Builds [`AnalysisFacts`] from a [`SealManifest`], `seal_digest`,
    /// `proof_export`, and in-process `analyze` and `compare` results after
    /// verifying cryptographic digest binding across all inputs
    /// (`FactsErrorKind::SealMismatch` on any mismatch).
    ///
    /// Prefer [`Self::from_handoff`] or [`ProofAnalysisSnapshot::from_handoff`] +
    /// [`Self::from_in_process_parts`] when holding a live [`CheckedHandoff`].
    pub fn from_in_process(
        manifest: &SealManifest,
        seal_digest: Digest,
        proof_export: &ParsedExport,
        analysis: Result<&ExportAnalysis, &AnalysisError>,
        comparison: Result<&ExportComparison, &CompareError>,
        memory_enforcement: MemoryEnforcementStatus,
    ) -> Result<Self, FactsError> {
        Self::from_in_process_inputs(
            manifest,
            seal_digest,
            proof_export,
            analysis.map_or_else(ProofAnalysisInput::Error, ProofAnalysisInput::Computed),
            comparison.map_or_else(ComparisonInput::Error, ComparisonInput::Computed),
            memory_enforcement,
        )
    }

    /// Builds [`AnalysisFacts`] from a [`SealManifest`], `seal_digest`,
    /// `proof_export`, and explicit proof-analysis/comparison inputs, verifying
    /// `seal_digest`, `proof_export`, `ExportAnalysis::proof_sha256()`, and
    /// `ExportComparison`/`CompareError` digests against `manifest`.
    pub fn from_in_process_inputs(
        manifest: &SealManifest,
        seal_digest: Digest,
        proof_export: &ParsedExport,
        analysis: ProofAnalysisInput<'_>,
        comparison: ComparisonInput<'_>,
        memory_enforcement: MemoryEnforcementStatus,
    ) -> Result<Self, FactsError> {
        let snapshot =
            ProofAnalysisSnapshot::from_in_process(manifest, seal_digest, proof_export, analysis)?;
        Self::from_in_process_parts(snapshot, comparison, memory_enforcement)
    }

    pub fn cancelled(
        seal_binding: SealBinding,
        memory_enforcement: MemoryEnforcementStatus,
    ) -> Self {
        Self {
            seal_binding,
            memory_enforcement,
            state: AnalysisRunState::Cancelled,
        }
    }

    /// Records a post-check seal invalidation on the analysis side using only
    /// the path-free [`SealErrorKind`] of `error`.
    pub fn invalidated(
        seal_binding: SealBinding,
        error: &SealError,
        memory_enforcement: MemoryEnforcementStatus,
    ) -> Self {
        Self {
            seal_binding,
            memory_enforcement,
            state: AnalysisRunState::Invalidated {
                note: trunc_note(&error.kind().to_string()),
            },
        }
    }

    pub fn unavailable(
        seal_binding: SealBinding,
        proof_kind: AnalysisUnavailableKind,
        proof_note: &str,
        compare_kind: CompareUnavailableKind,
        compare_note: &str,
        memory_enforcement: MemoryEnforcementStatus,
    ) -> Self {
        let count = seal_binding.targets().len();
        Self {
            seal_binding,
            memory_enforcement,
            state: AnalysisRunState::Completed {
                proof_analysis: ProofAnalysisOutcome::Unavailable {
                    kind: proof_kind,
                    note: trunc_note(proof_note),
                },
                comparison_targets: vec![
                    TargetComparisonFact::Unavailable {
                        kind: compare_kind,
                        note: trunc_note(compare_note),
                    };
                    count
                ],
            },
        }
    }

    pub fn seal_binding(&self) -> &SealBinding {
        &self.seal_binding
    }
    pub const fn memory_enforcement(&self) -> MemoryEnforcementStatus {
        self.memory_enforcement
    }
    pub fn state(&self) -> &AnalysisRunState {
        &self.state
    }

    /// Encodes `self` into canonical JCS JSON under [`ANALYSIS_WORKER_RESULT_SCHEMA`],
    /// failing closed with [`FactsErrorKind::ResultTooLarge`] above 3 MiB.
    pub fn to_worker_json(&self) -> Result<String, FactsError> {
        let encoded = jcs::canonicalize_value(&self.to_json_value())
            .map_err(|e| ferr(F::InvalidField, e.message()))?;
        req(
            encoded.len() <= MAX_ANALYSIS_RESULT_BYTES,
            F::ResultTooLarge,
        )?;
        Ok(encoded)
    }

    /// Strictly validates and decodes a canonical JCS worker result payload.
    pub fn from_worker_json_bytes(raw: &[u8]) -> Result<Self, FactsError> {
        req(raw.len() <= MAX_ANALYSIS_RESULT_BYTES, F::ResultTooLarge)?;
        let (val, _) = jcs::verify_canonical_jcs_bytes(raw).map_err(|e| {
            let kind = if e.kind() == jcs::JcsErrorKind::NotCanonical {
                F::NotCanonical
            } else {
                F::InvalidJson
            };
            ferr(kind, e.message())
        })?;
        let mut root = obj(val, "schema seal_binding memory_enforcement state")?;
        let schema = root.str_field("schema")?;
        req(schema == ANALYSIS_WORKER_RESULT_SCHEMA, F::UnknownSchema)?;
        let memory_enforcement =
            root.enum_field("memory_enforcement", MemoryEnforcementStatus::from_str_name)?;
        let seal_binding = parse_seal_binding(root.take("seal_binding")?)?;
        let state = parse_run_state(
            root.take("state")?,
            seal_binding.targets(),
            seal_binding.statement_sha256().is_some(),
        )?;
        let result = Self {
            seal_binding,
            memory_enforcement,
            state,
        };
        req(result.to_worker_json()?.as_bytes() == raw, F::NotCanonical)?;
        Ok(result)
    }

    fn to_json_value(&self) -> JsonValue {
        let binding = jmap!(
            "proof_sha256" => jstr(self.seal_binding.proof_sha256.to_hex()),
            "seal_digest" => jstr(self.seal_binding.seal_digest.to_hex()),
            "statement_sha256" => jopt_digest(self.seal_binding.statement_sha256),
            "targets" => jarr(self.seal_binding.targets.iter().map(|t| jstr(t.as_str()))),
        );
        let state = match &self.state {
            AnalysisRunState::Cancelled => jmap!("kind" => jstr("cancelled")),
            AnalysisRunState::Invalidated { note } => jmap!(
                "kind" => jstr("invalidated"),
                "note" => jbt(note),
            ),
            AnalysisRunState::Completed {
                proof_analysis,
                comparison_targets,
            } => {
                let proof_json = match proof_analysis {
                    ProofAnalysisOutcome::Unavailable { kind, note } => jmap!(
                        "kind" => jstr("unavailable"),
                        "note" => jbt(note),
                        "unavailable_kind" => jstr(kind.as_str()),
                    ),
                    ProofAnalysisOutcome::Computed {
                        targets,
                        export_non_standard_axioms,
                    } => {
                        let export_ns = jlist(export_non_standard_axioms, |entry| {
                            jmap!(
                                "con_ron_name" => jbt(&entry.con_ron_name),
                                "display_name" => jbt(&entry.display_name),
                            )
                        });
                        jmap!(
                            "export_non_standard_axioms" => export_ns,
                            "kind" => jstr("computed"),
                            "targets" => jarr(targets.iter().map(target_facts_json)),
                        )
                    }
                };
                jmap!(
                    "comparison_targets" => jarr(comparison_targets.iter().map(cmp_fact_json)),
                    "kind" => jstr("completed"),
                    "proof_analysis" => proof_json,
                )
            }
        };
        jmap!(
            "memory_enforcement" => jstr(self.memory_enforcement.as_str()),
            "schema" => jstr(ANALYSIS_WORKER_RESULT_SCHEMA),
            "seal_binding" => binding,
            "state" => state,
        )
    }
}

fn build_proof_outcome(
    seal_binding: &SealBinding,
    proof_export: &ParsedExport,
    input: ProofAnalysisInput<'_>,
) -> Res<ProofAnalysisOutcome> {
    match input {
        ProofAnalysisInput::Computed(export_analysis) => {
            let expected_len = seal_binding.targets().len();
            req(
                export_analysis.targets().len() == expected_len,
                F::TargetCountMismatch,
            )?;
            let mut targets = Vec::with_capacity(expected_len);
            for (index, target_analysis) in export_analysis.targets().iter().enumerate() {
                let raw_target = &seal_binding.targets()[index];
                let expected_id = proof_export.resolve_target(raw_target);
                req(
                    expected_id == Some(target_analysis.target()),
                    F::TargetMismatch,
                )?;
                targets.push(build_target_facts(
                    proof_export,
                    target_analysis,
                    raw_target,
                ));
            }
            let export_non_standard_axioms = build_export_ns(
                proof_export,
                export_analysis.export_declared_non_standard_axioms(),
            );
            Ok(ProofAnalysisOutcome::Computed {
                targets,
                export_non_standard_axioms,
            })
        }
        ProofAnalysisInput::Error(err) => {
            let note = if matches!(err.kind(), AnalysisErrorKind::ExportLoad(_)) {
                trunc_note(&err.kind().to_string())
            } else {
                trunc_note(err.message())
            };
            Ok(ProofAnalysisOutcome::Unavailable {
                kind: AnalysisUnavailableKind::from_analysis_error_kind(err.kind()),
                note,
            })
        }
        ProofAnalysisInput::Unavailable { kind, note } => Ok(ProofAnalysisOutcome::Unavailable {
            kind,
            note: trunc_note(note),
        }),
    }
}

fn build_cmp_targets(
    seal_binding: &SealBinding,
    expected: &[BoundedText],
    input: ComparisonInput<'_>,
) -> Res<Vec<TargetComparisonFact>> {
    let count = expected.len();
    let make_unavail = |kind, msg: &str| {
        vec![
            TargetComparisonFact::Unavailable {
                kind,
                note: trunc_note(msg),
            };
            count
        ]
    };
    match input {
        ComparisonInput::Unavailable { kind, note } => Ok(make_unavail(kind, note)),
        ComparisonInput::Computed(comparison) => {
            let Some(stmt_sha) = seal_binding.statement_sha256() else {
                return Err(ferr(
                    F::InconsistentFlags,
                    "computed comparison requires sealed statement_sha256",
                ));
            };
            req(
                comparison.proof_sha256() == seal_binding.proof_sha256()
                    && comparison.statement_sha256() == stmt_sha,
                F::SealMismatch,
            )?;
            req(comparison.targets().len() == count, F::TargetCountMismatch)?;
            let mut out = Vec::with_capacity(count);
            for (index, target_cmp) in comparison.targets().iter().enumerate() {
                req(target_cmp.target() == &expected[index], F::TargetMismatch)?;
                let prop = target_cmp.proposition();
                out.push(TargetComparisonFact::Match {
                    proposition_text: prop.text().clone(),
                    target_type_digest: prop.target_type_digest(),
                    compared_dep_count: target_cmp.compared_dep_count() as u64,
                });
            }
            Ok(out)
        }
        ComparisonInput::Error(err) => {
            if let Some(p) = err.proof_sha256() {
                req(p == seal_binding.proof_sha256(), F::SealMismatch)?;
            }
            if let Some(s) = err.statement_sha256() {
                req(Some(s) == seal_binding.statement_sha256(), F::SealMismatch)?;
            }
            let mismatch_kind = match classify_compare_error_kind(err.kind()) {
                Ok(kind) => kind,
                Err(unavail) => {
                    let msg = if matches!(err.kind(), CompareErrorKind::ExportLoad(_)) {
                        err.kind().to_string()
                    } else {
                        err.message().to_string()
                    };
                    return Ok(make_unavail(unavail, &msg));
                }
            };
            let Some(stmt_sha) = seal_binding.statement_sha256() else {
                return Err(ferr(
                    F::InconsistentFlags,
                    "semantic comparison mismatch requires sealed statement_sha256",
                ));
            };
            req(
                err.proof_sha256() == Some(seal_binding.proof_sha256())
                    && err.statement_sha256() == Some(stmt_sha),
                F::SealMismatch,
            )?;
            let Some(bad) = err.target_index() else {
                return Err(ferr(
                    F::InconsistentFlags,
                    "semantic comparison mismatch missing target_index",
                ));
            };
            req(
                bad < count && err.target() == Some(&expected[bad]),
                F::TargetMismatch,
            )?;
            let sibling_abort = TargetComparisonFact::AbortedBySiblingFailure {
                failing_target_index: bad,
                failing_target: expected[bad].clone(),
                failing_kind: mismatch_kind,
            };
            let mut out = vec![sibling_abort; count];
            out[bad] = TargetComparisonFact::Mismatch {
                kind: mismatch_kind,
                subject: err.subject().cloned(),
                note: trunc_note(err.message()),
            };
            Ok(out)
        }
    }
}

fn render_dotted(label: &str) -> BoundedText {
    let comps: Vec<NameComponent<'_>> = label
        .split('.')
        .map(|seg| {
            if is_nat_decimal(seg)
                && let Ok(num) = seg.parse::<u64>()
            {
                NameComponent::Num(num)
            } else {
                NameComponent::Str(seg)
            }
        })
        .collect();
    render_name_components_bounded(&comps, MAX_RENDERED_NAME_CHARS)
}

fn feed_strs(hasher: &mut Sha256, items: &[&str]) {
    for item in items {
        hasher.update(&(item.len() as u64).to_le_bytes());
        hasher.update(item.as_bytes());
    }
}

fn seal_bounded<T>(
    mut all: Vec<T>,
    cap: usize,
    tag: &[u8],
    force_truncated: bool,
    feed: fn(&mut Sha256, &T),
) -> BoundedList<T> {
    let total_count = all.len() as u64;
    let truncated = all.len() > cap || force_truncated;
    let full_sequence_sha256 = truncated.then(|| {
        let mut hasher = Sha256::new();
        hasher.update(SEQ_DIGEST_DOMAIN);
        hasher.update(tag);
        hasher.update(&total_count.to_le_bytes());
        for item in &all {
            feed(&mut hasher, item);
        }
        hasher.finalize()
    });
    all.truncate(cap);
    BoundedList {
        entries: all,
        total_count,
        truncated,
        full_sequence_sha256,
    }
}

fn feed_axiom(hasher: &mut Sha256, entry: &AxiomFact) {
    feed_strs(hasher, &[entry.name.as_str(), entry.con_ron_name.as_str()]);
    if let Some(digest) = entry.canonical_digest {
        hasher.update(&[1]);
        hasher.update(digest.as_bytes());
    } else {
        hasher.update(&[0]);
    }
}

fn feed_assumption(hasher: &mut Sha256, entry: &AssumptionFact) {
    feed_strs(
        hasher,
        &[
            entry.name.as_str(),
            entry.con_ron_name.as_str(),
            entry.kind.as_str(),
        ],
    );
    hasher.update(entry.canonical_digest.as_bytes());
}

fn feed_text(hasher: &mut Sha256, text: &BoundedText) {
    feed_strs(hasher, &[text.as_str()]);
}

fn feed_export_ns(hasher: &mut Sha256, entry: &ExportNonStandardAxiomEntry) {
    feed_strs(
        hasher,
        &[entry.display_name.as_str(), entry.con_ron_name.as_str()],
    );
}

fn build_target_facts(
    export: &ParsedExport,
    target: &TargetAxiomAnalysis,
    raw_target_name: &str,
) -> TargetAxiomFacts {
    let mut standard_axioms_used = BTreeSet::new();
    let mut has_sorry_ax = false;
    let mut has_impersonated_standard = false;
    let mut has_legacy_native = false;
    let mut has_native = false;
    let mut has_custom_other = false;
    let mut any_name_truncated = false;
    let mut impersonated_standard_con_ron_names = Vec::new();
    let mut legacy_native_con_ron_names = Vec::new();
    let mut all_axioms = Vec::with_capacity(target.axioms().len());
    let mut all_assumptions = Vec::new();

    for rec in target.axioms() {
        let name = render_name_bounded(export, rec.name());
        let con_ron_name = render_name_con_ron_bounded(export, rec.name());
        let class = rec.class();
        let canonical_digest = rec.canonical_digest();
        match class {
            AxiomClass::Standard(kind) => {
                standard_axioms_used.insert(kind);
            }
            AxiomClass::SorryAx => {
                has_sorry_ax = true;
            }
            AxiomClass::Native => {
                has_native = true;
                any_name_truncated |= name.is_truncated() || con_ron_name.is_truncated();
                all_assumptions.push(AssumptionFact {
                    name: name.clone(),
                    con_ron_name: con_ron_name.clone(),
                    kind: AssumptionKind::Native,
                    canonical_digest: canonical_digest.expect("native axiom digest"),
                });
            }
            AxiomClass::Other {
                impersonated_standard: true,
                ..
            } => {
                has_impersonated_standard = true;
                impersonated_standard_con_ron_names.push(con_ron_name.clone());
            }
            AxiomClass::Other {
                legacy_native: true,
                ..
            } => {
                has_legacy_native = true;
                legacy_native_con_ron_names.push(con_ron_name.clone());
            }
            AxiomClass::Other {
                impersonated_standard: false,
                legacy_native: false,
            } => {
                has_custom_other = true;
                any_name_truncated |= name.is_truncated() || con_ron_name.is_truncated();
                all_assumptions.push(AssumptionFact {
                    name: name.clone(),
                    con_ron_name: con_ron_name.clone(),
                    kind: AssumptionKind::Custom,
                    canonical_digest: canonical_digest.expect("custom axiom digest"),
                });
            }
        }
        all_axioms.push(AxiomFact {
            name,
            con_ron_name,
            class,
            canonical_digest,
        });
    }

    let axioms = seal_bounded(
        all_axioms,
        MAX_AXIOMS_PER_TARGET,
        b"axioms\0",
        false,
        feed_axiom,
    );
    let inner_assumptions = seal_bounded(
        all_assumptions,
        MAX_ASSUMPTIONS_PER_TARGET,
        b"assumptions\0",
        false,
        feed_assumption,
    );
    let direct_users: Vec<BoundedText> = target
        .sorry_ax()
        .map_or(&[][..], |s| s.direct_users())
        .iter()
        .map(|&uid| render_name_bounded(export, uid))
        .collect();
    let sorry_direct_users = seal_bounded(
        direct_users,
        MAX_SORRY_USERS_PER_TARGET,
        b"sorry_users\0",
        false,
        feed_text,
    );

    TargetAxiomFacts {
        target: render_name_bounded(export, target.target()),
        target_name_sha256: sha256(raw_target_name.as_bytes()),
        standard_axioms_used,
        has_sorry_ax,
        has_impersonated_standard,
        has_legacy_native,
        has_native,
        has_custom_other,
        impersonated_standard_con_ron_names,
        legacy_native_con_ron_names,
        axioms,
        assumptions: BoundedAssumptionList {
            inner: inner_assumptions,
            any_name_truncated,
        },
        sorry_direct_users,
    }
}

fn build_export_ns(
    export: &ParsedExport,
    ids: &[crate::export::NameId],
) -> BoundedExportNonStandardAxioms {
    let mut any_name_truncated = false;
    let entries: Vec<ExportNonStandardAxiomEntry> = ids
        .iter()
        .map(|&id| {
            let display_name = render_name_bounded(export, id);
            let con_ron_name = render_name_con_ron_bounded(export, id);
            any_name_truncated |= display_name.is_truncated() || con_ron_name.is_truncated();
            ExportNonStandardAxiomEntry {
                display_name,
                con_ron_name,
            }
        })
        .collect();
    seal_bounded(
        entries,
        MAX_EXPORT_NON_STANDARD_AXIOMS,
        b"export_non_standard\0",
        any_name_truncated,
        feed_export_ns,
    )
}

// ---------- Canonical JCS codec ----------

fn jstr(value: impl Into<String>) -> JsonValue {
    JsonValue::String(value.into())
}
fn jnum(value: u64) -> JsonValue {
    JsonValue::Number(value.to_string())
}
fn jarr(items: impl IntoIterator<Item = JsonValue>) -> JsonValue {
    JsonValue::Array(items.into_iter().collect())
}
fn jopt_digest(digest: Option<Digest>) -> JsonValue {
    digest.map_or(JsonValue::Null, |d| jstr(d.to_hex()))
}
fn jbt(text: &BoundedText) -> JsonValue {
    jmap!(
        "omitted_chars" => jnum(text.omitted_chars() as u64),
        "text" => jstr(text.as_str()),
        "truncated" => JsonValue::Bool(text.is_truncated()),
    )
}
fn jlist<T>(list: &BoundedList<T>, mut encode: impl FnMut(&T) -> JsonValue) -> JsonValue {
    jmap!(
        "entries" => jarr(list.entries.iter().map(&mut encode)),
        "full_sequence_sha256" => jopt_digest(list.full_sequence_sha256),
        "total_count" => jnum(list.total_count),
        "truncated" => JsonValue::Bool(list.truncated),
    )
}

fn axiom_class_json(class: AxiomClass) -> JsonValue {
    match class {
        AxiomClass::Standard(kind) => jmap!(
            "kind" => jstr("standard"),
            "standard" => jstr(kind.as_str()),
        ),
        AxiomClass::SorryAx => jmap!("kind" => jstr("sorry_ax")),
        AxiomClass::Native => jmap!("kind" => jstr("native")),
        AxiomClass::Other {
            impersonated_standard,
            legacy_native,
        } => jmap!(
            "impersonated_standard" => JsonValue::Bool(impersonated_standard),
            "kind" => jstr("other"),
            "legacy_native" => JsonValue::Bool(legacy_native),
        ),
    }
}

fn target_facts_json(target: &TargetAxiomFacts) -> JsonValue {
    let mut std_names: Vec<&str> = target
        .standard_axioms_used
        .iter()
        .copied()
        .map(StandardAxiomKind::as_str)
        .collect();
    std_names.sort_unstable();

    let inner = &target.assumptions.inner;
    let assumption_entries = jarr(inner.entries.iter().map(|entry| {
        jmap!(
            "canonical_digest" => jstr(entry.canonical_digest.to_hex()),
            "con_ron_name" => jbt(&entry.con_ron_name),
            "kind" => jstr(entry.kind.as_str()),
            "name" => jbt(&entry.name),
        )
    }));
    let assumptions = jmap!(
        "any_name_truncated" => JsonValue::Bool(target.assumptions.any_name_truncated),
        "entries" => assumption_entries,
        "full_sequence_sha256" => jopt_digest(inner.full_sequence_sha256),
        "total_count" => jnum(inner.total_count),
        "truncated" => JsonValue::Bool(inner.truncated),
    );
    let axioms = jlist(&target.axioms, |entry| {
        jmap!(
            "canonical_digest" => jopt_digest(entry.canonical_digest),
            "class" => axiom_class_json(entry.class),
            "con_ron_name" => jbt(&entry.con_ron_name),
            "name" => jbt(&entry.name),
        )
    });
    jmap!(
        "assumptions" => assumptions,
        "axioms" => axioms,
        "has_custom_other" => JsonValue::Bool(target.has_custom_other),
        "has_impersonated_standard" => JsonValue::Bool(target.has_impersonated_standard),
        "has_legacy_native" => JsonValue::Bool(target.has_legacy_native),
        "has_native" => JsonValue::Bool(target.has_native),
        "has_sorry_ax" => JsonValue::Bool(target.has_sorry_ax),
        "impersonated_standard_con_ron_names" => jarr(target.impersonated_standard_con_ron_names.iter().map(jbt)),
        "legacy_native_con_ron_names" => jarr(target.legacy_native_con_ron_names.iter().map(jbt)),
        "sorry_direct_users" => jlist(&target.sorry_direct_users, jbt),
        "standard_axioms_used" => jarr(std_names.into_iter().map(jstr)),
        "target" => jbt(&target.target),
        "target_name_sha256" => jstr(target.target_name_sha256.to_hex()),
    )
}

fn cmp_fact_json(fact: &TargetComparisonFact) -> JsonValue {
    match fact {
        TargetComparisonFact::Match {
            proposition_text,
            target_type_digest,
            compared_dep_count,
        } => jmap!(
            "compared_dep_count" => jnum(*compared_dep_count),
            "kind" => jstr("match"),
            "proposition_text" => jbt(proposition_text),
            "target_type_digest" => jstr(target_type_digest.to_hex()),
        ),
        TargetComparisonFact::Mismatch {
            kind,
            subject,
            note,
        } => jmap!(
            "kind" => jstr("mismatch"),
            "mismatch_kind" => jstr(kind.as_str()),
            "note" => jbt(note),
            "subject" => subject.as_ref().map_or(JsonValue::Null, jbt),
        ),
        TargetComparisonFact::AbortedBySiblingFailure {
            failing_target_index,
            failing_target,
            failing_kind,
        } => jmap!(
            "failing_kind" => jstr(failing_kind.as_str()),
            "failing_target" => jbt(failing_target),
            "failing_target_index" => jnum(*failing_target_index as u64),
            "kind" => jstr("aborted_by_sibling_failure"),
        ),
        TargetComparisonFact::Unavailable { kind, note } => jmap!(
            "kind" => jstr("unavailable"),
            "note" => jbt(note),
            "unavailable_kind" => jstr(kind.as_str()),
        ),
    }
}

struct Obj(JsonObj);

fn obj(val: JsonValue, keys: &str) -> Res<Obj> {
    JsonObj::exact(val, keys)
        .map(Obj)
        .ok_or_else(|| ferr(F::InvalidSchema, keys))
}

fn parse_str_val(val: JsonValue) -> Res<String> {
    match val {
        JsonValue::String(s) => Ok(s),
        _ => Err(ferr(F::InvalidSchema, "expected string")),
    }
}

fn parse_digest_val(val: JsonValue) -> Res<Digest> {
    Digest::from_hex(&parse_str_val(val)?).map_err(|_| ferr(F::InvalidDigest, "invalid digest"))
}

fn parse_name_val(val: JsonValue) -> Res<BoundedText> {
    parse_bounded_text(val, MAX_RENDERED_NAME_CHARS, true)
}

impl Obj {
    fn take(&mut self, key: &str) -> Res<JsonValue> {
        self.0.take(key).ok_or_else(|| ferr(F::InvalidSchema, key))
    }
    fn str_field(&mut self, key: &str) -> Res<String> {
        self.0.str(key).ok_or_else(|| ferr(F::InvalidSchema, key))
    }
    fn bool_field(&mut self, key: &str) -> Res<bool> {
        self.0.bool(key).ok_or_else(|| ferr(F::InvalidSchema, key))
    }
    fn u64_field(&mut self, key: &str) -> Res<u64> {
        let num = self.0.u64(key).ok_or_else(|| ferr(F::InvalidSchema, key))?;
        (num <= MAX_SAFE_U64)
            .then_some(num)
            .ok_or_else(|| ferr(F::InvalidField, key))
    }
    fn digest_field(&mut self, key: &str) -> Res<Digest> {
        parse_digest_val(self.take(key)?)
    }
    fn opt_field<T>(
        &mut self,
        key: &str,
        parse: impl FnOnce(JsonValue) -> Res<T>,
    ) -> Res<Option<T>> {
        match self.take(key)? {
            JsonValue::Null => Ok(None),
            val => Ok(Some(parse(val)?)),
        }
    }
    fn opt_digest_field(&mut self, key: &str) -> Res<Option<Digest>> {
        self.opt_field(key, parse_digest_val)
    }
    fn enum_field<T>(&mut self, key: &str, parse: fn(&str) -> Option<T>) -> Res<T> {
        parse(&self.str_field(key)?).ok_or_else(|| ferr(F::InvalidField, key))
    }
    fn name_field(&mut self, key: &str) -> Res<BoundedText> {
        parse_name_val(self.take(key)?)
    }
    fn map_arr<T>(&mut self, key: &str, parse: impl FnMut(JsonValue) -> Res<T>) -> Res<Vec<T>> {
        self.0
            .arr(key)
            .ok_or_else(|| ferr(F::InvalidSchema, key))?
            .into_iter()
            .map(parse)
            .collect()
    }
}

fn kind_of(val: &JsonValue) -> Res<&str> {
    let JsonValue::Object(map) = val else {
        return Err(ferr(F::InvalidSchema, "expected object"));
    };
    match map.get("kind") {
        Some(JsonValue::String(s)) => Ok(s.as_str()),
        _ => Err(ferr(F::InvalidSchema, "missing string kind")),
    }
}

fn parse_bounded_text(val: JsonValue, max_chars: usize, exact_count: bool) -> Res<BoundedText> {
    let mut o = obj(val, "text truncated omitted_chars")?;
    let text = o.str_field("text")?;
    let truncated = o.bool_field("truncated")?;
    let omitted = usize::try_from(o.u64_field("omitted_chars")?)
        .map_err(|_| ferr(F::InvalidField, "omitted_chars"))?;
    req(!text.chars().any(is_display_unsafe_char), F::InvalidField)?;
    if !truncated {
        req(omitted == 0, F::InconsistentFlags)?;
        req(text.chars().count() <= max_chars, F::InvalidField)?;
    } else if exact_count {
        let suffix = format!("\u{2026}[{omitted} more characters]");
        let body = text
            .strip_suffix(&suffix)
            .ok_or_else(|| ferr(F::InconsistentFlags, "truncated text missing count suffix"))?;
        req(body.chars().count() <= max_chars, F::InvalidField)?;
    } else {
        req(omitted == 0, F::InconsistentFlags)?;
        let body = text
            .strip_suffix("\u{2026}[truncated]")
            .ok_or_else(|| ferr(F::InconsistentFlags, "truncated proposition missing suffix"))?;
        req(body.chars().count() <= max_chars, F::InvalidField)?;
    }
    Ok(BoundedText::from_parts(text, truncated, omitted))
}

fn parse_seal_binding(val: JsonValue) -> Res<SealBinding> {
    let mut o = obj(val, "seal_digest proof_sha256 statement_sha256 targets")?;
    let seal_digest = o.digest_field("seal_digest")?;
    let proof_sha256 = o.digest_field("proof_sha256")?;
    let statement_sha256 = o.opt_digest_field("statement_sha256")?;
    let targets = o.map_arr("targets", parse_str_val)?;
    SealBinding::new(seal_digest, proof_sha256, statement_sha256, targets)
}

fn parse_run_state(
    val: JsonValue,
    target_names: &[String],
    has_statement: bool,
) -> Res<AnalysisRunState> {
    let expected_targets: Vec<BoundedText> =
        target_names.iter().map(|t| render_dotted(t)).collect();
    match kind_of(&val)? {
        "cancelled" => {
            obj(val, "kind")?;
            Ok(AnalysisRunState::Cancelled)
        }
        "invalidated" => {
            let mut o = obj(val, "kind note")?;
            Ok(AnalysisRunState::Invalidated {
                note: o.name_field("note")?,
            })
        }
        "completed" => {
            let mut o = obj(val, "kind proof_analysis comparison_targets")?;
            let proof_analysis =
                parse_proof_analysis(o.take("proof_analysis")?, target_names, &expected_targets)?;
            let comparison_targets = o.map_arr("comparison_targets", parse_comparison_fact)?;
            req(
                comparison_targets.len() == expected_targets.len(),
                F::TargetCountMismatch,
            )?;
            validate_comparison_targets_shape(
                &comparison_targets,
                &expected_targets,
                has_statement,
            )?;
            Ok(AnalysisRunState::Completed {
                proof_analysis,
                comparison_targets,
            })
        }
        _ => Err(ferr(F::InvalidField, "state.kind")),
    }
}

fn validate_comparison_targets_shape(
    comparison_targets: &[TargetComparisonFact],
    expected_targets: &[BoundedText],
    has_statement: bool,
) -> Res<()> {
    if comparison_targets
        .iter()
        .all(|f| matches!(f, TargetComparisonFact::Unavailable { .. }))
    {
        return Ok(());
    }
    req(has_statement, F::InconsistentFlags)?;
    if comparison_targets
        .iter()
        .all(|f| matches!(f, TargetComparisonFact::Match { .. }))
    {
        return Ok(());
    }
    let mut mismatch: Option<(usize, CompareMismatchKind)> = None;
    for (index, fact) in comparison_targets.iter().enumerate() {
        match fact {
            TargetComparisonFact::Mismatch { kind, .. } => {
                req(mismatch.is_none(), F::InconsistentFlags)?;
                mismatch = Some((index, *kind));
            }
            TargetComparisonFact::AbortedBySiblingFailure { .. } => {}
            TargetComparisonFact::Match { .. } | TargetComparisonFact::Unavailable { .. } => {
                return Err(ferr(F::InconsistentFlags, "mixed comparison_targets shape"));
            }
        }
    }
    let Some((failing_index, expected_kind)) = mismatch else {
        return Err(ferr(
            F::InconsistentFlags,
            "aborted_by_sibling_failure without mismatch",
        ));
    };
    let expected_target = &expected_targets[failing_index];
    for fact in comparison_targets {
        if let TargetComparisonFact::AbortedBySiblingFailure {
            failing_target_index,
            failing_target,
            failing_kind,
        } = fact
        {
            req(
                *failing_target_index == failing_index
                    && failing_target == expected_target
                    && *failing_kind == expected_kind,
                F::InconsistentFlags,
            )?;
        }
    }
    Ok(())
}

const BOUNDED_KEYS: &str = "entries total_count truncated full_sequence_sha256";

fn finish_bounded<T>(
    o: &mut Obj,
    cap: usize,
    entries: Vec<T>,
    external_truncated: bool,
) -> Res<BoundedList<T>> {
    let total_count = o.u64_field("total_count")?;
    let truncated = o.bool_field("truncated")?;
    let full_sequence_sha256 = o.opt_digest_field("full_sequence_sha256")?;
    req(entries.len() <= cap, F::InvalidField)?;
    let count_overflow = total_count > cap as u64;
    let counts_ok = if count_overflow {
        entries.len() == cap && truncated
    } else {
        entries.len() as u64 == total_count && truncated == external_truncated
    };
    req(
        counts_ok
            && (!external_truncated || truncated)
            && truncated == full_sequence_sha256.is_some(),
        F::InconsistentFlags,
    )?;
    Ok(BoundedList {
        entries,
        total_count,
        truncated,
        full_sequence_sha256,
    })
}

fn parse_bounded<T>(
    val: JsonValue,
    cap: usize,
    parse_entry: impl FnMut(JsonValue) -> Res<T>,
) -> Res<BoundedList<T>> {
    let mut o = obj(val, BOUNDED_KEYS)?;
    let entries = o.map_arr("entries", parse_entry)?;
    finish_bounded(&mut o, cap, entries, false)
}

fn strip_exact_trunc_body(bt: &BoundedText) -> Option<&str> {
    if !bt.is_truncated() {
        return Some(bt.as_str());
    }
    let suffix = format!("\u{2026}[{} more characters]", bt.omitted_chars());
    bt.as_str().strip_suffix(&suffix)
}

fn starts_with_num_segment(s: &str) -> bool {
    let first = s.split('.').next().unwrap_or("");
    is_nat_decimal(first)
}

fn borrow_components(owned: &[OwnedNameComponent]) -> Vec<NameComponent<'_>> {
    owned
        .iter()
        .map(|c| match c {
            OwnedNameComponent::Str(s) => NameComponent::Str(s.as_str()),
            OwnedNameComponent::Num(n) => NameComponent::Num(*n),
        })
        .collect()
}

fn validate_name_pair(
    display: &BoundedText,
    con_ron: &BoundedText,
) -> Res<Option<Vec<OwnedNameComponent>>> {
    if !display.is_truncated() {
        req(!con_ron.is_truncated(), F::InconsistentFlags)?;
        let comps = parse_rendered_display_name(display.as_str())
            .ok_or_else(|| ferr(F::InconsistentFlags, "non-canonical display name"))?;
        let borrowed = borrow_components(&comps);
        let expected_con_ron =
            render_name_con_ron_components_bounded(&borrowed, MAX_RENDERED_NAME_CHARS);
        req(&expected_con_ron == con_ron, F::InconsistentFlags)?;
        return Ok(Some(comps));
    }
    let d_body = strip_exact_trunc_body(display)
        .ok_or_else(|| ferr(F::InconsistentFlags, "missing truncation suffix"))?;
    let c_body = strip_exact_trunc_body(con_ron)
        .ok_or_else(|| ferr(F::InconsistentFlags, "missing truncation suffix"))?;
    let anon_num_match = d_body.strip_prefix("[anonymous].").is_some_and(|rest| {
        !rest.is_empty() && c_body.starts_with(rest) && starts_with_num_segment(c_body)
    });
    let pair_ok = if con_ron.is_truncated() {
        display == con_ron || anon_num_match
    } else {
        anon_num_match
    };
    req(pair_ok, F::InconsistentFlags)?;
    Ok(None)
}

fn axiom_class_matches_name(class: AxiomClass, comps: Option<&[OwnedNameComponent]>) -> bool {
    let Some(owned) = comps else {
        return matches!(
            class,
            AxiomClass::Native
                | AxiomClass::Other {
                    impersonated_standard: false,
                    legacy_native: false,
                }
        );
    };
    let borrowed = borrow_components(owned);
    if borrowed.as_slice() == [NameComponent::Str("sorryAx")] {
        class == AxiomClass::SorryAx
    } else if let Some(std_kind) = match_standard_axiom_name(&borrowed) {
        class == AxiomClass::Standard(std_kind)
            || class
                == AxiomClass::Other {
                    impersonated_standard: true,
                    legacy_native: false,
                }
    } else if has_native_segment(&borrowed) {
        class == AxiomClass::Native
    } else if is_legacy_native_axiom_name(&borrowed) {
        class
            == AxiomClass::Other {
                impersonated_standard: false,
                legacy_native: true,
            }
    } else {
        class
            == AxiomClass::Other {
                impersonated_standard: false,
                legacy_native: false,
            }
    }
}

fn assumption_kind_matches_name(
    kind: AssumptionKind,
    comps: Option<&[OwnedNameComponent]>,
) -> bool {
    let Some(owned) = comps else {
        return true;
    };
    let borrowed = borrow_components(owned);
    if borrowed.as_slice() == [NameComponent::Str("sorryAx")]
        || match_standard_axiom_name(&borrowed).is_some()
        || is_legacy_native_axiom_name(&borrowed)
    {
        return false;
    }
    has_native_segment(&borrowed) == (kind == AssumptionKind::Native)
}

fn req_unique_untruncated<'a>(items: impl IntoIterator<Item = &'a BoundedText>) -> Res<()> {
    let mut seen = HashSet::new();
    for item in items {
        if !item.is_truncated() {
            req(seen.insert(item.as_str()), F::InconsistentFlags)?;
        }
    }
    Ok(())
}

fn parse_proof_analysis(
    val: JsonValue,
    raw_targets: &[String],
    expected_targets: &[BoundedText],
) -> Res<ProofAnalysisOutcome> {
    match kind_of(&val)? {
        "unavailable" => {
            let mut o = obj(val, "kind unavailable_kind note")?;
            let kind = o.enum_field("unavailable_kind", AnalysisUnavailableKind::from_str_name)?;
            Ok(ProofAnalysisOutcome::Unavailable {
                kind,
                note: o.name_field("note")?,
            })
        }
        "computed" => {
            let mut o = obj(val, "kind targets export_non_standard_axioms")?;
            let targets = o.map_arr("targets", parse_target_facts)?;
            req(
                targets.len() == expected_targets.len(),
                F::TargetCountMismatch,
            )?;
            for ((target_facts, expected_name), raw_name) in
                targets.iter().zip(expected_targets).zip(raw_targets)
            {
                req(
                    target_facts.target() == expected_name
                        && target_facts.target_name_sha256() == sha256(raw_name.as_bytes()),
                    F::TargetMismatch,
                )?;
            }
            let mut export_obj = obj(o.take("export_non_standard_axioms")?, BOUNDED_KEYS)?;
            let entries = export_obj.map_arr("entries", |item| {
                let mut e = obj(item, "display_name con_ron_name")?;
                let display_name = e.name_field("display_name")?;
                let con_ron_name = e.name_field("con_ron_name")?;
                validate_name_pair(&display_name, &con_ron_name)?;
                Ok(ExportNonStandardAxiomEntry {
                    display_name,
                    con_ron_name,
                })
            })?;
            req_unique_untruncated(entries.iter().map(|e| &e.display_name))?;
            req_unique_untruncated(entries.iter().map(|e| &e.con_ron_name))?;
            let any_name_truncated = entries
                .iter()
                .any(|e| e.display_name.is_truncated() || e.con_ron_name.is_truncated());
            let export_non_standard_axioms = finish_bounded(
                &mut export_obj,
                MAX_EXPORT_NON_STANDARD_AXIOMS,
                entries,
                any_name_truncated,
            )?;
            let mut all_std = BTreeSet::new();
            let mut all_imp = HashSet::new();
            for target_facts in &targets {
                let target_ns = u64::from(target_facts.has_sorry_ax())
                    .saturating_add(target_facts.impersonated_standard_con_ron_names().len() as u64)
                    .saturating_add(target_facts.legacy_native_con_ron_names().len() as u64)
                    .saturating_add(target_facts.assumptions().total_count());
                req(
                    target_ns <= export_non_standard_axioms.total_count(),
                    F::InconsistentFlags,
                )?;
                for &std_kind in target_facts.standard_axioms_used() {
                    all_std.insert(std_kind);
                }
                for name in target_facts.impersonated_standard_con_ron_names() {
                    all_imp.insert(name.as_str());
                }
            }
            for &std_kind in &all_std {
                req(!all_imp.contains(std_kind.as_str()), F::InconsistentFlags)?;
            }
            if !export_non_standard_axioms.is_truncated() {
                let export_names: HashSet<&str> = export_non_standard_axioms
                    .entries()
                    .iter()
                    .map(|e| e.con_ron_name.as_str())
                    .collect();
                for &std_kind in &all_std {
                    req(
                        !export_names.contains(std_kind.as_str()),
                        F::InconsistentFlags,
                    )?;
                }
                for target_facts in &targets {
                    if target_facts.has_sorry_ax() {
                        req(export_names.contains("sorryAx"), F::InconsistentFlags)?;
                    }
                    for entry in target_facts.assumptions().entries() {
                        if !entry.con_ron_name().is_truncated() {
                            req(
                                export_names.contains(entry.con_ron_name().as_str()),
                                F::InconsistentFlags,
                            )?;
                        }
                    }
                    for name in target_facts
                        .impersonated_standard_con_ron_names()
                        .iter()
                        .chain(target_facts.legacy_native_con_ron_names().iter())
                    {
                        if !name.is_truncated() {
                            req(export_names.contains(name.as_str()), F::InconsistentFlags)?;
                        }
                    }
                }
            }
            Ok(ProofAnalysisOutcome::Computed {
                targets,
                export_non_standard_axioms,
            })
        }
        _ => Err(ferr(F::InvalidField, "proof_analysis.kind")),
    }
}

fn parse_axiom_class(val: JsonValue) -> Res<AxiomClass> {
    match kind_of(&val)? {
        "standard" => {
            let kind = obj(val, "kind standard")?
                .enum_field("standard", StandardAxiomKind::from_str_name)?;
            Ok(AxiomClass::Standard(kind))
        }
        "sorry_ax" => {
            obj(val, "kind")?;
            Ok(AxiomClass::SorryAx)
        }
        "native" => {
            obj(val, "kind")?;
            Ok(AxiomClass::Native)
        }
        "other" => {
            let mut o = obj(val, "kind impersonated_standard legacy_native")?;
            let impersonated_standard = o.bool_field("impersonated_standard")?;
            let legacy_native = o.bool_field("legacy_native")?;
            req(
                !(impersonated_standard && legacy_native),
                F::InconsistentFlags,
            )?;
            Ok(AxiomClass::Other {
                impersonated_standard,
                legacy_native,
            })
        }
        _ => Err(ferr(F::InvalidField, "axiom.class")),
    }
}

fn parse_axiom_fact(val: JsonValue) -> Res<AxiomFact> {
    let mut o = obj(val, "name con_ron_name class canonical_digest")?;
    let name = o.name_field("name")?;
    let con_ron_name = o.name_field("con_ron_name")?;
    let comps = validate_name_pair(&name, &con_ron_name)?;
    let class = parse_axiom_class(o.take("class")?)?;
    req(
        axiom_class_matches_name(class, comps.as_deref()),
        F::InconsistentFlags,
    )?;
    let canonical_digest = o.opt_digest_field("canonical_digest")?;
    let digest_ok = match class {
        AxiomClass::SorryAx => canonical_digest.is_none(),
        AxiomClass::Standard(kind) => {
            canonical_digest == Some(expected_standard_axiom_digest(kind))
        }
        AxiomClass::Native | AxiomClass::Other { .. } => canonical_digest.is_some(),
    };
    req(digest_ok, F::InconsistentFlags)?;
    Ok(AxiomFact {
        name,
        con_ron_name,
        class,
        canonical_digest,
    })
}

const TARGET_KEYS: &str = concat!(
    "target target_name_sha256 standard_axioms_used has_sorry_ax has_impersonated_standard ",
    "has_legacy_native has_native has_custom_other ",
    "impersonated_standard_con_ron_names legacy_native_con_ron_names ",
    "axioms assumptions sorry_direct_users"
);
const ASSUMP_KEYS: &str = "entries total_count truncated any_name_truncated full_sequence_sha256";

fn validate_strict_allowlist(
    names: &[BoundedText],
    has_flag: bool,
    allowed: impl Fn(&str) -> bool,
) -> Res<HashSet<&str>> {
    req(
        names.len() <= 3 && (!names.is_empty()) == has_flag,
        F::InconsistentFlags,
    )?;
    req(
        names
            .iter()
            .all(|n| !n.is_truncated() && allowed(n.as_str()))
            && names.windows(2).all(|w| w[0].as_str() < w[1].as_str()),
        F::InconsistentFlags,
    )?;
    Ok(names.iter().map(BoundedText::as_str).collect())
}

fn parse_target_facts(val: JsonValue) -> Res<TargetAxiomFacts> {
    let mut o = obj(val, TARGET_KEYS)?;
    let target = o.name_field("target")?;
    let target_name_sha256 = o.digest_field("target_name_sha256")?;
    let mut standard_axioms_used = BTreeSet::new();
    for raw_name in o.map_arr("standard_axioms_used", parse_str_val)? {
        let kind = StandardAxiomKind::from_str_name(&raw_name)
            .ok_or_else(|| ferr(F::InvalidField, "standard_axioms_used"))?;
        req(standard_axioms_used.insert(kind), F::InvalidField)?;
    }

    let has_sorry_ax = o.bool_field("has_sorry_ax")?;
    let has_impersonated_standard = o.bool_field("has_impersonated_standard")?;
    let has_legacy_native = o.bool_field("has_legacy_native")?;
    let has_native = o.bool_field("has_native")?;
    let has_custom_other = o.bool_field("has_custom_other")?;
    let impersonated_standard_con_ron_names =
        o.map_arr("impersonated_standard_con_ron_names", parse_name_val)?;
    let legacy_native_con_ron_names = o.map_arr("legacy_native_con_ron_names", parse_name_val)?;
    let imp_set = validate_strict_allowlist(
        &impersonated_standard_con_ron_names,
        has_impersonated_standard,
        |s| StandardAxiomKind::from_str_name(s).is_some(),
    )?;
    let leg_set =
        validate_strict_allowlist(&legacy_native_con_ron_names, has_legacy_native, |s| {
            parse_rendered_display_name(s)
                .is_some_and(|c| is_legacy_native_axiom_name(&borrow_components(&c)))
        })?;
    for kind in &standard_axioms_used {
        req(!imp_set.contains(kind.as_str()), F::InconsistentFlags)?;
    }

    let axioms = parse_bounded(o.take("axioms")?, MAX_AXIOMS_PER_TARGET, parse_axiom_fact)?;
    req_unique_untruncated(axioms.entries.iter().map(|e| &e.name))?;
    req_unique_untruncated(axioms.entries.iter().map(|e| &e.con_ron_name))?;
    let mut assump_obj = obj(o.take("assumptions")?, ASSUMP_KEYS)?;
    let any_name_truncated = assump_obj.bool_field("any_name_truncated")?;
    let assump_entries = assump_obj.map_arr("entries", |item| {
        let mut eo = obj(item, "name con_ron_name kind canonical_digest")?;
        let name = eo.name_field("name")?;
        let con_ron_name = eo.name_field("con_ron_name")?;
        let comps = validate_name_pair(&name, &con_ron_name)?;
        let kind = eo.enum_field("kind", AssumptionKind::from_str_name)?;
        req(
            assumption_kind_matches_name(kind, comps.as_deref()),
            F::InconsistentFlags,
        )?;
        let canonical_digest = eo.digest_field("canonical_digest")?;
        req(
            any_name_truncated || !(name.is_truncated() || con_ron_name.is_truncated()),
            F::InconsistentFlags,
        )?;
        Ok(AssumptionFact {
            name,
            con_ron_name,
            kind,
            canonical_digest,
        })
    })?;
    req_unique_untruncated(assump_entries.iter().map(|e| &e.name))?;
    req_unique_untruncated(assump_entries.iter().map(|e| &e.con_ron_name))?;
    let inner_assumptions = finish_bounded(
        &mut assump_obj,
        MAX_ASSUMPTIONS_PER_TARGET,
        assump_entries,
        false,
    )?;
    let sorry_direct_users = parse_bounded(
        o.take("sorry_direct_users")?,
        MAX_SORRY_USERS_PER_TARGET,
        parse_name_val,
    )?;
    req_unique_untruncated(sorry_direct_users.entries.iter())?;

    let mut seen_std = BTreeSet::new();
    let mut seen_imp_names = HashSet::new();
    let mut seen_leg_names = HashSet::new();
    let mut seen_sorry = false;
    let mut projected = Vec::new();
    for entry in &axioms.entries {
        match entry.class {
            AxiomClass::Standard(kind) => {
                seen_std.insert(kind);
            }
            AxiomClass::SorryAx => seen_sorry = true,
            AxiomClass::Native => projected.push((entry, AssumptionKind::Native)),
            AxiomClass::Other {
                impersonated_standard: true,
                ..
            } => {
                req(
                    imp_set.contains(entry.con_ron_name.as_str()),
                    F::InconsistentFlags,
                )?;
                seen_imp_names.insert(entry.con_ron_name.as_str());
            }
            AxiomClass::Other {
                legacy_native: true,
                ..
            } => {
                req(
                    leg_set.contains(entry.con_ron_name.as_str()),
                    F::InconsistentFlags,
                )?;
                seen_leg_names.insert(entry.con_ron_name.as_str());
            }
            AxiomClass::Other {
                impersonated_standard: false,
                legacy_native: false,
            } => projected.push((entry, AssumptionKind::Custom)),
        }
    }
    req(
        projected.len() <= inner_assumptions.entries.len(),
        F::InconsistentFlags,
    )?;
    if !axioms.truncated {
        req(
            projected.len() == inner_assumptions.entries.len()
                && !inner_assumptions.truncated
                && seen_imp_names == imp_set
                && seen_leg_names == leg_set,
            F::InconsistentFlags,
        )?;
    }
    for ((ax, expected_kind), asmp) in projected.iter().zip(&inner_assumptions.entries) {
        req(
            ax.name == asmp.name
                && ax.con_ron_name == asmp.con_ron_name
                && *expected_kind == asmp.kind
                && ax.canonical_digest == Some(asmp.canonical_digest),
            F::InconsistentFlags,
        )?;
    }
    let expected_axiom_total = (standard_axioms_used.len() as u64)
        .checked_add(u64::from(has_sorry_ax))
        .and_then(|v| v.checked_add(impersonated_standard_con_ron_names.len() as u64))
        .and_then(|v| v.checked_add(legacy_native_con_ron_names.len() as u64))
        .and_then(|v| v.checked_add(inner_assumptions.total_count));

    let as_nat = inner_assumptions
        .entries
        .iter()
        .any(|e| e.kind == AssumptionKind::Native);
    let as_cus = inner_assumptions
        .entries
        .iter()
        .any(|e| e.kind == AssumptionKind::Custom);
    let as_name_trunc = inner_assumptions
        .entries
        .iter()
        .any(|e| e.name.is_truncated() || e.con_ron_name.is_truncated());

    let flags_consistent = expected_axiom_total == Some(axioms.total_count)
        && inner_assumptions.total_count <= axioms.total_count
        && seen_std.is_subset(&standard_axioms_used)
        && (!seen_sorry || has_sorry_ax)
        && (axioms.truncated || (seen_std == standard_axioms_used && seen_sorry == has_sorry_ax))
        && (!as_nat || has_native)
        && (!as_cus || has_custom_other)
        && (inner_assumptions.truncated
            || (as_nat == has_native
                && as_cus == has_custom_other
                && as_name_trunc == any_name_truncated))
        && (!inner_assumptions.truncated || has_native || has_custom_other)
        && (has_sorry_ax || sorry_direct_users.total_count == 0);
    req(flags_consistent, F::InconsistentFlags)?;

    Ok(TargetAxiomFacts {
        target,
        target_name_sha256,
        standard_axioms_used,
        has_sorry_ax,
        has_impersonated_standard,
        has_legacy_native,
        has_native,
        has_custom_other,
        impersonated_standard_con_ron_names,
        legacy_native_con_ron_names,
        axioms,
        assumptions: BoundedAssumptionList {
            inner: inner_assumptions,
            any_name_truncated,
        },
        sorry_direct_users,
    })
}

fn parse_comparison_fact(val: JsonValue) -> Res<TargetComparisonFact> {
    match kind_of(&val)? {
        "match" => {
            let mut o = obj(
                val,
                "kind proposition_text target_type_digest compared_dep_count",
            )?;
            Ok(TargetComparisonFact::Match {
                proposition_text: parse_bounded_text(
                    o.take("proposition_text")?,
                    MAX_RENDERED_PROPOSITION_CHARS,
                    false,
                )?,
                target_type_digest: o.digest_field("target_type_digest")?,
                compared_dep_count: o.u64_field("compared_dep_count")?,
            })
        }
        "mismatch" => {
            let mut o = obj(val, "kind mismatch_kind subject note")?;
            Ok(TargetComparisonFact::Mismatch {
                kind: o.enum_field("mismatch_kind", CompareMismatchKind::from_str_name)?,
                subject: o.opt_field("subject", parse_name_val)?,
                note: o.name_field("note")?,
            })
        }
        "aborted_by_sibling_failure" => {
            let mut o = obj(val, "kind failing_target_index failing_target failing_kind")?;
            let failing_target_index = usize::try_from(o.u64_field("failing_target_index")?)
                .map_err(|_| ferr(F::InvalidField, "failing_target_index"))?;
            Ok(TargetComparisonFact::AbortedBySiblingFailure {
                failing_target_index,
                failing_target: o.name_field("failing_target")?,
                failing_kind: o.enum_field("failing_kind", CompareMismatchKind::from_str_name)?,
            })
        }
        "unavailable" => {
            let mut o = obj(val, "kind unavailable_kind note")?;
            Ok(TargetComparisonFact::Unavailable {
                kind: o.enum_field("unavailable_kind", CompareUnavailableKind::from_str_name)?,
                note: o.name_field("note")?,
            })
        }
        _ => Err(ferr(F::InvalidField, "comparison.kind")),
    }
}
