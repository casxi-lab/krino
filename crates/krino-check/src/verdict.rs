//! Exhaustive acceptance combination table, anchored `con-ron` decline-stderr
//! parser, closed reason enums, and unforgeable live verdict types separated
//! from deserializable stored verdicts.
//!
//! Live acceptance outcomes ([`MetToken`], [`RelativeToken`],
//! [`TargetEvaluation`], and [`AcceptanceEvaluation`]) keep all fields private
//! and are minted exclusively by [`evaluate_acceptance`]. Deserialized check
//! records use [`StoredTargetAcceptance`] and [`StoredOverallAcceptance`],
//! which intentionally offer no conversion back into live tokens.

use std::cmp::Ordering;
use std::collections::BTreeSet;
use std::error::Error;
use std::fmt;

use crate::analyze::StandardAxiomKind;
use crate::checker::CombinedVerdict;
use crate::facts::{
    AnalysisFacts, AnalysisRunState, AnalysisUnavailableKind, AssumptionFact, AssumptionKind,
    BoundedExportNonStandardAxioms, CompareMismatchKind, CompareUnavailableKind, DualCheckFacts,
    DualCheckRunState, ExecutionPlatform, ProofAnalysisOutcome, SealBinding, TargetAxiomFacts,
    TargetComparisonFact,
};
use crate::policy::ResolvedPolicy;
use crate::render::BoundedText;
use crate::sha256::Digest;

const DECLINED_PREFIX: &str = "con-ron: declined: ";
const NON_STD_PREFIX: &str = "con-ron: declined: non-standard axiom (";
const NON_STD_MID: &str = "; con-leche does not support such axioms at the moment ";
const TACTIC_PREFIX: &str = "), apparently added by the `";
const TACTIC_SUFFIX: &str = "` tactic";
const SORRY_PREFIX: &str = "con-ron: declined: use of the sorryAx axiom in ";
const SHAPE_PREFIX: &str = "con-ron: declined: standard axiom shape mismatch [at axiom ";

/// Parsed outcome of inspecting `con-ron` stderr on a `CombinedVerdict::Declined` run.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ConRonDeclineParsed {
    NonStandardAxiom {
        con_ron_name: String,
        tactic: Option<String>,
    },
    SorryAxUse {
        decl: String,
    },
    StandardAxiomShapeMismatch {
        con_ron_name: String,
    },
    Truncated,
    Unrecognized,
}

fn is_ascii_digits(text: &str) -> bool {
    !text.is_empty() && text.bytes().all(|b| b.is_ascii_digit())
}

fn split_fold_position(bracketed: &str) -> Option<&str> {
    let (before_fold, digits) = bracketed
        .strip_suffix(']')?
        .rsplit_once(", fold position ")?;
    is_ascii_digits(digits).then_some(before_fold)
}

fn strip_con_ron_mode_timing_suffix(line: &str) -> Option<&str> {
    let (before_dot, frac) = line.strip_suffix('s')?.rsplit_once('.')?;
    if frac.len() != 3 || !is_ascii_digits(frac) {
        return None;
    }
    let (body, secs) = before_dot.rsplit_once(" (--verified) t=")?;
    is_ascii_digits(secs).then_some(body)
}

fn parse_non_standard_line(body: &str) -> Option<ConRonDeclineParsed> {
    let (left, right) = body
        .strip_prefix(NON_STD_PREFIX)?
        .rsplit_once(NON_STD_MID)?;
    let loc_name = if let Some(digits) = right
        .strip_prefix("[at fold position ")
        .and_then(|s| s.strip_suffix(']'))
    {
        is_ascii_digits(digits).then_some(None)?
    } else {
        let name = split_fold_position(right.strip_prefix("[at axiom ")?)?;
        (!name.is_empty()).then_some(Some(name))?
    };
    let (name, tactic) = match left.strip_suffix(TACTIC_SUFFIX) {
        Some(without_suffix) => {
            let (name, tac) = without_suffix.rsplit_once(TACTIC_PREFIX)?;
            (!tac.is_empty()).then_some((name, Some(tac.to_string())))?
        }
        None => (left.strip_suffix(')')?, None),
    };
    if name.is_empty() || loc_name.is_some_and(|loc| loc != name) {
        return None;
    }
    Some(ConRonDeclineParsed::NonStandardAxiom {
        con_ron_name: name.to_string(),
        tactic,
    })
}

fn parse_sorry_line(body: &str) -> Option<ConRonDeclineParsed> {
    let rest = body.strip_prefix(SORRY_PREFIX)?;
    if let Some((before_loc, digits)) = rest.strip_suffix(']')?.rsplit_once(" [at fold position ")
        && is_ascii_digits(digits)
    {
        let (where_part, decl) = before_loc.split_once(" of ")?;
        return (!where_part.is_empty() && !decl.is_empty()).then(|| {
            ConRonDeclineParsed::SorryAxUse {
                decl: decl.to_string(),
            }
        });
    }
    let before_fold = split_fold_position(rest)?;
    const KINDS: &[&str] = &[
        " [at axiom ",
        " [at def ",
        " [at theorem ",
        " [at opaque ",
        " [at inductive ",
        " [at quot ",
    ];
    KINDS.iter().find_map(|marker| {
        let (before_loc, loc_decl) = before_fold.rsplit_once(marker)?;
        let (where_part, decl) = before_loc.split_once(" of ")?;
        (!loc_decl.is_empty() && !where_part.is_empty() && decl == loc_decl).then(|| {
            ConRonDeclineParsed::SorryAxUse {
                decl: decl.to_string(),
            }
        })
    })
}

/// Parses `con-ron@45af676e` stderr for an exact anchored decline line ending
/// with ` (--verified) t=<digits>.<3 digits>s`.
pub fn parse_con_ron_decline_stderr(stderr: &str, truncated: bool) -> ConRonDeclineParsed {
    if truncated {
        return ConRonDeclineParsed::Truncated;
    }
    let trimmed = stderr.strip_suffix('\n').unwrap_or(stderr);
    let mut declined_lines = trimmed
        .split('\n')
        .filter(|line| line.starts_with(DECLINED_PREFIX));
    let (Some(line), None) = (declined_lines.next(), declined_lines.next()) else {
        return ConRonDeclineParsed::Unrecognized;
    };
    let Some(body) = strip_con_ron_mode_timing_suffix(line) else {
        return ConRonDeclineParsed::Unrecognized;
    };
    let parse_shape = || {
        split_fold_position(body.strip_prefix(SHAPE_PREFIX)?)
            .filter(|name| !name.is_empty())
            .map(|name| ConRonDeclineParsed::StandardAxiomShapeMismatch {
                con_ron_name: name.to_string(),
            })
    };
    parse_non_standard_line(body)
        .or_else(|| parse_sorry_line(body))
        .or_else(parse_shape)
        .unwrap_or(ConRonDeclineParsed::Unrecognized)
}

define_str_enum!(
    "Closed set of eight reasons a target could not be evaluated.",
    NotEvaluatedReason,
    ALL_NOT_EVALUATED_REASONS,
    8,
    {
        SealInvalidated => "seal_invalidated",
        CheckerExecutionError => "checker_execution_error",
        AnalysisResourceExhausted => "analysis_resource_exhausted",
        MemoryLimitUnenforcedForLargeExport => "memory_limit_unenforced_for_large_export",
        AnalysisResultTooLarge => "analysis_result_too_large",
        AnalysisUnavailable => "analysis_unavailable",
        ComparisonAbortedBySiblingFailure => "comparison_aborted_by_sibling_failure",
        ComparisonUnavailable => "comparison_unavailable",
    }
);

impl NotEvaluatedReason {
    /// Returns `true` iff `self` is [`NotEvaluatedReason::AnalysisResourceExhausted`].
    pub const fn is_resource_exhausted(self) -> bool {
        match self {
            Self::AnalysisResourceExhausted => true,
            Self::SealInvalidated
            | Self::CheckerExecutionError
            | Self::MemoryLimitUnenforcedForLargeExport
            | Self::AnalysisResultTooLarge
            | Self::AnalysisUnavailable
            | Self::ComparisonAbortedBySiblingFailure
            | Self::ComparisonUnavailable => false,
        }
    }
}

/// Closed set of 16 reasons a target did not meet policy (strict priority `1..=16`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum NotMetReason {
    CheckerRejected,
    CheckerNotAccepted,
    CheckerResourceExhausted,
    UnpinnedChecker,
    StatementMismatch(CompareMismatchKind),
    PlatformNotSatisfied,
    SorryAxPresent,
    ImpersonatedStandardAxiom,
    LegacyNativeAxiom,
    DisallowedStandardAxiom(StandardAxiomKind),
    NativeAxiomPresent,
    CustomAxiomPresent,
    AssumptionsIncomplete,
    RelativeDisallowedByPolicy,
    ExportDeclinedByOtherDeclaration,
    CheckerDeclined,
}

impl fmt::Display for NotMetReason {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::StatementMismatch(kind) => {
                return write!(f, "statement_mismatch({})", kind.as_str());
            }
            Self::DisallowedStandardAxiom(kind) => {
                return write!(f, "disallowed_standard_axiom({})", kind.as_str());
            }
            Self::CheckerRejected => "checker_rejected",
            Self::CheckerNotAccepted => "checker_not_accepted",
            Self::CheckerResourceExhausted => "checker_resource_exhausted",
            Self::UnpinnedChecker => "unpinned_checker",
            Self::PlatformNotSatisfied => "platform_not_satisfied",
            Self::SorryAxPresent => "sorry_ax_present",
            Self::ImpersonatedStandardAxiom => "impersonated_standard_axiom",
            Self::LegacyNativeAxiom => "legacy_native_axiom",
            Self::NativeAxiomPresent => "native_axiom_present",
            Self::CustomAxiomPresent => "custom_axiom_present",
            Self::AssumptionsIncomplete => "assumptions_incomplete",
            Self::RelativeDisallowedByPolicy => "relative_disallowed_by_policy",
            Self::ExportDeclinedByOtherDeclaration => "export_declined_by_other_declaration",
            Self::CheckerDeclined => "checker_declined",
        })
    }
}

/// Unforgeable token witnessing that an acceptance policy was met in live
/// evaluation.
///
/// ```compile_fail,E0451
/// use krino_check::verdict::MetToken;
///
/// let _forged = MetToken { _sealed: () };
/// ```
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct MetToken {
    _sealed: (),
}

/// One complete, non-truncated relative assumption carried by [`RelativeToken`].
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct RelativeAssumption {
    name: BoundedText,
    con_ron_name: BoundedText,
    kind: AssumptionKind,
    canonical_digest: Digest,
}

impl RelativeAssumption {
    fn from_fact(fact: &AssumptionFact) -> Self {
        Self {
            name: fact.name().clone(),
            con_ron_name: fact.con_ron_name().clone(),
            kind: fact.kind(),
            canonical_digest: fact.canonical_digest(),
        }
    }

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

    fn to_stored(&self) -> StoredRelativeAssumption {
        StoredRelativeAssumption {
            name: self.name.as_str().to_string(),
            name_truncated: self.name.is_truncated(),
            kind: self.kind,
            canonical_digest: self.canonical_digest,
        }
    }
}

impl Ord for RelativeAssumption {
    fn cmp(&self, other: &Self) -> Ordering {
        (
            self.name.as_str(),
            self.con_ron_name.as_str(),
            self.kind,
            self.canonical_digest,
        )
            .cmp(&(
                other.name.as_str(),
                other.con_ron_name.as_str(),
                other.kind,
                other.canonical_digest,
            ))
    }
}

impl PartialOrd for RelativeAssumption {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

/// Unforgeable token witnessing that a target holds relative to an explicit,
/// complete set of non-standard assumptions under a policy with
/// `admit_relative = true`.
///
/// ```compile_fail,E0451
/// use krino_check::verdict::RelativeToken;
///
/// let _forged = RelativeToken {
///     assumptions: Vec::new(),
/// };
/// ```
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct RelativeToken {
    assumptions: Vec<RelativeAssumption>,
}

impl RelativeToken {
    pub fn assumptions(&self) -> &[RelativeAssumption] {
        &self.assumptions
    }
}

fn stored_assumptions(token: &RelativeToken) -> Vec<StoredRelativeAssumption> {
    token
        .assumptions()
        .iter()
        .map(RelativeAssumption::to_stored)
        .collect()
}

/// Live per-target acceptance outcome produced by [`evaluate_acceptance`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TargetAcceptance {
    Met(MetToken),
    HoldsRelativeTo(RelativeToken),
    NotMet {
        reasons: Vec<NotMetReason>,
    },
    NotEvaluated {
        reason: NotEvaluatedReason,
        resource_exhausted: bool,
    },
}

impl TargetAcceptance {
    /// One-way projection into a deserializable [`StoredTargetAcceptance`].
    pub fn to_stored(&self) -> StoredTargetAcceptance {
        match self {
            Self::Met(_) => StoredTargetAcceptance::Met,
            Self::HoldsRelativeTo(token) => StoredTargetAcceptance::HoldsRelativeTo {
                assumptions: stored_assumptions(token),
            },
            Self::NotMet { reasons } => StoredTargetAcceptance::NotMet {
                reasons: reasons.clone(),
            },
            Self::NotEvaluated {
                reason,
                resource_exhausted,
            } => StoredTargetAcceptance::NotEvaluated {
                reason: *reason,
                resource_exhausted: *resource_exhausted,
            },
        }
    }
}

/// Live multi-target overall acceptance outcome (`NotMet > NotEvaluated > HoldsRelativeTo > Met`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum OverallAcceptance {
    Met(MetToken),
    HoldsRelativeTo(RelativeToken),
    NotMet,
    NotEvaluated { resource_exhausted: bool },
}

impl OverallAcceptance {
    /// One-way projection into a deserializable [`StoredOverallAcceptance`].
    pub fn to_stored(&self) -> StoredOverallAcceptance {
        match self {
            Self::Met(_) => StoredOverallAcceptance::Met,
            Self::HoldsRelativeTo(token) => StoredOverallAcceptance::HoldsRelativeTo {
                assumptions: stored_assumptions(token),
            },
            Self::NotMet => StoredOverallAcceptance::NotMet,
            Self::NotEvaluated { resource_exhausted } => StoredOverallAcceptance::NotEvaluated {
                resource_exhausted: *resource_exhausted,
            },
        }
    }
}

/// Deserializable stored representation of one relative assumption.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct StoredRelativeAssumption {
    pub name: String,
    pub name_truncated: bool,
    pub kind: AssumptionKind,
    pub canonical_digest: Digest,
}

/// Deserializable stored representation of a per-target verdict (no conversion
/// back into [`TargetAcceptance`] or live tokens).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum StoredTargetAcceptance {
    Met,
    HoldsRelativeTo {
        assumptions: Vec<StoredRelativeAssumption>,
    },
    NotMet {
        reasons: Vec<NotMetReason>,
    },
    NotEvaluated {
        reason: NotEvaluatedReason,
        resource_exhausted: bool,
    },
}

/// Deserializable stored representation of an overall multi-target verdict (no
/// conversion back into [`OverallAcceptance`] or live tokens).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum StoredOverallAcceptance {
    Met,
    HoldsRelativeTo {
        assumptions: Vec<StoredRelativeAssumption>,
    },
    NotMet,
    NotEvaluated {
        resource_exhausted: bool,
    },
}

/// Live evaluation result for a single target theorem.
///
/// ```compile_fail,E0451
/// use krino_check::verdict::{NotEvaluatedReason, TargetAcceptance, TargetEvaluation};
///
/// let _forged = TargetEvaluation {
///     target: "T".into(),
///     acceptance: TargetAcceptance::NotEvaluated {
///         reason: NotEvaluatedReason::SealInvalidated,
///         resource_exhausted: false,
///     },
///     checker_analyzer_discrepancy: false,
/// };
/// ```
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TargetEvaluation {
    target: String,
    acceptance: TargetAcceptance,
    checker_analyzer_discrepancy: bool,
}

impl TargetEvaluation {
    pub fn target(&self) -> &str {
        &self.target
    }
    pub fn acceptance(&self) -> &TargetAcceptance {
        &self.acceptance
    }
    pub const fn checker_analyzer_discrepancy(&self) -> bool {
        self.checker_analyzer_discrepancy
    }
}

/// Complete live acceptance evaluation produced exclusively by
/// [`evaluate_acceptance`].
///
/// ```compile_fail,E0451
/// use krino_check::facts::{ExecutionPlatform, SealBinding};
/// use krino_check::sha256::sha256;
/// use krino_check::verdict::{AcceptanceEvaluation, OverallAcceptance};
///
/// let binding = SealBinding::new(sha256(b"s"), sha256(b"p"), None, vec!["T".into()]).unwrap();
/// let _forged = AcceptanceEvaluation {
///     policy_name: "krino.default".into(),
///     policy_version: 0,
///     policy_digest: sha256(b"d"),
///     seal_binding: binding,
///     platform: ExecutionPlatform::HostUnisolated,
///     checker_disagreement: false,
///     retryable_with_larger_budget: false,
///     checker_analyzer_discrepancy: false,
///     targets: Vec::new(),
///     overall: OverallAcceptance::NotMet,
/// };
/// ```
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AcceptanceEvaluation {
    policy_name: String,
    policy_version: u32,
    policy_digest: Digest,
    seal_binding: SealBinding,
    platform: ExecutionPlatform,
    checker_disagreement: bool,
    retryable_with_larger_budget: bool,
    checker_analyzer_discrepancy: bool,
    targets: Vec<TargetEvaluation>,
    overall: OverallAcceptance,
}

impl AcceptanceEvaluation {
    pub fn policy_name(&self) -> &str {
        &self.policy_name
    }
    pub const fn policy_version(&self) -> u32 {
        self.policy_version
    }
    pub const fn policy_digest(&self) -> Digest {
        self.policy_digest
    }
    pub fn seal_binding(&self) -> &SealBinding {
        &self.seal_binding
    }
    pub const fn platform(&self) -> ExecutionPlatform {
        self.platform
    }
    pub const fn checker_disagreement(&self) -> bool {
        self.checker_disagreement
    }
    pub const fn retryable_with_larger_budget(&self) -> bool {
        self.retryable_with_larger_budget
    }
    pub const fn checker_analyzer_discrepancy(&self) -> bool {
        self.checker_analyzer_discrepancy
    }
    pub fn targets(&self) -> &[TargetEvaluation] {
        &self.targets
    }
    pub fn overall(&self) -> &OverallAcceptance {
        &self.overall
    }
}

/// Top-level outcome returned by [`evaluate_acceptance`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum EvaluationOutcome {
    Evaluated(Box<AcceptanceEvaluation>),
    Cancelled,
}

define_unit_enum!(
    "Precondition error returned when inputs to `evaluate_acceptance` disagree.",
    EvaluateError {
        SealMismatch => "seal mismatch",
        EmptyTargets => "empty targets",
        TargetCountMismatch => "target count mismatch",
    }
);

impl Error for EvaluateError {}

macro_rules! map_unavail {
    ($v:expr, $ty:ident, $def:ident; res { $($r:ident),+ }; rest { $($o:ident),+ }) => {
        match $v {
            $( $ty::$r => NotEvaluatedReason::AnalysisResourceExhausted, )+
            $ty::MemoryLimitUnenforcedForLargeExport => {
                NotEvaluatedReason::MemoryLimitUnenforcedForLargeExport
            }
            $ty::ResultTooLarge => NotEvaluatedReason::AnalysisResultTooLarge,
            $( $ty::$o => NotEvaluatedReason::$def, )+
        }
    };
}

const fn map_analysis_unavailable(kind: AnalysisUnavailableKind) -> NotEvaluatedReason {
    map_unavail!(
        kind, AnalysisUnavailableKind, AnalysisUnavailable;
        res { WorkerResourceExhausted };
        rest {
            NotRun, WorkerFailed, EmptyTargets, InvalidTarget, DuplicateTarget,
            MissingTarget, UndeclaredConstant, DuplicateLevelParam,
            UndeclaredLevelParam, ExportLoad
        }
    )
}

const fn map_compare_unavailable(kind: CompareUnavailableKind) -> NotEvaluatedReason {
    map_unavail!(
        kind, CompareUnavailableKind, ComparisonUnavailable;
        res { WorkerResourceExhausted, IndexOverflow };
        rest {
            NotRun, WorkerFailed, EmptyTargets, InvalidTarget, DuplicateTarget,
            TargetListMismatch, MissingStatementExport, MissingTarget,
            DuplicateLevelParam, UndeclaredLevelParam, UndeclaredConstant, ExportLoad
        }
    )
}

const fn pick_unavailable_reason(
    analysis_kind: AnalysisUnavailableKind,
    compare_kind: CompareUnavailableKind,
) -> NotEvaluatedReason {
    let analysis_reason = map_analysis_unavailable(analysis_kind);
    let compare_reason = map_compare_unavailable(compare_kind);
    if !analysis_reason.is_resource_exhausted() && compare_reason.is_resource_exhausted() {
        compare_reason
    } else {
        analysis_reason
    }
}

fn not_evaluated(reason: NotEvaluatedReason) -> TargetAcceptance {
    TargetAcceptance::NotEvaluated {
        reason,
        resource_exhausted: reason.is_resource_exhausted(),
    }
}

fn summarize_and_finish(
    policy: &ResolvedPolicy,
    dual: &DualCheckFacts,
    checker_disagreement: bool,
    retryable_with_larger_budget: bool,
    targets: Vec<TargetEvaluation>,
) -> EvaluationOutcome {
    let mut any_not_met = false;
    let mut any_not_evaluated = false;
    let mut any_not_eval_resource_exhausted = false;
    let mut any_relative = false;
    let mut merged_assumptions = BTreeSet::new();

    for target_eval in &targets {
        match &target_eval.acceptance {
            TargetAcceptance::NotMet { .. } => any_not_met = true,
            TargetAcceptance::NotEvaluated {
                resource_exhausted, ..
            } => {
                any_not_evaluated = true;
                any_not_eval_resource_exhausted |= *resource_exhausted;
            }
            TargetAcceptance::HoldsRelativeTo(token) => {
                any_relative = true;
                merged_assumptions.extend(token.assumptions().iter().cloned());
            }
            TargetAcceptance::Met(_) => {}
        }
    }

    let overall = match (any_not_met, any_not_evaluated, any_relative) {
        (true, _, _) => OverallAcceptance::NotMet,
        (false, true, _) => OverallAcceptance::NotEvaluated {
            resource_exhausted: any_not_eval_resource_exhausted,
        },
        (false, false, true) => OverallAcceptance::HoldsRelativeTo(RelativeToken {
            assumptions: merged_assumptions.into_iter().collect(),
        }),
        (false, false, false) => OverallAcceptance::Met(MetToken { _sealed: () }),
    };

    let any_discrepancy = targets.iter().any(|t| t.checker_analyzer_discrepancy);
    let effective = policy.effective();
    EvaluationOutcome::Evaluated(Box::new(AcceptanceEvaluation {
        policy_name: effective.name.clone(),
        policy_version: effective.version,
        policy_digest: policy.digest(),
        seal_binding: dual.seal_binding().clone(),
        platform: dual.platform(),
        checker_disagreement,
        retryable_with_larger_budget,
        checker_analyzer_discrepancy: any_discrepancy,
        targets,
        overall,
    }))
}

fn push_reason_if(reasons: &mut Vec<NotMetReason>, condition: bool, reason: NotMetReason) {
    if condition {
        reasons.push(reason);
    }
}

fn export_contains_axiom(
    export_non_standard: &BoundedExportNonStandardAxioms,
    con_ron_name: &str,
) -> bool {
    !export_non_standard.is_truncated()
        && export_non_standard
            .entries()
            .iter()
            .any(|entry| entry.con_ron_name().as_str() == con_ron_name)
}

fn has_untruncated_name(names: &[BoundedText], needle: &str) -> bool {
    names
        .iter()
        .any(|entry| !entry.is_truncated() && entry.as_str() == needle)
}

/// Computes `checker_analyzer_discrepancy` independently of whether the target
/// lands in Level 7 (`StatementMismatch`), Level 8 (`ComparisonUnavailable` /
/// `ComparisonAbortedBySiblingFailure`), or Level 9 (`Match`), provided Level 6
/// pin validation passed and proof-side analysis is `Computed`.
fn compute_target_discrepancy(
    verdict_is_accepted: bool,
    parsed_decline: Option<&ConRonDeclineParsed>,
    target_facts: &TargetAxiomFacts,
    export_non_standard: &BoundedExportNonStandardAxioms,
) -> bool {
    if verdict_is_accepted {
        return target_facts.has_sorry_ax()
            || target_facts.has_impersonated_standard()
            || target_facts.has_native()
            || target_facts.has_custom_other();
    }
    if export_non_standard.is_truncated() {
        return false;
    }
    match parsed_decline.expect("Declined path always provides parsed stderr") {
        ConRonDeclineParsed::NonStandardAxiom { con_ron_name, .. }
        | ConRonDeclineParsed::StandardAxiomShapeMismatch { con_ron_name } => {
            !export_contains_axiom(export_non_standard, con_ron_name)
        }
        ConRonDeclineParsed::SorryAxUse { .. } => {
            !export_contains_axiom(export_non_standard, "sorryAx")
        }
        ConRonDeclineParsed::Truncated | ConRonDeclineParsed::Unrecognized => false,
    }
}

fn evaluate_level9_target(
    policy: &ResolvedPolicy,
    platform: ExecutionPlatform,
    verdict_is_accepted: bool,
    parsed_decline: Option<&ConRonDeclineParsed>,
    target_facts: &TargetAxiomFacts,
    export_non_standard: &BoundedExportNonStandardAxioms,
) -> TargetAcceptance {
    let effective = policy.effective();
    let has_sorry = target_facts.has_sorry_ax();
    let has_impersonated = target_facts.has_impersonated_standard();
    let has_legacy_native = target_facts.has_legacy_native();
    let has_native = target_facts.has_native();
    let has_custom = target_facts.has_custom_other();

    let mut reasons = Vec::new();
    push_reason_if(
        &mut reasons,
        !effective.require_platform.satisfied_by(platform),
        NotMetReason::PlatformNotSatisfied,
    );
    push_reason_if(&mut reasons, has_sorry, NotMetReason::SorryAxPresent);
    push_reason_if(
        &mut reasons,
        has_impersonated,
        NotMetReason::ImpersonatedStandardAxiom,
    );
    push_reason_if(
        &mut reasons,
        has_legacy_native,
        NotMetReason::LegacyNativeAxiom,
    );
    for std_kind in [
        StandardAxiomKind::Propext,
        StandardAxiomKind::ClassicalChoice,
        StandardAxiomKind::QuotSound,
    ] {
        push_reason_if(
            &mut reasons,
            target_facts.standard_axioms_used().contains(&std_kind)
                && !effective.allowed_axioms.contains(&std_kind),
            NotMetReason::DisallowedStandardAxiom(std_kind),
        );
    }

    if verdict_is_accepted {
        push_reason_if(&mut reasons, has_native, NotMetReason::NativeAxiomPresent);
        push_reason_if(&mut reasons, has_custom, NotMetReason::CustomAxiomPresent);
        return if reasons.is_empty() {
            TargetAcceptance::Met(MetToken { _sealed: () })
        } else {
            TargetAcceptance::NotMet { reasons }
        };
    }

    let parsed = parsed_decline.expect("Declined path always provides parsed stderr");
    let assumptions = target_facts.assumptions();
    let assumptions_incomplete = assumptions.is_truncated() || assumptions.any_name_truncated();

    // Case (a): NonStandardAxiom matching a non-truncated assumption in this target's closure.
    if let ConRonDeclineParsed::NonStandardAxiom { con_ron_name, .. } = parsed
        && assumptions.entries().iter().any(|entry| {
            !entry.con_ron_name().is_truncated()
                && entry.con_ron_name().as_str() == con_ron_name.as_str()
        })
    {
        if reasons.is_empty() && !assumptions_incomplete && effective.admit_relative {
            let mut relative: Vec<RelativeAssumption> = assumptions
                .entries()
                .iter()
                .map(RelativeAssumption::from_fact)
                .collect();
            relative.sort();
            return TargetAcceptance::HoldsRelativeTo(RelativeToken {
                assumptions: relative,
            });
        }
        push_reason_if(&mut reasons, has_native, NotMetReason::NativeAxiomPresent);
        push_reason_if(&mut reasons, has_custom, NotMetReason::CustomAxiomPresent);
        push_reason_if(
            &mut reasons,
            assumptions_incomplete,
            NotMetReason::AssumptionsIncomplete,
        );
        push_reason_if(
            &mut reasons,
            !effective.admit_relative,
            NotMetReason::RelativeDisallowedByPolicy,
        );
        return TargetAcceptance::NotMet { reasons };
    }

    // Cases (b), (c), (d): target blocker, other declaration in same export, or unattributed decline.
    push_reason_if(&mut reasons, has_native, NotMetReason::NativeAxiomPresent);
    push_reason_if(&mut reasons, has_custom, NotMetReason::CustomAxiomPresent);
    let impersonated_names = target_facts.impersonated_standard_con_ron_names();
    let legacy_names = target_facts.legacy_native_con_ron_names();
    let (matches_target_blocker, matches_other_export_decl) = match parsed {
        ConRonDeclineParsed::SorryAxUse { .. } => (
            has_sorry,
            !has_sorry && export_contains_axiom(export_non_standard, "sorryAx"),
        ),
        ConRonDeclineParsed::StandardAxiomShapeMismatch { con_ron_name } => (
            has_untruncated_name(impersonated_names, con_ron_name),
            export_contains_axiom(export_non_standard, con_ron_name),
        ),
        // The first operand is defensive: on pinned `con-ron`, standard-axiom
        // and legacy-native names are intercepted before `non_std_axiom_msg`,
        // so it only fires on synthetic stderr (preventing misclassification as
        // `ExportDeclinedByOtherDeclaration`). The second operand is the normal
        // path for a real decline caused by another declaration in the export.
        ConRonDeclineParsed::NonStandardAxiom { con_ron_name, .. } => (
            has_untruncated_name(impersonated_names, con_ron_name)
                || has_untruncated_name(legacy_names, con_ron_name),
            !assumptions_incomplete && export_contains_axiom(export_non_standard, con_ron_name),
        ),
        ConRonDeclineParsed::Truncated | ConRonDeclineParsed::Unrecognized => (false, false),
    };
    if !matches_target_blocker {
        reasons.push(if matches_other_export_decl {
            NotMetReason::ExportDeclinedByOtherDeclaration
        } else {
            NotMetReason::CheckerDeclined
        });
    }
    TargetAcceptance::NotMet { reasons }
}

/// Evaluates an acceptance verdict by combining a validated [`ResolvedPolicy`],
/// [`DualCheckFacts`], and [`AnalysisFacts`] through the exhaustive 9-level
/// wildcard-free combination table.
pub fn evaluate_acceptance(
    policy: &ResolvedPolicy,
    dual: &DualCheckFacts,
    analysis: &AnalysisFacts,
) -> Result<EvaluationOutcome, EvaluateError> {
    if dual.seal_binding() != analysis.seal_binding() {
        return Err(EvaluateError::SealMismatch);
    }
    let target_names = dual.seal_binding().targets();
    if target_names.is_empty() {
        return Err(EvaluateError::EmptyTargets);
    }

    let single_not_met = |reason: NotMetReason| TargetAcceptance::NotMet {
        reasons: vec![reason],
    };
    let uniform_evaluation =
        |checker_disagreement: bool, retryable_with_larger_budget: bool, acc: TargetAcceptance| {
            let targets = target_names
                .iter()
                .map(|target| TargetEvaluation {
                    target: target.clone(),
                    acceptance: acc.clone(),
                    checker_analyzer_discrepancy: false,
                })
                .collect();
            Ok(summarize_and_finish(
                policy,
                dual,
                checker_disagreement,
                retryable_with_larger_budget,
                targets,
            ))
        };

    // Levels 1..=3a (exhaustive, wildcard-free).
    let (synthesis, con_ron, leanchecker_paranoid, proof_analysis, comparison_targets) =
        match (dual.state(), analysis.state()) {
            (
                DualCheckRunState::Cancelled,
                AnalysisRunState::Cancelled
                | AnalysisRunState::Invalidated { .. }
                | AnalysisRunState::Completed { .. },
            )
            | (
                DualCheckRunState::Invalidated { .. }
                | DualCheckRunState::RunnerError { .. }
                | DualCheckRunState::Completed { .. },
                AnalysisRunState::Cancelled,
            ) => return Ok(EvaluationOutcome::Cancelled),
            (
                DualCheckRunState::Invalidated { .. },
                AnalysisRunState::Invalidated { .. } | AnalysisRunState::Completed { .. },
            )
            | (
                DualCheckRunState::RunnerError { .. } | DualCheckRunState::Completed { .. },
                AnalysisRunState::Invalidated { .. },
            ) => {
                return uniform_evaluation(
                    false,
                    false,
                    not_evaluated(NotEvaluatedReason::SealInvalidated),
                );
            }
            (DualCheckRunState::RunnerError { .. }, AnalysisRunState::Completed { .. }) => {
                return uniform_evaluation(
                    false,
                    false,
                    not_evaluated(NotEvaluatedReason::CheckerExecutionError),
                );
            }
            (
                DualCheckRunState::Completed {
                    synthesis,
                    con_ron,
                    leanchecker_paranoid,
                },
                AnalysisRunState::Completed {
                    proof_analysis,
                    comparison_targets,
                },
            ) => (
                *synthesis,
                con_ron,
                leanchecker_paranoid,
                proof_analysis,
                comparison_targets,
            ),
        };

    if comparison_targets.len() != target_names.len()
        || matches!(
            proof_analysis,
            ProofAnalysisOutcome::Computed { targets, .. } if targets.len() != target_names.len()
        )
    {
        return Err(EvaluateError::TargetCountMismatch);
    }

    // Levels 3b..=5 (exhaustive over CombinedVerdict).
    let checker_disagreement = synthesis.checker_disagreement();
    let retryable_with_larger_budget = synthesis.retryable_with_larger_budget();
    let verdict_is_accepted = match synthesis.verdict() {
        CombinedVerdict::Error => {
            return uniform_evaluation(
                checker_disagreement,
                retryable_with_larger_budget,
                not_evaluated(NotEvaluatedReason::CheckerExecutionError),
            );
        }
        CombinedVerdict::Rejected => {
            return uniform_evaluation(
                checker_disagreement,
                retryable_with_larger_budget,
                single_not_met(NotMetReason::CheckerRejected),
            );
        }
        CombinedVerdict::NotAccepted => {
            return uniform_evaluation(
                checker_disagreement,
                retryable_with_larger_budget,
                single_not_met(NotMetReason::CheckerNotAccepted),
            );
        }
        CombinedVerdict::ResourceExhausted => {
            return uniform_evaluation(
                checker_disagreement,
                retryable_with_larger_budget,
                single_not_met(NotMetReason::CheckerResourceExhausted),
            );
        }
        CombinedVerdict::Accepted => true,
        CombinedVerdict::Declined => false,
    };

    // Level 6: Both pinned checker binaries must have digest-checked revision & SHA-256.
    if !(con_ron.is_pinned_verified() && leanchecker_paranoid.is_pinned_verified()) {
        return uniform_evaluation(
            checker_disagreement,
            retryable_with_larger_budget,
            single_not_met(NotMetReason::UnpinnedChecker),
        );
    }

    let parsed_decline = (!verdict_is_accepted)
        .then(|| parse_con_ron_decline_stderr(&con_ron.stderr, con_ron.stderr_truncated));
    let platform = dual.platform();

    // Levels 7..=9 per target (exhaustive, wildcard-free).
    // Discrepancy is evaluated independently whenever proof analysis is Computed.
    let mut evaluated_targets = Vec::with_capacity(target_names.len());
    for (index, target_name) in target_names.iter().enumerate() {
        let discrepancy = match proof_analysis {
            ProofAnalysisOutcome::Computed {
                targets: proof_targets,
                export_non_standard_axioms,
            } => compute_target_discrepancy(
                verdict_is_accepted,
                parsed_decline.as_ref(),
                &proof_targets[index],
                export_non_standard_axioms,
            ),
            ProofAnalysisOutcome::Unavailable { .. } => false,
        };
        let acceptance = match (proof_analysis, &comparison_targets[index]) {
            (
                ProofAnalysisOutcome::Computed { .. } | ProofAnalysisOutcome::Unavailable { .. },
                TargetComparisonFact::Mismatch { kind, .. },
            ) => single_not_met(NotMetReason::StatementMismatch(*kind)),
            (
                ProofAnalysisOutcome::Unavailable {
                    kind: analysis_kind,
                    ..
                },
                TargetComparisonFact::Match { .. }
                | TargetComparisonFact::AbortedBySiblingFailure { .. },
            ) => not_evaluated(map_analysis_unavailable(*analysis_kind)),
            (
                ProofAnalysisOutcome::Unavailable {
                    kind: analysis_kind,
                    ..
                },
                TargetComparisonFact::Unavailable {
                    kind: compare_kind, ..
                },
            ) => not_evaluated(pick_unavailable_reason(*analysis_kind, *compare_kind)),
            (
                ProofAnalysisOutcome::Computed { .. },
                TargetComparisonFact::AbortedBySiblingFailure { .. },
            ) => not_evaluated(NotEvaluatedReason::ComparisonAbortedBySiblingFailure),
            (
                ProofAnalysisOutcome::Computed { .. },
                TargetComparisonFact::Unavailable {
                    kind: compare_kind, ..
                },
            ) => not_evaluated(map_compare_unavailable(*compare_kind)),
            (
                ProofAnalysisOutcome::Computed {
                    targets: proof_targets,
                    export_non_standard_axioms,
                },
                TargetComparisonFact::Match { .. },
            ) => evaluate_level9_target(
                policy,
                platform,
                verdict_is_accepted,
                parsed_decline.as_ref(),
                &proof_targets[index],
                export_non_standard_axioms,
            ),
        };
        evaluated_targets.push(TargetEvaluation {
            target: target_name.clone(),
            acceptance,
            checker_analyzer_discrepancy: discrepancy,
        });
    }

    Ok(summarize_and_finish(
        policy,
        dual,
        checker_disagreement,
        retryable_with_larger_budget,
        evaluated_targets,
    ))
}
