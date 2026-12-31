//! Worker roles, two-tier compile execution rights, and external role
//! declaration parsing.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fmt;

/// Execution mode recorded on every job manifest.
#[non_exhaustive]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ExecutionMode {
    /// Host-side simulated execution with no OS or hardware isolation claims.
    HostSimulated,
}

/// Logical role of a worker executing a job.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum WorkerRole {
    /// Elaborates or compiles Lean sources.
    Compile,
    /// Executes a compiled user program.
    Run,
    /// Independently checks an exported proof and may submit a check conclusion.
    Check,
}

impl fmt::Display for WorkerRole {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Compile => f.write_str("compile"),
            Self::Run => f.write_str("run"),
            Self::Check => f.write_str("check"),
        }
    }
}

/// Two-tier execution right granted to a compile worker.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum ExecRight {
    /// No workspace execution right (default for document proof units).
    #[default]
    None,
    /// Workspace execution right (used for Lake projects that require it).
    Workspace,
}

/// Configuration for a [`WorkerRole::Compile`] worker.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct CompileRoleConfig {
    /// Execution right tier granted to the compile worker.
    pub exec_right: ExecRight,
    /// Whether the target unit statically requires workspace execution rights.
    pub requires_exec_right: bool,
}

impl CompileRoleConfig {
    /// Document proof unit default (`ExecRight::None`, `requires_exec_right: false`).
    pub const fn document_default() -> Self {
        Self {
            exec_right: ExecRight::None,
            requires_exec_right: false,
        }
    }

    /// Lake workspace build default (`ExecRight::Workspace`, `requires_exec_right: false`).
    pub const fn lake_workspace() -> Self {
        Self {
            exec_right: ExecRight::Workspace,
            requires_exec_right: false,
        }
    }

    /// Sets the execution right tier granted to this compile worker.
    pub const fn with_exec_right(mut self, right: ExecRight) -> Self {
        self.exec_right = right;
        self
    }

    /// Marks whether this compile job statically requires workspace execution rights.
    pub const fn with_requires_exec_right(mut self, required: bool) -> Self {
        self.requires_exec_right = required;
        self
    }

    /// Returns `true` when the job statically requires ungranted workspace execution rights.
    pub const fn needs_exec_right_before_start(self) -> bool {
        self.requires_exec_right && matches!(self.exec_right, ExecRight::None)
    }
}

/// Configuration for a [`WorkerRole::Run`] worker (never submits conclusions).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct RunRoleConfig {
    _private: (),
}

impl RunRoleConfig {
    /// Creates a default run worker configuration.
    pub const fn new() -> Self {
        Self { _private: () }
    }
}

/// Configuration for a [`WorkerRole::Check`] worker.
///
/// Check workers verify exported proofs and may submit check conclusions, but
/// omit any execution-right field or setter so granting execution rights to a
/// check worker is unrepresentable in the type system.
///
/// ```
/// use krino_job::{
///     CheckRoleConfig, CompileRoleConfig, ExecRight, ExecutionMode, RoleManifest,
///     WorkerRoleConfig,
/// };
///
/// let cfg = CheckRoleConfig::new();
/// assert!(cfg.strict_clean_env());
/// let manifest = RoleManifest::from_config(
///     &WorkerRoleConfig::Check(cfg),
///     ExecutionMode::HostSimulated,
/// );
/// assert!(manifest.may_submit_conclusion());
/// assert_eq!(manifest.exec_right(), None);
///
/// let compile = CompileRoleConfig::document_default().with_exec_right(ExecRight::Workspace);
/// assert_eq!(compile.exec_right, ExecRight::Workspace);
/// ```
///
/// Accessing or assigning an execution-right field on `CheckRoleConfig` fails
/// to compile (expected error code `E0609`):
///
/// ```compile_fail,E0609
/// let mut cfg = krino_job::CheckRoleConfig::new();
/// cfg.exec_right = krino_job::ExecRight::Workspace;
/// ```
///
/// Calling an execution-right setter on `CheckRoleConfig` fails to compile
/// (expected error code `E0599`):
///
/// ```compile_fail,E0599
/// let _ = krino_job::CheckRoleConfig::new()
///     .with_exec_right(krino_job::ExecRight::Workspace);
/// ```
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct CheckRoleConfig {
    strict_clean_env: bool,
}

impl Default for CheckRoleConfig {
    fn default() -> Self {
        Self::new()
    }
}

impl CheckRoleConfig {
    /// Creates a check worker configuration with strict clean-environment
    /// enforcement always enabled.
    pub const fn new() -> Self {
        Self {
            strict_clean_env: true,
        }
    }

    /// Returns whether the check worker requires a clean verification
    /// environment (always `true`).
    pub const fn strict_clean_env(&self) -> bool {
        let Self { strict_clean_env } = *self;
        strict_clean_env
    }
}

/// Typed per-role worker configuration.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum WorkerRoleConfig {
    /// Elaboration or compilation worker.
    Compile(CompileRoleConfig),
    /// Compiled user-program execution worker.
    Run(RunRoleConfig),
    /// Independent proof-checking worker.
    Check(CheckRoleConfig),
}

impl WorkerRoleConfig {
    /// Returns the logical [`WorkerRole`] for this configuration.
    pub const fn role(&self) -> WorkerRole {
        match self {
            Self::Compile(_) => WorkerRole::Compile,
            Self::Run(_) => WorkerRole::Run,
            Self::Check(_) => WorkerRole::Check,
        }
    }

    /// Returns `true` only for [`WorkerRole::Check`].
    pub const fn may_submit_conclusion(&self) -> bool {
        matches!(self, Self::Check(_))
    }

    /// Returns the compile execution right tier, or `None` for non-compile roles.
    pub const fn exec_right(&self) -> Option<ExecRight> {
        match self {
            Self::Compile(cfg) => Some(cfg.exec_right),
            Self::Run(_) | Self::Check(_) => None,
        }
    }

    /// Returns `true` when the job statically requires ungranted execution rights.
    pub const fn needs_exec_right_before_start(&self) -> bool {
        match self {
            Self::Compile(cfg) => cfg.needs_exec_right_before_start(),
            Self::Run(_) | Self::Check(_) => false,
        }
    }
}

/// Unforgeable summary of a job's validated role, execution right, conclusion
/// permission, and backend execution mode.
///
/// All fields are private and can only be constructed from a validated
/// [`WorkerRoleConfig`] or composite [`WorkerRole`].
///
/// ```
/// use krino_job::{
///     CheckRoleConfig, ExecutionMode, RoleManifest, WorkerRole, WorkerRoleConfig,
/// };
///
/// let leaf = RoleManifest::from_config(
///     &WorkerRoleConfig::Check(CheckRoleConfig::new()),
///     ExecutionMode::HostSimulated,
/// );
/// assert_eq!(leaf.role(), WorkerRole::Check);
/// assert_eq!(leaf.exec_right(), None);
/// assert!(leaf.may_submit_conclusion());
/// assert_eq!(leaf.execution_mode(), ExecutionMode::HostSimulated);
///
/// let parent = RoleManifest::for_composite(
///     WorkerRole::Compile,
///     false,
///     ExecutionMode::HostSimulated,
/// );
/// assert_eq!(parent.role(), WorkerRole::Compile);
/// assert_eq!(parent.exec_right(), None);
/// assert!(!parent.may_submit_conclusion());
///
/// let check_parent = RoleManifest::for_composite(
///     WorkerRole::Check,
///     true,
///     ExecutionMode::HostSimulated,
/// );
/// assert!(check_parent.may_submit_conclusion());
/// let non_gated_check = RoleManifest::for_composite(
///     WorkerRole::Check,
///     false,
///     ExecutionMode::HostSimulated,
/// );
/// assert!(!non_gated_check.may_submit_conclusion());
/// ```
///
/// External callers cannot construct a `RoleManifest` directly (expected error
/// code `E0451`):
///
/// ```compile_fail,E0451
/// use krino_job::{ExecRight, ExecutionMode, RoleManifest, WorkerRole};
///
/// let _ = RoleManifest {
///     role: WorkerRole::Check,
///     exec_right: Some(ExecRight::Workspace),
///     may_submit_conclusion: true,
///     execution_mode: ExecutionMode::HostSimulated,
/// };
/// ```
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct RoleManifest {
    role: WorkerRole,
    exec_right: Option<ExecRight>,
    may_submit_conclusion: bool,
    execution_mode: ExecutionMode,
}

impl RoleManifest {
    /// Builds a [`RoleManifest`] from a validated [`WorkerRoleConfig`].
    pub const fn from_config(config: &WorkerRoleConfig, execution_mode: ExecutionMode) -> Self {
        Self {
            role: config.role(),
            exec_right: config.exec_right(),
            may_submit_conclusion: config.may_submit_conclusion(),
            execution_mode,
        }
    }

    /// Builds a [`RoleManifest`] for a composite parent job.
    pub const fn for_composite(
        role: WorkerRole,
        has_commit_gate: bool,
        execution_mode: ExecutionMode,
    ) -> Self {
        Self {
            role,
            exec_right: None,
            may_submit_conclusion: has_commit_gate && matches!(role, WorkerRole::Check),
            execution_mode,
        }
    }

    /// Returns the logical worker role.
    pub const fn role(&self) -> WorkerRole {
        self.role
    }

    /// Returns the compile execution right tier, or `None` for non-compile and
    /// composite roles.
    pub const fn exec_right(&self) -> Option<ExecRight> {
        self.exec_right
    }

    /// Returns `true` if this job may submit a proof check conclusion.
    ///
    /// For leaf configurations this reflects role permission
    /// (`WorkerRole::Check`); for composite jobs it requires both
    /// `WorkerRole::Check` and `has_commit_gate`.
    pub const fn may_submit_conclusion(&self) -> bool {
        self.may_submit_conclusion
    }

    /// Returns the execution mode reported by the backend.
    pub const fn execution_mode(&self) -> ExecutionMode {
        self.execution_mode
    }
}

/// Unvalidated external role declaration before policy checking.
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub struct RawRoleDeclaration {
    /// Declared role name (`"compile"`, `"run"`, or `"check"`).
    pub role: String,
    /// Optional declared execution right (`"none"` or `"workspace"`).
    pub exec_right: Option<String>,
    /// Whether the declaration marks workspace execution rights as required.
    pub requires_exec_right: bool,
    /// Optional explicit declaration of check-conclusion submission permission.
    pub may_submit_conclusion: Option<bool>,
}

/// Error returned when parsing or validating an external role declaration.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum RoleDeclarationError {
    /// Unrecognized worker role name.
    UnknownRole(String),
    /// Unrecognized execution right value.
    InvalidExecRight(String),
    /// Check role attempted to request or require workspace execution rights.
    CheckExecRightForbidden,
    /// Run role attempted to request or require compile execution rights.
    RunExecRightUnsupported,
    /// Non-check role attempted to allow check-conclusion submission.
    ForbiddenConclusionSubmission(WorkerRole),
    /// Check role attempted to forbid check-conclusion submission.
    CheckMustAllowConclusionSubmission,
    /// Unrecognized key in a textual declaration.
    InvalidField(String),
    /// Boolean field contained a value other than `"true"` or `"false"`.
    InvalidBool {
        /// Key name.
        field: String,
        /// Invalid value token.
        value: String,
    },
    /// Required `role` field was omitted or empty.
    MissingRole,
    /// Key appeared more than once in a textual declaration.
    DuplicateField(String),
    /// Line did not follow `key = value` syntax (1-based line number).
    MalformedLine(usize),
}

impl fmt::Display for RoleDeclarationError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::UnknownRole(role) => write!(f, "unknown worker role '{role}'"),
            Self::InvalidExecRight(val) => write!(f, "invalid execution right '{val}'"),
            Self::CheckExecRightForbidden => f.write_str("check role forbids execution rights"),
            Self::RunExecRightUnsupported => f.write_str("run role does not support exec rights"),
            Self::ForbiddenConclusionSubmission(role) => {
                write!(f, "{role} role cannot submit check conclusions")
            }
            Self::CheckMustAllowConclusionSubmission => {
                f.write_str("check role must allow conclusion submission")
            }
            Self::InvalidField(field) => write!(f, "unknown declaration field '{field}'"),
            Self::InvalidBool { field, value } => {
                write!(f, "invalid bool '{value}' for '{field}'")
            }
            Self::MissingRole => f.write_str("missing required 'role' field"),
            Self::DuplicateField(field) => write!(f, "duplicate field '{field}'"),
            Self::MalformedLine(line) => write!(f, "malformed declaration on line {line}"),
        }
    }
}

impl Error for RoleDeclarationError {}

/// Validates an external [`RawRoleDeclaration`] into a [`WorkerRoleConfig`].
pub fn validate_role_declaration(
    raw: &RawRoleDeclaration,
) -> Result<WorkerRoleConfig, RoleDeclarationError> {
    let role = raw.role.trim();
    if role.is_empty() {
        return Err(RoleDeclarationError::MissingRole);
    }
    let exec_token = raw.exec_right.as_deref().map(str::trim);
    match role {
        "compile" => {
            if raw.may_submit_conclusion == Some(true) {
                return Err(RoleDeclarationError::ForbiddenConclusionSubmission(
                    WorkerRole::Compile,
                ));
            }
            let exec_right = match exec_token {
                None | Some("none") => ExecRight::None,
                Some("workspace") => ExecRight::Workspace,
                Some(other) => {
                    return Err(RoleDeclarationError::InvalidExecRight(other.to_owned()));
                }
            };
            Ok(WorkerRoleConfig::Compile(CompileRoleConfig {
                exec_right,
                requires_exec_right: raw.requires_exec_right,
            }))
        }
        "run" => {
            if raw.may_submit_conclusion == Some(true) {
                return Err(RoleDeclarationError::ForbiddenConclusionSubmission(
                    WorkerRole::Run,
                ));
            }
            if raw.requires_exec_right {
                return Err(RoleDeclarationError::RunExecRightUnsupported);
            }
            match exec_token {
                None | Some("none") => Ok(WorkerRoleConfig::Run(RunRoleConfig::new())),
                Some("workspace") => Err(RoleDeclarationError::RunExecRightUnsupported),
                Some(other) => Err(RoleDeclarationError::InvalidExecRight(other.to_owned())),
            }
        }
        "check" => {
            match exec_token {
                None | Some("none") => {}
                Some("workspace") => return Err(RoleDeclarationError::CheckExecRightForbidden),
                Some(other) => {
                    return Err(RoleDeclarationError::InvalidExecRight(other.to_owned()));
                }
            }
            if raw.requires_exec_right {
                return Err(RoleDeclarationError::CheckExecRightForbidden);
            }
            if raw.may_submit_conclusion == Some(false) {
                return Err(RoleDeclarationError::CheckMustAllowConclusionSubmission);
            }
            Ok(WorkerRoleConfig::Check(CheckRoleConfig::new()))
        }
        other => Err(RoleDeclarationError::UnknownRole(other.to_owned())),
    }
}

/// Parses newline-separated `key = value` pairs (ignoring empty lines and `#`
/// comments) and validates them into a [`WorkerRoleConfig`].
pub fn parse_role_declaration(input: &str) -> Result<WorkerRoleConfig, RoleDeclarationError> {
    let mut role: Option<String> = None;
    let mut exec_right: Option<String> = None;
    let mut requires_exec_right: Option<bool> = None;
    let mut may_submit_conclusion: Option<bool> = None;

    for (index, raw_line) in input.lines().enumerate() {
        let line = raw_line.trim();
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        let Some((raw_key, raw_value)) = line.split_once('=') else {
            return Err(RoleDeclarationError::MalformedLine(index + 1));
        };
        let (key, value) = (raw_key.trim(), raw_value.trim());
        if key.is_empty() || value.is_empty() {
            return Err(RoleDeclarationError::MalformedLine(index + 1));
        }
        match key {
            "role" => set_once(&mut role, key, value.to_owned())?,
            "exec_right" => set_once(&mut exec_right, key, value.to_owned())?,
            "requires_exec_right" => {
                set_once(&mut requires_exec_right, key, parse_bool(key, value)?)?;
            }
            "may_submit_conclusion" => {
                set_once(&mut may_submit_conclusion, key, parse_bool(key, value)?)?;
            }
            other => return Err(RoleDeclarationError::InvalidField(other.to_owned())),
        }
    }

    let role = role.ok_or(RoleDeclarationError::MissingRole)?;
    validate_role_declaration(&RawRoleDeclaration {
        role,
        exec_right,
        requires_exec_right: requires_exec_right.unwrap_or(false),
        may_submit_conclusion,
    })
}

fn set_once<T>(slot: &mut Option<T>, key: &str, value: T) -> Result<(), RoleDeclarationError> {
    if slot.is_some() {
        return Err(RoleDeclarationError::DuplicateField(key.to_owned()));
    }
    *slot = Some(value);
    Ok(())
}

fn parse_bool(field: &str, value: &str) -> Result<bool, RoleDeclarationError> {
    match value {
        "true" => Ok(true),
        "false" => Ok(false),
        _ => Err(RoleDeclarationError::InvalidBool {
            field: field.to_owned(),
            value: value.to_owned(),
        }),
    }
}
