//! Canonical build artifact identity (`krino.build/0`) strictly separated from
//! non-identity execution record metadata.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::error::Error;
use std::fmt;

use krino_job::{ExecutionMode, JobId};

use crate::error::{CompileDiagnostic, CompileStage};
use crate::jcs::{JcsError, JsonValue as J, MAX_SAFE_INT, canonicalize_jcs};
use crate::sha256::{is_valid_sha256_hex, sha256_hex};

pub const BUILD_MANIFEST_SCHEMA: &str = "krino.build/0";

/// Output format recorded in [`ArtifactIdentity::artifact_format`].
///
/// Currently `compile_host` emits only [`Self::ElfExecutable`]; the remaining
/// variants are planned or scratch-only intermediates and are not emitted as
/// public outputs by `compile_host`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ArtifactFormat {
    /// PIE ELF executable statically linking Lean runtime archives while
    /// dynamically linking host `glibc` and dynamic loader.
    ElfExecutable,
    /// Planned: native shared library (not yet emitted by `compile_host`).
    SharedLibrary,
    /// Planned: serialized Lean IR (not yet emitted as an output by `compile_host`).
    LeanIr,
    /// Planned: generated C source (scratch-only intermediate today).
    GeneratedC,
    /// Planned: `.olean` module archive (scratch-only intermediate today).
    Olean,
}

impl ArtifactFormat {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::ElfExecutable => "elf_executable",
            Self::SharedLibrary => "shared_library",
            Self::LeanIr => "lean_ir",
            Self::GeneratedC => "generated_c",
            Self::Olean => "olean",
        }
    }
}

impl fmt::Display for ArtifactFormat {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct SourceEntry {
    pub path: String,
    pub sha256: String,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProgramDigests {
    pub lean: String,
    pub leanc: String,
    pub clang: String,
    pub ld_lld: String,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ToolchainIdentity {
    pub version: String,
    pub githash: String,
    pub patchset: Vec<String>,
    pub package_sha256: String,
    pub config_h_sha256: String,
    pub runtime_config: BTreeMap<String, String>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ManifestError {
    InvalidSchema(String),
    EmptySources,
    EmptyField(&'static str),
    InvalidRelativePath(String),
    InvalidDigest { field: &'static str, value: String },
    IntegerOutOfSafeRange(&'static str),
    Jcs(JcsError),
}

impl fmt::Display for ManifestError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::InvalidSchema(s) => write!(f, "invalid schema '{s}'"),
            Self::EmptySources => f.write_str("build manifest must list at least one source"),
            Self::EmptyField(field) => write!(f, "manifest field '{field}' must not be empty"),
            Self::InvalidRelativePath(p) => write!(f, "invalid relative path '{p}'"),
            Self::InvalidDigest { field, value } => {
                write!(f, "invalid SHA-256 for {field}: '{value}'")
            }
            Self::IntegerOutOfSafeRange(field) => write!(f, "{field} exceeds safe range"),
            Self::Jcs(err) => write!(f, "{err}"),
        }
    }
}

impl Error for ManifestError {}
impl From<JcsError> for ManifestError {
    fn from(err: JcsError) -> Self {
        Self::Jcs(err)
    }
}

pub(crate) fn validate_relative_path(path: &str) -> Result<(), ManifestError> {
    let ok = !path.is_empty()
        && !path.starts_with('/')
        && !path.ends_with('/')
        && !path.contains(['\\', '\0'])
        && path
            .split('/')
            .all(|seg| !seg.is_empty() && seg != "." && seg != "..");
    ok.then_some(())
        .ok_or_else(|| ManifestError::InvalidRelativePath(path.to_owned()))
}

/// Pure identity of a built artifact (zero timestamps, zero host paths, zero
/// job IDs). Single-unit compilation leaves `imports` empty because only
/// modules from the pinned release package (covered by
/// `toolchain.package_sha256`) may be imported; multi-module and Lake builds
/// will populate `imports` with each external `.olean` path and SHA-256.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ArtifactIdentity {
    pub schema: String,
    pub sources: Vec<SourceEntry>,
    pub imports: Vec<SourceEntry>,
    pub toolchain: ToolchainIdentity,
    pub programs: ProgramDigests,
    pub options: Vec<String>,
    pub intermediate_c_sha256: String,
    pub intermediate_c_bytes: u64,
    pub artifact_format: ArtifactFormat,
    pub artifact_bytes: u64,
    pub artifact_sha256: String,
    pub built_on: String,
}

impl ArtifactIdentity {
    pub fn validate(&self) -> Result<(), ManifestError> {
        use ManifestError as E;
        let (t, p) = (&self.toolchain, &self.programs);
        if self.schema != BUILD_MANIFEST_SCHEMA {
            return Err(E::InvalidSchema(self.schema.clone()));
        }
        if self.sources.is_empty() {
            return Err(E::EmptySources);
        }
        for (f, v) in [
            ("toolchain.version", &t.version),
            ("toolchain.githash", &t.githash),
            ("built_on", &self.built_on),
        ] {
            if v.trim().is_empty() {
                return Err(E::EmptyField(f));
            }
        }
        let chk = |field: &'static str, v: &str| {
            let err = || E::InvalidDigest {
                field,
                value: v.to_owned(),
            };
            is_valid_sha256_hex(v).then_some(()).ok_or_else(err)
        };
        for (f, xs) in [
            ("sources.sha256", &self.sources),
            ("imports.sha256", &self.imports),
        ] {
            for e in xs {
                validate_relative_path(&e.path)?;
                chk(f, &e.sha256)?;
            }
        }
        for (f, v) in [
            ("toolchain.package_sha256", &t.package_sha256),
            ("toolchain.config_h_sha256", &t.config_h_sha256),
            ("programs.lean", &p.lean),
            ("programs.leanc", &p.leanc),
            ("programs.clang", &p.clang),
            ("programs.ld.lld", &p.ld_lld),
            ("intermediate_c_sha256", &self.intermediate_c_sha256),
            ("artifact_sha256", &self.artifact_sha256),
        ] {
            chk(f, v)?;
        }
        for (f, n) in [
            ("intermediate_c_bytes", self.intermediate_c_bytes),
            ("artifact_bytes", self.artifact_bytes),
        ] {
            if n > MAX_SAFE_INT as u64 {
                return Err(E::IntegerOutOfSafeRange(f));
            }
        }
        Ok(())
    }

    pub fn to_json_value(&self) -> Result<J, ManifestError> {
        self.validate()?;
        let (t, p) = (&self.toolchain, &self.programs);
        let js = |s: &str| J::String(s.to_owned());
        let obj = |xs: Vec<(&str, J)>| {
            J::Object(xs.into_iter().map(|(k, v)| (k.to_owned(), v)).collect())
        };
        let strs = |xs: &[String]| J::Array(xs.iter().map(|s| js(s)).collect());
        let ents = |xs: &[SourceEntry]| {
            let mut s = xs.to_vec();
            s.sort();
            J::Array(
                s.into_iter()
                    .map(|e| obj(vec![("path", js(&e.path)), ("sha256", js(&e.sha256))]))
                    .collect(),
            )
        };
        let rt = J::Object(
            t.runtime_config
                .iter()
                .map(|(k, v)| (k.clone(), js(v)))
                .collect(),
        );
        let tc = obj(vec![
            ("config_h_sha256", js(&t.config_h_sha256)),
            ("githash", js(&t.githash)),
            ("package_sha256", js(&t.package_sha256)),
            ("patchset", strs(&t.patchset)),
            ("runtime_config", rt),
            ("version", js(&t.version)),
        ]);
        let progs = obj(vec![
            ("clang", js(&p.clang)),
            ("ld.lld", js(&p.ld_lld)),
            ("lean", js(&p.lean)),
            ("leanc", js(&p.leanc)),
        ]);
        Ok(obj(vec![
            ("artifact_bytes", J::Int(self.artifact_bytes as i64)),
            ("artifact_format", js(self.artifact_format.as_str())),
            ("artifact_sha256", js(&self.artifact_sha256)),
            ("built_on", js(&self.built_on)),
            ("imports", ents(&self.imports)),
            (
                "intermediate_c_bytes",
                J::Int(self.intermediate_c_bytes as i64),
            ),
            ("intermediate_c_sha256", js(&self.intermediate_c_sha256)),
            ("options", strs(&self.options)),
            ("programs", progs),
            ("schema", js(&self.schema)),
            ("sources", ents(&self.sources)),
            ("toolchain", tc),
        ]))
    }

    pub fn canonical_jcs_bytes(&self) -> Result<Vec<u8>, ManifestError> {
        Ok(canonicalize_jcs(&self.to_json_value()?)?)
    }
    pub fn manifest_sha256_hex(&self) -> Result<String, ManifestError> {
        Ok(sha256_hex(&self.canonical_jcs_bytes()?))
    }
    pub fn is_stale(&self, other: &ArtifactIdentity) -> bool {
        let pair = self
            .canonical_jcs_bytes()
            .ok()
            .zip(other.canonical_jcs_bytes().ok());
        pair.is_none_or(|(a, b)| a != b)
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StageRecord {
    pub stage: CompileStage,
    pub merged_stages: Vec<CompileStage>,
    pub program: String,
    pub program_version: String,
    pub program_sha256: String,
    pub canonical_args: Vec<String>,
    pub exit_code: Option<i32>,
    pub succeeded: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CompileRecord {
    pub manifest_sha256: String,
    pub stages: Vec<StageRecord>,
    pub diagnostics: Vec<CompileDiagnostic>,
    pub diagnostics_complete: bool,
    pub execution_mode: ExecutionMode,
    pub job_ids: Vec<JobId>,
    pub output_rel_path: Option<String>,
    pub intermediate_o_sha256: Option<String>,
}
