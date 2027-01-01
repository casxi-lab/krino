//! Host native Lean compilation driver running `lean`, `leanc -c`, and `leanc`
//! link through [`krino_job::JobLayer`] with private `0o700` scratch isolation,
//! size ceilings, and reproducible build flags.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::error::Error;
use std::path::{Path, PathBuf};
use std::{fmt, fs, io};

use krino_job::{
    CompileRoleConfig, ExecRight, JobBackend, JobBudget, JobClock, JobLayer, JobSpec, SessionId,
    SnapshotDigest, TerminalState, Versions, WorkerRoleConfig,
};

use crate::error::{CompileDiagnostic, CompileErrorClass, CompileStage};
use crate::manifest::{
    ArtifactIdentity, CompileRecord, ManifestError, ProgramDigests, StageRecord, ToolchainIdentity,
    validate_relative_path,
};
use crate::sha256::{is_valid_sha256_hex, sha256_bytes, sha256_regular_file_bounded};

pub const DEFAULT_MAX_INTERMEDIATE_BYTES: u64 = 16 * 1024 * 1024;
pub const DEFAULT_MAX_ARTIFACT_BYTES: u64 = 32 * 1024 * 1024;
pub const CANONICAL_PREFIX_MAP_OPTION: &str = "-ffile-prefix-map=<scratch>=.";

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SizeLimits {
    pub max_intermediate_bytes: u64,
    pub max_artifact_bytes: u64,
}

impl Default for SizeLimits {
    fn default() -> Self {
        Self {
            max_intermediate_bytes: DEFAULT_MAX_INTERMEDIATE_BYTES,
            max_artifact_bytes: DEFAULT_MAX_ARTIFACT_BYTES,
        }
    }
}

impl SizeLimits {
    pub const fn with_max_intermediate_bytes(mut self, bytes: u64) -> Self {
        self.max_intermediate_bytes = bytes;
        self
    }
    pub const fn with_max_artifact_bytes(mut self, bytes: u64) -> Self {
        self.max_artifact_bytes = bytes;
        self
    }
}

/// Request for compiling a single Lean source unit against a pinned release
/// package. Single-unit builds only support importing modules shipped inside
/// the pinned release package (covered by `toolchain.package_sha256`); Lean
/// derives the module name directly from `source_path`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CompileRequest {
    pub source_path: String,
    pub source_bytes: Vec<u8>,
    pub requires_plugin_exec: bool,
    pub exec_right: ExecRight,
    pub budget: JobBudget,
    pub size_limits: SizeLimits,
    pub output_artifact_path: PathBuf,
}

impl CompileRequest {
    pub fn new(
        source_path: impl Into<String>,
        source_bytes: Vec<u8>,
        budget: JobBudget,
        output_artifact_path: impl Into<PathBuf>,
    ) -> Self {
        Self {
            source_path: source_path.into(),
            source_bytes,
            requires_plugin_exec: false,
            exec_right: ExecRight::None,
            budget,
            size_limits: SizeLimits::default(),
            output_artifact_path: output_artifact_path.into(),
        }
    }
    pub const fn with_requires_plugin_exec(mut self, r: bool) -> Self {
        self.requires_plugin_exec = r;
        self
    }
    pub const fn with_exec_right(mut self, r: ExecRight) -> Self {
        self.exec_right = r;
        self
    }
    pub const fn with_size_limits(mut self, l: SizeLimits) -> Self {
        self.size_limits = l;
        self
    }
    pub const fn compile_role_config(&self) -> CompileRoleConfig {
        CompileRoleConfig::document_default()
            .with_exec_right(self.exec_right)
            .with_requires_exec_right(self.requires_plugin_exec)
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CompileOutcome {
    Built {
        identity: Box<ArtifactIdentity>,
        manifest_jcs: Vec<u8>,
        record: Box<CompileRecord>,
    },
    CompileError {
        failed_stage: CompileStage,
        error_class: CompileErrorClass,
        diagnostics: Vec<CompileDiagnostic>,
        stages: Vec<StageRecord>,
    },
    NeedsExecRight {
        stages: Vec<StageRecord>,
    },
    SizeLimitExceeded {
        stage: CompileStage,
        actual_bytes: u64,
        limit_bytes: u64,
        stages: Vec<StageRecord>,
    },
    Stopped {
        terminal: TerminalState,
        stages: Vec<StageRecord>,
    },
}

#[derive(Debug)]
pub enum BuildError {
    InvalidRequest(String),
    Toolchain(String),
    Manifest(ManifestError),
    CleanupFailed {
        path: PathBuf,
        source: io::Error,
    },
    Io(io::Error),
    #[cfg(target_os = "linux")]
    Host(krino_job::HostError),
}

impl fmt::Display for BuildError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::InvalidRequest(m) => write!(f, "invalid request: {m}"),
            Self::Toolchain(m) => write!(f, "invalid toolchain: {m}"),
            Self::Manifest(e) => write!(f, "manifest error: {e}"),
            Self::CleanupFailed { path, source } => {
                write!(f, "clean '{}': {source}", path.display())
            }
            Self::Io(e) => write!(f, "build I/O: {e}"),
            #[cfg(target_os = "linux")]
            Self::Host(e) => write!(f, "host backend: {e}"),
        }
    }
}

impl Error for BuildError {}
macro_rules! from_err {
    ($t:ty => $v:ident) => {
        impl From<$t> for BuildError {
            fn from(e: $t) -> Self {
                Self::$v(e)
            }
        }
    };
}
from_err!(ManifestError => Manifest);
from_err!(io::Error => Io);
#[cfg(target_os = "linux")]
from_err!(krino_job::HostError => Host);

fn bad_req(e: impl fmt::Display) -> BuildError {
    BuildError::InvalidRequest(e.to_string())
}

/// Validates a logical compile source path (relative, `.lean` suffix, non-empty
/// filename stem, and no segment starting with `-`) and returns the derived
/// scratch artifact stem.
pub fn validate_compile_source_path(path: &str) -> Result<String, BuildError> {
    validate_relative_path(path).map_err(bad_req)?;
    if path.split('/').any(|seg| seg.starts_with('-')) {
        return Err(bad_req(format!(
            "source path '{path}' has option-like segment"
        )));
    }
    let without_ext = path
        .strip_suffix(".lean")
        .ok_or_else(|| bad_req(format!("source path '{path}' must end with '.lean'")))?;
    let file_stem = without_ext.rsplit('/').next().unwrap_or("");
    if file_stem.is_empty() {
        return Err(bad_req(format!(
            "source path '{path}' must have a non-empty filename stem"
        )));
    }
    Ok(without_ext.replace(['/', '.'], "_"))
}

/// Validates a [`CompileRequest`] before creating scratch directories or
/// launching any process, returning the derived scratch artifact stem.
pub fn validate_compile_request(req: &CompileRequest) -> Result<String, BuildError> {
    let stem = validate_compile_source_path(&req.source_path)?;
    req.budget.validate().map_err(bad_req)?;
    Ok(stem)
}

/// Verified handle to an unpacked pinned Lean toolchain directory.
///
/// All fields are private so external callers cannot forge an unverified
/// toolchain handle bypassing [`PinnedToolchain::load`]:
///
/// ```compile_fail,E0451
/// use std::collections::BTreeMap;
/// use std::path::PathBuf;
/// use krino_build::{PinnedToolchain, ProgramDigests};
///
/// let _ = PinnedToolchain {
///     dir: PathBuf::from("unverified"),
///     version: String::new(),
///     githash: String::new(),
///     patchset: Vec::new(),
///     package_sha256: String::new(),
///     config_h_sha256: String::new(),
///     runtime_config: BTreeMap::new(),
///     programs: ProgramDigests {
///         lean: String::new(),
///         leanc: String::new(),
///         clang: String::new(),
///         ld_lld: String::new(),
///     },
/// };
/// ```
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PinnedToolchain {
    dir: PathBuf,
    version: String,
    githash: String,
    patchset: Vec<String>,
    package_sha256: String,
    config_h_sha256: String,
    runtime_config: BTreeMap<String, String>,
    programs: ProgramDigests,
}

impl PinnedToolchain {
    /// Loads an unpacked pinned Lean toolchain directory, verifies that its
    /// path is valid UTF-8, verifies that all four compiler/linker binaries
    /// are regular files whose SHA-256 digests match `expected_programs`, and
    /// parses `include/lean/config.h`.
    ///
    /// Because `package_sha256` is the archive digest of the upstream release
    /// tarball and cannot be recomputed from an unpacked directory, callers
    /// supply the archive digest already verified by the toolchain installation
    /// step (`xtask` `lean` step) for recording into the build manifest.
    pub fn load(
        dir: impl Into<PathBuf>,
        version: impl Into<String>,
        githash: impl Into<String>,
        patchset: Vec<String>,
        package_sha256: impl Into<String>,
        expected_programs: &ProgramDigests,
    ) -> Result<Self, BuildError> {
        let (dir, package_sha256) = (dir.into(), package_sha256.into());
        if dir.to_str().is_none() {
            return Err(BuildError::Toolchain(
                "toolchain directory path must be valid UTF-8".to_owned(),
            ));
        }
        if !is_valid_sha256_hex(&package_sha256) {
            return Err(BuildError::Toolchain(format!(
                "invalid package_sha256 '{package_sha256}'"
            )));
        }
        for (rel, exp) in [
            ("bin/lean", &expected_programs.lean),
            ("bin/leanc", &expected_programs.leanc),
            ("bin/clang", &expected_programs.clang),
            ("bin/ld.lld", &expected_programs.ld_lld),
        ] {
            if !is_valid_sha256_hex(exp) {
                return Err(BuildError::Toolchain(format!(
                    "invalid expected digest for {rel}: '{exp}'"
                )));
            }
        }
        let hash = |rel: &str, lim: u64| {
            sha256_regular_file_bounded(&dir.join(rel), lim)
                .map(|(_, d)| d)
                .map_err(|e| BuildError::Toolchain(format!("{rel}: {e}")))
        };
        let verify = |rel: &str, exp: &str| {
            let actual = hash(rel, 256 << 20)?;
            if actual != exp {
                return Err(BuildError::Toolchain(format!(
                    "{rel} digest mismatch: expected {exp}, got {actual}"
                )));
            }
            Ok(actual)
        };
        let programs = ProgramDigests {
            lean: verify("bin/lean", &expected_programs.lean)?,
            leanc: verify("bin/leanc", &expected_programs.leanc)?,
            clang: verify("bin/clang", &expected_programs.clang)?,
            ld_lld: verify("bin/ld.lld", &expected_programs.ld_lld)?,
        };
        let config_h_sha256 = hash("include/lean/config.h", 1 << 20)?;
        let text = fs::read_to_string(dir.join("include/lean/config.h"))
            .map_err(|e| BuildError::Toolchain(format!("config.h: {e}")))?;
        let runtime_config = text
            .lines()
            .filter_map(|l| l.trim().strip_prefix("#define "))
            .filter_map(|r| {
                let mut it = r.trim().splitn(2, char::is_whitespace);
                let k = it.next().filter(|k| k.starts_with("LEAN_"))?;
                let v = it.next().map_or("1", str::trim);
                Some((k.to_owned(), if v.is_empty() { "1" } else { v }.to_owned()))
            })
            .collect();
        Ok(Self {
            dir,
            version: version.into(),
            githash: githash.into(),
            patchset,
            package_sha256,
            config_h_sha256,
            runtime_config,
            programs,
        })
    }

    pub fn dir(&self) -> &Path {
        &self.dir
    }

    pub fn version(&self) -> &str {
        &self.version
    }

    pub fn githash(&self) -> &str {
        &self.githash
    }

    pub fn patchset(&self) -> &[String] {
        &self.patchset
    }

    pub fn package_sha256(&self) -> &str {
        &self.package_sha256
    }

    pub fn config_h_sha256(&self) -> &str {
        &self.config_h_sha256
    }

    pub fn runtime_config(&self) -> &BTreeMap<String, String> {
        &self.runtime_config
    }

    pub fn programs(&self) -> &ProgramDigests {
        &self.programs
    }

    pub fn to_identity(&self) -> ToolchainIdentity {
        ToolchainIdentity {
            version: self.version.clone(),
            githash: self.githash.clone(),
            patchset: self.patchset.clone(),
            package_sha256: self.package_sha256.clone(),
            config_h_sha256: self.config_h_sha256.clone(),
            runtime_config: self.runtime_config.clone(),
        }
    }
}

/// Checks pre-start compile execution rights through [`JobLayer`].
pub fn check_prestart_exec_right<B: JobBackend, C: JobClock>(
    layer: &mut JobLayer<B, C>,
    session: SessionId,
    request: &CompileRequest,
) -> Result<Option<CompileOutcome>, BuildError> {
    validate_compile_request(request)?;
    let rc = request.compile_role_config();
    if !rc.needs_exec_right_before_start() {
        return Ok(None);
    }
    let spec = JobSpec::single(session, Versions::new(1, 0, 0));
    let dig = SnapshotDigest::new(sha256_bytes(&request.source_bytes));
    let job = layer
        .submit_single(spec, WorkerRoleConfig::Compile(rc), request.budget, dig)
        .map_err(bad_req)?;
    let expected = TerminalState::Completed(krino_job::CompletedOutcome::NeedsExecRight);
    debug_assert_eq!(layer.terminal(job), Some(expected));
    Ok(Some(CompileOutcome::NeedsExecRight { stages: Vec::new() }))
}

#[cfg(target_os = "linux")]
use crate::{
    error::{
        CompileStage as S, attribute_c_compile_error, attribute_lean_diagnostics,
        attribute_link_error, collect_lean_non_error_diagnostics,
    },
    manifest::{ArtifactFormat, BUILD_MANIFEST_SCHEMA, SourceEntry},
    sha256::{FileHashError as Fhe, Sha256, sha256_hex},
};
#[cfg(target_os = "linux")]
use krino_job::{
    CgroupPolicy, CompletedOutcome as Co, ExecutionMode, HostBackend, HostBackendConfig,
    HostCommandSpec, OutputLimits, SemanticError as Se, StreamLimit, StreamSnapshot,
    TerminalState as Ts, WorkerBudgetEnv,
};
#[cfg(target_os = "linux")]
use std::{
    cell::RefCell,
    fs::OpenOptions,
    os::unix::fs::{DirBuilderExt, MetadataExt, OpenOptionsExt, PermissionsExt},
    rc::Rc,
    sync::atomic::{AtomicU64, Ordering},
    time::{SystemTime, UNIX_EPOCH},
};

#[cfg(target_os = "linux")]
static SCRATCH_SEQ: AtomicU64 = AtomicU64::new(1);

#[cfg(target_os = "linux")]
#[derive(Clone, Debug)]
pub struct HostCompileOptions {
    pub cgroup_policy: CgroupPolicy,
    pub scratch_parent: Option<PathBuf>,
    pub scratch_dir_name: Option<String>,
    pub built_on: String,
    pub output_limits: OutputLimits,
}

#[cfg(target_os = "linux")]
impl Default for HostCompileOptions {
    fn default() -> Self {
        let s = StreamLimit::new(256 << 10);
        Self {
            cgroup_policy: CgroupPolicy::AutoWithFallback,
            scratch_parent: None,
            scratch_dir_name: None,
            built_on: format!("{}-{}", std::env::consts::OS, std::env::consts::ARCH),
            output_limits: OutputLimits::new(s, 256, 4096, 64, 4096, 100),
        }
    }
}

/// Compiles a Lean source unit natively on Linux via `lean`, `leanc -c`, and
/// `leanc` link inside an isolated `0o700` scratch directory.
#[cfg(target_os = "linux")]
pub fn compile_host<C: JobClock + 'static>(
    tc: &PinnedToolchain,
    req: &CompileRequest,
    opts: &HostCompileOptions,
    clock: C,
) -> Result<CompileOutcome, BuildError> {
    let stem = validate_compile_request(req)?;
    if tc.dir().to_str().is_none() {
        return Err(bad_req("toolchain directory path must be valid UTF-8"));
    }

    let tmp = std::env::temp_dir();
    let parent = opts.scratch_parent.as_deref().unwrap_or(&tmp);
    let name = match &opts.scratch_dir_name {
        Some(n) if !n.is_empty() && !n.contains('/') && n != "." && n != ".." => n.clone(),
        Some(n) => return Err(bad_req(format!("bad scratch '{n}'"))),
        None => {
            let ns = SystemTime::now()
                .duration_since(UNIX_EPOCH)
                .unwrap_or_default()
                .as_nanos();
            let seq = SCRATCH_SEQ.fetch_add(1, Ordering::Relaxed);
            format!("krino-build-{}-{seq}-{ns:x}", std::process::id())
        }
    };
    let scratch = parent.join(name);
    if scratch.to_str().is_none() {
        return Err(bad_req("scratch directory path must be valid UTF-8"));
    }

    let slot: Rc<RefCell<Option<HostCommandSpec>>> = Rc::new(RefCell::new(None));
    let cb = Rc::clone(&slot);
    let cfg = HostBackendConfig::new(opts.cgroup_policy, opts.output_limits);
    let backend = HostBackend::new(clock.fork(), cfg, move |_| {
        cb.borrow_mut().take().expect("spec")
    })?;
    let mode = backend.execution_mode();
    let mut layer = JobLayer::new(backend, clock);
    let session = layer.open_session().map_err(bad_req)?;
    if let Some(early) = check_prestart_exec_right(&mut layer, session, req)? {
        let _ = layer.shutdown();
        return Ok(early);
    }

    fs::DirBuilder::new().mode(0o700).create(&scratch)?;
    let res = run_in_scratch(
        tc,
        req,
        opts,
        &mut layer,
        &slot,
        (session, &scratch, mode, &stem),
    );
    let _ = layer.shutdown();
    if let Err(source) = fs::remove_dir_all(&scratch)
        && source.kind() != io::ErrorKind::NotFound
    {
        return Err(BuildError::CleanupFailed {
            path: scratch,
            source,
        });
    }
    res
}

#[cfg(target_os = "linux")]
fn run_in_scratch<C: JobClock>(
    tc: &PinnedToolchain,
    req: &CompileRequest,
    opts: &HostCompileOptions,
    layer: &mut JobLayer<HostBackend, C>,
    slot: &Rc<RefCell<Option<HostCommandSpec>>>,
    (session, scratch, execution_mode, stem): (SessionId, &Path, ExecutionMode, &str),
) -> Result<CompileOutcome, BuildError> {
    use CompileOutcome as Out;
    let svec = |xs: &[&str]| xs.iter().map(|s| (*s).to_owned()).collect::<Vec<_>>();
    let src_target = scratch.join(&req.source_path);
    if let Some(p) = src_target.parent()
        && p != scratch
    {
        fs::DirBuilder::new()
            .recursive(true)
            .mode(0o700)
            .create(p)?;
    }
    let mut dst = OpenOptions::new()
        .write(true)
        .create_new(true)
        .open(&src_target)?;
    io::Write::write_all(&mut dst, &req.source_bytes)?;
    let src_text = String::from_utf8_lossy(&req.source_bytes).into_owned();
    let digest = SnapshotDigest::new(sha256_bytes(&req.source_bytes));
    let budget_args = WorkerBudgetEnv::from_budget(&req.budget)
        .map_err(bad_req)?
        .cli_args();
    let (ol, il) = (format!("{stem}.olean"), format!("{stem}.ilean"));
    let (cf, of) = (format!("{stem}.c"), format!("{stem}.o"));
    let inter = req.size_limits.max_intermediate_bytes;
    let art = req.size_limits.max_artifact_bytes;
    let sp = req.source_path.as_str();
    let sysroot = tc
        .dir()
        .to_str()
        .ok_or_else(|| bad_req("toolchain directory path must be valid UTF-8"))?
        .to_owned();
    let scratch_str = scratch
        .to_str()
        .ok_or_else(|| bad_req("scratch directory path must be valid UTF-8"))?;
    let pmap = format!("-ffile-prefix-map={scratch_str}=.");
    let ld_th = format!("-Wl,--threads={}", req.budget.parallelism);
    let mut a1 = budget_args;
    a1.extend(svec(&["--json", "-o", &ol, "-i", &il]));
    a1.extend(svec(&["-c", &cf, sp]));
    let a2 = svec(&["-c", "-O2", &pmap, "-o", &of, &cf]);
    let c2 = svec(&["-c", "-O2", CANONICAL_PREFIX_MAP_OPTION, "-o", &of, &cf]);
    let a3 = svec(&["-o", stem, &of, "-Wl,--build-id=none", &ld_th]);
    let role = WorkerRoleConfig::Compile(req.compile_role_config());
    let (mut stages, mut job_ids, mut hashed) = (Vec::new(), Vec::new(), Vec::new());
    let (mut diagnostics, mut diagnostics_complete) = (Vec::new(), false);
    const ELAB: &[S] = &[S::Elaborate, S::LowerIr, S::EmitC];
    let plan = [
        (1, S::Elaborate, a1.clone(), a1, cf.as_str(), inter),
        (2, S::CCompile, a2, c2, of.as_str(), inter),
        (3, S::Link, a3.clone(), a3, stem, art),
    ];
    for (seq, st, args, canon, out_f, lim) in plan {
        let (prog, sha, merged, out_st): (&str, &str, &[S], S) = match st {
            S::Elaborate => ("lean", &tc.programs.lean, ELAB, S::EmitC),
            S::CCompile => ("leanc", &tc.programs.leanc, &[S::CCompile], S::CCompile),
            _ => ("leanc", &tc.programs.leanc, &[S::Link], S::Link),
        };
        let env = vec![("LEAN_SYSROOT".to_owned(), sysroot.clone())];
        *slot.borrow_mut() = Some(
            HostCommandSpec::new(tc.dir.join("bin").join(prog))
                .with_args(args)
                .with_forward_budget_args(false)
                .with_working_dir(scratch)
                .with_extra_env(env),
        );
        let id = layer
            .submit_single(
                JobSpec::single(session, Versions::new(seq, 0, 0)),
                role,
                req.budget,
                digest,
            )
            .map_err(bad_req)?;
        while layer.terminal(id).is_none() {
            let _ = layer.poll_backend();
            layer.tick_clock();
            if layer.terminal(id).is_none() {
                let _ = layer.wait_one_event();
            }
        }
        let term = layer.terminal(id).expect("terminal");
        let rec = layer.backend_mut().take_record(id);
        let exit_code = match term {
            Ts::Completed(Co::Succeeded(_)) => Some(0),
            Ts::Completed(Co::SemanticError(Se::NonZeroExit(c))) => Some(c),
            _ => None,
        };
        job_ids.push(id);
        stages.push(StageRecord {
            stage: st,
            merged_stages: merged.to_vec(),
            program: prog.to_owned(),
            program_version: tc.version.clone(),
            program_sha256: sha.to_owned(),
            canonical_args: canon,
            exit_code,
            succeeded: term.is_succeeded(),
        });
        let snap = |s: Option<&StreamSnapshot>| {
            s.map_or_else(String::new, StreamSnapshot::render_with_marker)
        };
        let out_snap = rec.as_ref().and_then(|x| x.stdout_snapshot.as_ref());
        let out = snap(out_snap);
        if !term.is_succeeded() {
            let err = snap(rec.as_ref().and_then(|x| x.stderr_snapshot.as_ref()));
            return Ok(match term {
                Ts::Completed(Co::NeedsExecRight) => Out::NeedsExecRight { stages },
                Ts::Completed(Co::SemanticError(Se::NonZeroExit(_))) => {
                    let (failed_stage, error_class, diagnostics) = match st {
                        S::Elaborate => {
                            let ok_fe = scratch.join(&ol).is_file();
                            attribute_lean_diagnostics(sp, &src_text, &out, &err, ok_fe)
                        }
                        S::CCompile => {
                            let (c, d) = attribute_c_compile_error(&cf, &err);
                            (S::CCompile, c, d)
                        }
                        _ => {
                            let (c, d) = attribute_link_error(sp, &src_text, &err);
                            (S::Link, c, d)
                        }
                    };
                    Out::CompileError {
                        failed_stage,
                        error_class,
                        diagnostics,
                        stages,
                    }
                }
                terminal => Out::Stopped { terminal, stages },
            });
        }
        if st == S::Elaborate {
            diagnostics_complete = out_snap.is_some_and(|s| !s.truncated);
            diagnostics = collect_lean_non_error_diagnostics(sp, &src_text, &out);
        }
        match sha256_regular_file_bounded(&scratch.join(out_f), lim) {
            Ok(pair) => hashed.push(pair),
            Err(Fhe::TooLarge { actual, limit, .. }) => {
                return Ok(Out::SizeLimitExceeded {
                    stage: out_st,
                    actual_bytes: actual,
                    limit_bytes: limit,
                    stages,
                });
            }
            Err(Fhe::Io { source, .. }) => return Err(BuildError::Io(source)),
            Err(Fhe::NotRegularFile(p)) => {
                return Err(bad_req(format!("not regular: {}", p.display())));
            }
        }
    }

    let [c, o, b]: [(u64, String); 3] = hashed.try_into().expect("3");
    let options = svec(&[
        "--json",
        "-O2",
        CANONICAL_PREFIX_MAP_OPTION,
        "-Wl,--build-id=none",
    ]);
    let identity = ArtifactIdentity {
        schema: BUILD_MANIFEST_SCHEMA.to_owned(),
        sources: vec![SourceEntry {
            path: sp.to_owned(),
            sha256: sha256_hex(&req.source_bytes),
        }],
        imports: Vec::new(),
        toolchain: tc.to_identity(),
        programs: tc.programs.clone(),
        options,
        intermediate_c_sha256: c.1,
        intermediate_c_bytes: c.0,
        artifact_format: ArtifactFormat::StaticElf,
        artifact_bytes: b.0,
        artifact_sha256: b.1,
        built_on: opts.built_on.clone(),
    };
    let manifest_jcs = identity.canonical_jcs_bytes()?;
    let manifest_sha256 = sha256_hex(&manifest_jcs);
    let out_p = &req.output_artifact_path;
    copy_verified_artifact(
        &scratch.join(stem),
        out_p,
        identity.artifact_bytes,
        &identity.artifact_sha256,
    )?;
    let record = CompileRecord {
        manifest_sha256,
        stages,
        diagnostics,
        diagnostics_complete,
        execution_mode,
        job_ids,
        output_rel_path: out_p.file_name().map(|n| n.to_string_lossy().into_owned()),
        intermediate_o_sha256: Some(o.1),
    };
    Ok(Out::Built {
        identity: Box::new(identity),
        manifest_jcs,
        record: Box::new(record),
    })
}

#[cfg(target_os = "linux")]
fn stream_copy_verified(
    reader: &mut fs::File,
    mut writer: fs::File,
    dst: &Path,
    expected_bytes: u64,
    expected_sha256: &str,
) -> io::Result<()> {
    let (mut hasher, mut buf, mut copied) = (Sha256::new(), [0u8; 16 * 1024], 0u64);
    loop {
        let n = io::Read::read(reader, &mut buf)?;
        if n == 0 {
            break;
        }
        io::Write::write_all(&mut writer, &buf[..n])?;
        hasher.update(&buf[..n]);
        copied = copied.saturating_add(n as u64);
    }
    drop(writer);
    if copied != expected_bytes {
        return Err(io::Error::other(format!(
            "copied {copied} B, expected {expected_bytes} B"
        )));
    }
    let actual_sha = hasher.finalize_hex();
    if actual_sha != expected_sha256 {
        return Err(io::Error::other(format!(
            "copied SHA-256 {actual_sha}, expected {expected_sha256}"
        )));
    }
    fs::set_permissions(dst, fs::Permissions::from_mode(0o755))
}

#[cfg(target_os = "linux")]
fn copy_verified_artifact(
    src: &Path,
    dst: &Path,
    expected_bytes: u64,
    expected_sha256: &str,
) -> Result<(), BuildError> {
    let not_reg = || bad_req(format!("not regular: {}", src.display()));
    let lm = fs::symlink_metadata(src)?;
    if !lm.is_file() {
        return Err(not_reg());
    }
    let mut reader = fs::File::open(src)?;
    let fm = reader.metadata()?;
    if !fm.is_file() || (lm.dev(), lm.ino()) != (fm.dev(), fm.ino()) {
        return Err(not_reg());
    }
    let writer = OpenOptions::new()
        .write(true)
        .create_new(true)
        .mode(0o755)
        .open(dst)?;
    if let Err(err) =
        stream_copy_verified(&mut reader, writer, dst, expected_bytes, expected_sha256)
    {
        let _ = fs::remove_file(dst);
        return Err(BuildError::Io(err));
    }
    Ok(())
}
