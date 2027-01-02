//! Problem-wide staleness evaluation across the three active dimensions
//! (toolchain identity, problem header, and import-closure content digests)
//! with explicit reserved slots for future library-set and Lake-manifest checks.
//!
//! Freshness is strictly content-addressed: unchanged toolchain identity and
//! dependency bytes remain [`Freshness::Fresh`] regardless of file timestamps
//! or outer package labels, while missing or unknown provenance is always
//! [`Freshness::Stale`] with [`StaleReason::UnknownProvenance`].

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use crate::problem::{LeanOption, ProblemHeader};
use crate::segment::UnitId;
use crate::sha256::sha256_bytes;
use crate::version::DepDigest;

/// Explicit marker for staleness dimensions reserved in the schema but not yet
/// implemented or evaluated (library sets and Lake project manifests).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum ReservedStalenessSlot {
    #[default]
    Unimplemented,
}

impl ReservedStalenessSlot {
    pub const fn is_evaluated(self) -> bool {
        false
    }
}

/// Content-addressed identity of the pinned Lean toolchain.
///
/// Includes `artifact_manifest_sha256` alongside `lean_version`, `git_commit`,
/// and `bignum_backend` so native ports sharing an upstream commit remain distinct.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct ToolchainIdentity {
    lean_version: String,
    git_commit: String,
    bignum_backend: String,
    artifact_manifest_sha256: DepDigest,
}

impl ToolchainIdentity {
    pub fn new(
        lean_version: impl Into<String>,
        git_commit: impl Into<String>,
        bignum_backend: impl Into<String>,
        artifact_manifest_sha256: DepDigest,
    ) -> Self {
        Self {
            lean_version: lean_version.into(),
            git_commit: git_commit.into(),
            bignum_backend: bignum_backend.into(),
            artifact_manifest_sha256,
        }
    }

    pub fn lean_version(&self) -> &str {
        &self.lean_version
    }

    pub fn git_commit(&self) -> &str {
        &self.git_commit
    }

    pub fn bignum_backend(&self) -> &str {
        &self.bignum_backend
    }

    pub const fn artifact_manifest_sha256(&self) -> DepDigest {
        self.artifact_manifest_sha256
    }

    pub fn digest(&self) -> DepDigest {
        let mut buf = Vec::new();
        push_len_prefixed(&mut buf, b"toolchain-v1");
        push_len_prefixed(&mut buf, self.lean_version.as_bytes());
        push_len_prefixed(&mut buf, self.git_commit.as_bytes());
        push_len_prefixed(&mut buf, self.bignum_backend.as_bytes());
        buf.extend_from_slice(self.artifact_manifest_sha256.as_bytes());
        DepDigest::from_bytes(sha256_bytes(&buf))
    }
}

/// Canonical fingerprint of a [`ProblemHeader`] (imports, whitelisted options,
/// and optional normalized preamble bytes).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct HeaderFingerprint {
    imports: Vec<String>,
    options: Vec<LeanOption>,
    preamble_sha256: Option<DepDigest>,
    digest: DepDigest,
}

impl HeaderFingerprint {
    pub fn from_header(header: &ProblemHeader) -> Self {
        let imports = header.imports().to_vec();
        let options = header.options().to_vec();
        let preamble_sha256 = header
            .preamble()
            .map(|p| DepDigest::from_bytes(*p.snapshot_sha256()));

        let mut buf = Vec::new();
        push_len_prefixed(&mut buf, b"header-v1");
        push_u64(&mut buf, imports.len() as u64);
        for imp in &imports {
            push_len_prefixed(&mut buf, imp.as_bytes());
        }
        push_u64(&mut buf, options.len() as u64);
        for opt in &options {
            push_len_prefixed(&mut buf, opt.name().as_bytes());
            push_len_prefixed(&mut buf, opt.value().to_string().as_bytes());
        }
        match preamble_sha256 {
            Some(d) => {
                buf.push(1);
                buf.extend_from_slice(d.as_bytes());
            }
            None => buf.push(0),
        }
        let digest = DepDigest::from_bytes(sha256_bytes(&buf));
        Self {
            imports,
            options,
            preamble_sha256,
            digest,
        }
    }

    pub fn imports(&self) -> &[String] {
        &self.imports
    }

    pub fn options(&self) -> &[LeanOption] {
        &self.options
    }

    pub const fn preamble_sha256(&self) -> Option<DepDigest> {
        self.preamble_sha256
    }

    pub const fn digest(&self) -> DepDigest {
        self.digest
    }
}

/// Content-addressed digest of a problem's entire import closure, keyed by
/// canonical sorted module name (`module_name -> content_sha256`).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct ImportClosureDigest {
    modules: BTreeMap<String, DepDigest>,
    digest: DepDigest,
}

impl ImportClosureDigest {
    pub fn new(modules: BTreeMap<String, DepDigest>) -> Self {
        let mut buf = Vec::new();
        push_len_prefixed(&mut buf, b"import-closure-v1");
        push_u64(&mut buf, modules.len() as u64);
        for (name, sha) in &modules {
            push_len_prefixed(&mut buf, name.as_bytes());
            buf.extend_from_slice(sha.as_bytes());
        }
        let digest = DepDigest::from_bytes(sha256_bytes(&buf));
        Self { modules, digest }
    }

    pub fn modules(&self) -> &BTreeMap<String, DepDigest> {
        &self.modules
    }

    pub const fn digest(&self) -> DepDigest {
        self.digest
    }

    /// Returns the sorted list of module names added, removed, or whose content
    /// digest changed between `self` and `other`.
    pub fn changed_modules(&self, other: &Self) -> Vec<String> {
        let mut all_keys: BTreeSet<&str> = BTreeSet::new();
        for k in self.modules.keys() {
            all_keys.insert(k.as_str());
        }
        for k in other.modules.keys() {
            all_keys.insert(k.as_str());
        }
        let mut changed = Vec::new();
        for k in all_keys {
            if self.modules.get(k) != other.modules.get(k) {
                changed.push(k.to_owned());
            }
        }
        changed
    }
}

/// Dependency provenance recorded alongside problem elaboration results.
///
/// Covers the three active dimensions (`toolchain`, `header`, `import_closure`)
/// and reserves explicit unevaluated slots for `library_set` and
/// `lake_manifest`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct DependencyProvenance {
    toolchain: ToolchainIdentity,
    header: HeaderFingerprint,
    import_closure: ImportClosureDigest,
    library_set: ReservedStalenessSlot,
    lake_manifest: ReservedStalenessSlot,
}

impl DependencyProvenance {
    pub fn new(
        toolchain: ToolchainIdentity,
        header: HeaderFingerprint,
        import_closure: ImportClosureDigest,
    ) -> Self {
        Self {
            toolchain,
            header,
            import_closure,
            library_set: ReservedStalenessSlot::Unimplemented,
            lake_manifest: ReservedStalenessSlot::Unimplemented,
        }
    }

    pub fn toolchain(&self) -> &ToolchainIdentity {
        &self.toolchain
    }

    pub fn header(&self) -> &HeaderFingerprint {
        &self.header
    }

    pub fn import_closure(&self) -> &ImportClosureDigest {
        &self.import_closure
    }

    pub const fn library_set_slot(&self) -> ReservedStalenessSlot {
        self.library_set
    }

    pub const fn lake_manifest_slot(&self) -> ReservedStalenessSlot {
        self.lake_manifest
    }

    /// Computes a single [`DepDigest`] combining all three active dimensions
    /// for embedding inside [`crate::version::VersionStamp`].
    pub fn combined_digest(&self) -> DepDigest {
        let mut buf = Vec::new();
        push_len_prefixed(&mut buf, b"dep-provenance-v1");
        buf.extend_from_slice(self.toolchain.digest().as_bytes());
        buf.extend_from_slice(self.header.digest().as_bytes());
        buf.extend_from_slice(self.import_closure.digest().as_bytes());
        DepDigest::from_bytes(sha256_bytes(&buf))
    }
}

/// Specific reason a problem's results are stale.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum StaleReason {
    ToolchainChanged {
        previous: ToolchainIdentity,
        current: ToolchainIdentity,
    },
    ProblemHeaderChanged {
        imports_changed: bool,
        options_changed: bool,
        preamble_changed: bool,
    },
    DependenciesChanged {
        changed_modules: Vec<String>,
    },
    UnknownProvenance,
}

impl StaleReason {
    /// Stable machine-readable staleness reason identifier aligned across krino.
    pub const fn code(&self) -> &'static str {
        match self {
            Self::ToolchainChanged { .. } => "toolchain_changed",
            Self::ProblemHeaderChanged { .. } => "problem_header_changed",
            Self::DependenciesChanged { .. } => "dependencies_changed",
            Self::UnknownProvenance => "unknown_provenance",
        }
    }
}

impl fmt::Display for StaleReason {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::ToolchainChanged { previous, current } => write!(
                f,
                "toolchain changed ({}/{} -> {}/{})",
                previous.lean_version(),
                previous.git_commit(),
                current.lean_version(),
                current.git_commit()
            ),
            Self::ProblemHeaderChanged {
                imports_changed,
                options_changed,
                preamble_changed,
            } => write!(
                f,
                "problem header changed (imports={imports_changed}, options={options_changed}, preamble={preamble_changed})"
            ),
            Self::DependenciesChanged { changed_modules } => {
                write!(f, "dependencies changed: {}", changed_modules.join(", "))
            }
            Self::UnknownProvenance => f.write_str("unknown or missing dependency provenance"),
        }
    }
}

/// Result of comparing recorded dependency provenance against current provenance.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Freshness {
    Fresh,
    Stale(Vec<StaleReason>),
}

/// Problem-wide freshness report attaching the affected unit list and explicit
/// unevaluated reserved slot names.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProblemFreshnessReport {
    freshness: Freshness,
    affected_units: Vec<UnitId>,
    unevaluated_slots: [&'static str; 2],
}

impl ProblemFreshnessReport {
    pub fn freshness(&self) -> &Freshness {
        &self.freshness
    }

    pub fn affected_units(&self) -> &[UnitId] {
        &self.affected_units
    }

    pub const fn unevaluated_slots(&self) -> &[&'static str; 2] {
        &self.unevaluated_slots
    }
}

/// Evaluates freshness across the three active dimensions.
///
/// Missing `recorded` or `current` provenance always returns
/// `Freshness::Stale(vec![StaleReason::UnknownProvenance])`.
pub fn evaluate_freshness(
    recorded: Option<&DependencyProvenance>,
    current: Option<&DependencyProvenance>,
) -> Freshness {
    let (Some(rec), Some(cur)) = (recorded, current) else {
        return Freshness::Stale(vec![StaleReason::UnknownProvenance]);
    };
    let mut reasons = Vec::new();
    if rec.toolchain != cur.toolchain {
        reasons.push(StaleReason::ToolchainChanged {
            previous: rec.toolchain.clone(),
            current: cur.toolchain.clone(),
        });
    }
    if rec.header != cur.header {
        reasons.push(StaleReason::ProblemHeaderChanged {
            imports_changed: rec.header.imports() != cur.header.imports(),
            options_changed: rec.header.options() != cur.header.options(),
            preamble_changed: rec.header.preamble_sha256() != cur.header.preamble_sha256(),
        });
    }
    if rec.import_closure != cur.import_closure {
        reasons.push(StaleReason::DependenciesChanged {
            changed_modules: rec.import_closure.changed_modules(&cur.import_closure),
        });
    }
    if reasons.is_empty() {
        Freshness::Fresh
    } else {
        Freshness::Stale(reasons)
    }
}

/// Evaluates problem-wide freshness, propagating any staleness to all units in
/// the problem because units share a single header and import closure.
pub fn evaluate_problem_freshness(
    recorded: Option<&DependencyProvenance>,
    current: Option<&DependencyProvenance>,
    problem_units: &[UnitId],
) -> ProblemFreshnessReport {
    let freshness = evaluate_freshness(recorded, current);
    let affected_units = match &freshness {
        Freshness::Fresh => Vec::new(),
        Freshness::Stale(_) => problem_units.to_vec(),
    };
    ProblemFreshnessReport {
        freshness,
        affected_units,
        unevaluated_slots: ["library_set", "lake_manifest"],
    }
}

fn push_u64(buf: &mut Vec<u8>, v: u64) {
    buf.extend_from_slice(&v.to_le_bytes());
}

fn push_len_prefixed(buf: &mut Vec<u8>, bytes: &[u8]) {
    push_u64(buf, bytes.len() as u64);
    buf.extend_from_slice(bytes);
}
