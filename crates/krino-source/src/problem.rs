//! Problem directories, strict-subset `problem.toml` parsing, safe option
//! whitelisting, deterministic pure virtual-module assembly, and synthetic-byte
//! diagnostic attribution.

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::fs;
use std::io::{self, Read};
#[cfg(unix)]
use std::os::unix::fs::MetadataExt;
#[cfg(target_os = "linux")]
use std::os::unix::fs::OpenOptionsExt;
#[cfg(all(
    target_os = "linux",
    not(any(target_arch = "x86_64", target_arch = "aarch64"))
))]
compile_error!("O_NOFOLLOW flag must be defined for this Linux architecture");
use std::path::{Path, PathBuf};

use crate::json::truncate_for_error;
use crate::lsp::{MAX_DIAGNOSTICS_PER_UNIT, PublishDiagnosticsNotification, RawLspDiagnostic};
use crate::position::{ByteRange, LenientAdjustment, PositionError, SourceIndex};
use crate::segment::{
    ModuleSegment, SegmentTable, UnitByteRange, UnitId, VirtualModuleIndex, VirtualRangeMapping,
};
use crate::sha256::sha256_bytes;
use crate::text::{
    MAX_LINE_BYTES, MAX_PROBLEM_BYTES, MAX_PROBLEM_UNITS, MAX_UNIT_BYTES, NormalizedSource,
    SourceTextError, SourceTextLimits,
};

pub const PROBLEM_MANIFEST_SCHEMA_VERSION: u32 = 1;
pub const MAX_MANIFEST_BYTES: usize = 64 * 1024;
pub const MAX_HEADER_IMPORTS: usize = 64;
pub const MAX_HEADER_OPTIONS: usize = 64;

/// Named zero-effect sentinel closing `[header].imports` before `options` and
/// `preamble` when a preamble is present, preventing `preamble` from smuggling
/// `import`, `prelude`, or `module` directives past `[header].imports`.
pub const HEADER_PREAMBLE_SENTINEL: &str = "section _krino_pre\nend _krino_pre\n";

/// Named zero-effect sentinel closing the problem header before unit 1.
pub const HEADER_SENTINEL: &str = "section _krino_hdr\nend _krino_hdr\n";

/// Named zero-effect separator inserted between adjacent proof units.
pub const UNIT_SEPARATOR: &str = "section _krino_sep\nend _krino_sep\n";

/// Explicit whitelist of safe boolean Lean frontend options in `[header].options`.
pub const ALLOWED_BOOL_OPTIONS: &[&str] = &[
    "autoImplicit",
    "relaxedAutoImplicit",
    "pp.all",
    "pp.explicit",
    "pp.universes",
    "pp.coercions",
    "pp.funBinderTypes",
    "pp.piBinderTypes",
    "pp.proofs",
    "pp.unicode.fun",
    "linter.unusedVariables",
    "linter.deprecated",
];

/// Explicit whitelist of safe bounded positive-integer Lean frontend options.
pub const ALLOWED_NAT_OPTIONS: &[(&str, u64, u64)] = &[
    ("maxHeartbeats", 1, 10_000_000),
    ("maxRecDepth", 1, 10_000),
    ("synthInstance.maxHeartbeats", 1, 10_000_000),
    ("synthInstance.maxSize", 1, 10_000),
];

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum LeanOptionValue {
    Bool(bool),
    Nat(u64),
}

impl fmt::Display for LeanOptionValue {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Bool(b) => write!(f, "{b}"),
            Self::Nat(n) => write!(f, "{n}"),
        }
    }
}

/// Validated whitelisted Lean frontend option (`set_option <name> <value>`).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct LeanOption {
    name: String,
    value: LeanOptionValue,
}

impl LeanOption {
    pub fn name(&self) -> &str {
        &self.name
    }

    pub const fn value(&self) -> LeanOptionValue {
        self.value
    }

    pub fn parse_whitelisted(raw: &str) -> Result<Self, ProblemError> {
        let preview = || truncate_for_error(raw);
        let Some((name, val_str)) = raw.split_once('=') else {
            return Err(ProblemError::InvalidOption {
                entry: preview(),
                detail: "expected 'name=value'".to_owned(),
            });
        };
        let (name, val_str) = (name.trim(), val_str.trim());
        if ALLOWED_BOOL_OPTIONS.contains(&name) {
            let value = match val_str {
                "true" => LeanOptionValue::Bool(true),
                "false" => LeanOptionValue::Bool(false),
                _ => {
                    return Err(ProblemError::InvalidOption {
                        entry: preview(),
                        detail: format!("boolean option '{name}' requires 'true' or 'false'"),
                    });
                }
            };
            return Ok(Self {
                name: name.to_owned(),
                value,
            });
        }
        if let Some(&(_, min, max)) = ALLOWED_NAT_OPTIONS.iter().find(|&&(n, _, _)| n == name) {
            if val_str.is_empty() || !val_str.bytes().all(|b| b.is_ascii_digit()) {
                return Err(ProblemError::InvalidOption {
                    entry: preview(),
                    detail: format!("integer option '{name}' requires unsigned digits"),
                });
            }
            let n: u64 = val_str.parse().map_err(|_| ProblemError::InvalidOption {
                entry: preview(),
                detail: format!("integer option '{name}' overflowed u64"),
            })?;
            if !(min..=max).contains(&n) {
                return Err(ProblemError::InvalidOption {
                    entry: preview(),
                    detail: format!("integer option '{name}' must be in {min}..={max}"),
                });
            }
            return Ok(Self {
                name: name.to_owned(),
                value: LeanOptionValue::Nat(n),
            });
        }
        Err(ProblemError::DisallowedOption {
            name: truncate_for_error(name),
        })
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ProblemError {
    ManifestSyntax {
        line: u32,
        detail: String,
    },
    UnsupportedSchemaVersion {
        found: u32,
        expected: u32,
    },
    KeyError {
        section: String,
        key: String,
        detail: &'static str,
    },
    InvalidField {
        field: &'static str,
        value: String,
        detail: String,
    },
    DisallowedOption {
        name: String,
    },
    InvalidOption {
        entry: String,
        detail: String,
    },
    LimitExceeded {
        what: &'static str,
        found: usize,
        max: usize,
    },
    EmptyUnits,
    SourceText {
        context: String,
        error: SourceTextError,
    },
    Io {
        path: String,
        detail: String,
    },
    Position(PositionError),
}

impl fmt::Display for ProblemError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::ManifestSyntax { line, detail } => write!(f, "problem.toml:{line}: {detail}"),
            Self::UnsupportedSchemaVersion { found, expected } => {
                write!(
                    f,
                    "unsupported schema_version {found} (expected {expected})"
                )
            }
            Self::KeyError {
                section,
                key,
                detail,
            } => write!(f, "{detail} '{key}' in {section}"),
            Self::InvalidField {
                field,
                value,
                detail,
            } => {
                write!(f, "invalid {field} '{value}': {detail}")
            }
            Self::DisallowedOption { name } => write!(f, "option '{name}' is not whitelisted"),
            Self::InvalidOption { entry, detail } => {
                write!(f, "invalid option '{entry}': {detail}")
            }
            Self::LimitExceeded { what, found, max } => write!(f, "{what} {found} exceeds {max}"),
            Self::EmptyUnits => f.write_str("problem must declare at least one unit"),
            Self::SourceText { context, error } => write!(f, "{context}: {error}"),
            Self::Io { path, detail } => write!(f, "I/O error for '{path}': {detail}"),
            Self::Position(err) => write!(f, "assembly position error: {err}"),
        }
    }
}

impl std::error::Error for ProblemError {}

/// Validated problem header shared across all proof units.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ProblemHeader {
    imports: Vec<String>,
    options: Vec<LeanOption>,
    preamble: Option<NormalizedSource>,
}

impl ProblemHeader {
    pub fn new(
        imports: Vec<String>,
        options: Vec<LeanOption>,
        preamble_raw: Option<&[u8]>,
    ) -> Result<Self, ProblemError> {
        if imports.len() > MAX_HEADER_IMPORTS {
            return Err(ProblemError::LimitExceeded {
                what: "header imports",
                found: imports.len(),
                max: MAX_HEADER_IMPORTS,
            });
        }
        let mut seen_imports = BTreeSet::new();
        for m in &imports {
            validate_lean_module_name(m)?;
            if !seen_imports.insert(m.as_str()) {
                return Err(ProblemError::InvalidField {
                    field: "import",
                    value: truncate_for_error(m),
                    detail: "duplicate import".to_owned(),
                });
            }
        }
        if options.len() > MAX_HEADER_OPTIONS {
            return Err(ProblemError::LimitExceeded {
                what: "header options",
                found: options.len(),
                max: MAX_HEADER_OPTIONS,
            });
        }
        let mut seen_opts = BTreeSet::new();
        for opt in &options {
            if !seen_opts.insert(opt.name()) {
                return Err(ProblemError::InvalidOption {
                    entry: truncate_for_error(opt.name()),
                    detail: "duplicate option".to_owned(),
                });
            }
        }
        let preamble = match preamble_raw {
            Some(raw) if !raw.is_empty() => {
                Some(NormalizedSource::ingest_unit_bytes(raw).map_err(|error| {
                    ProblemError::SourceText {
                        context: "header preamble".to_owned(),
                        error,
                    }
                })?)
            }
            _ => None,
        };
        Ok(Self {
            imports,
            options,
            preamble,
        })
    }

    pub fn imports(&self) -> &[String] {
        &self.imports
    }
    pub fn options(&self) -> &[LeanOption] {
        &self.options
    }
    pub fn preamble(&self) -> Option<&NormalizedSource> {
        self.preamble.as_ref()
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UnitManifestEntry {
    id: UnitId,
    file: String,
}

impl UnitManifestEntry {
    pub fn id(&self) -> &UnitId {
        &self.id
    }
    pub fn file(&self) -> &str {
        &self.file
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProblemManifest {
    schema_version: u32,
    header: ProblemHeader,
    units: Vec<UnitManifestEntry>,
}

impl ProblemManifest {
    pub const fn schema_version(&self) -> u32 {
        self.schema_version
    }
    pub fn header(&self) -> &ProblemHeader {
        &self.header
    }
    pub fn units(&self) -> &[UnitManifestEntry] {
        &self.units
    }
}

/// One validated proof unit inside a [`ProblemSnapshot`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProblemUnit {
    id: UnitId,
    relative_path: Option<String>,
    source: NormalizedSource,
}

impl ProblemUnit {
    pub fn new(
        id: &str,
        relative_path: Option<String>,
        source: NormalizedSource,
    ) -> Result<Self, ProblemError> {
        let id = validate_manifest_unit_id(id)?;
        if let Some(rel) = &relative_path {
            validate_relative_lean_path(rel)?;
        }
        let raw_len = source.raw_byte_len();
        if raw_len > MAX_UNIT_BYTES {
            return Err(ProblemError::SourceText {
                context: format!("unit '{id}'"),
                error: SourceTextError::ExceedsMaxBytes {
                    len: raw_len,
                    max_bytes: MAX_UNIT_BYTES,
                },
            });
        }
        for (idx, line) in source.text().split('\n').enumerate() {
            if line.len() > MAX_LINE_BYTES {
                return Err(ProblemError::SourceText {
                    context: format!("unit '{id}'"),
                    error: SourceTextError::LineExceedsMaxBytes {
                        line: (idx + 1) as u32,
                        len: line.len(),
                        max_line_bytes: MAX_LINE_BYTES,
                    },
                });
            }
        }
        Ok(Self {
            id,
            relative_path,
            source,
        })
    }

    pub fn id(&self) -> &UnitId {
        &self.id
    }
    pub fn relative_path(&self) -> Option<&str> {
        self.relative_path.as_deref()
    }
    pub fn source(&self) -> &NormalizedSource {
        &self.source
    }
}

/// Validated immutable snapshot of a problem's header and ordered proof units.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProblemSnapshot {
    header: ProblemHeader,
    units: Vec<ProblemUnit>,
    total_raw_bytes: usize,
    problem_sha256: [u8; 32],
}

impl ProblemSnapshot {
    pub fn from_parts(
        header: ProblemHeader,
        units: Vec<ProblemUnit>,
    ) -> Result<Self, ProblemError> {
        if units.is_empty() {
            return Err(ProblemError::EmptyUnits);
        }
        if units.len() > MAX_PROBLEM_UNITS {
            return Err(ProblemError::LimitExceeded {
                what: "problem units",
                found: units.len(),
                max: MAX_PROBLEM_UNITS,
            });
        }
        let mut seen = BTreeSet::new();
        let mut total_raw_bytes = header.preamble().map_or(0, NormalizedSource::raw_byte_len);
        let mut digest_in = Vec::new();
        for imp in header.imports() {
            digest_in.extend_from_slice(format!("import:{imp}\n").as_bytes());
        }
        for opt in header.options() {
            digest_in.extend_from_slice(format!("opt:{}={}\n", opt.name(), opt.value()).as_bytes());
        }
        if let Some(p) = header.preamble() {
            digest_in.extend_from_slice(b"preamble:");
            digest_in.extend_from_slice(p.snapshot_sha256());
            digest_in.push(b'\n');
        }
        for unit in &units {
            if !seen.insert(unit.id().clone()) {
                return Err(ProblemError::InvalidField {
                    field: "unit id",
                    value: unit.id().as_str().to_owned(),
                    detail: "duplicate unit id".to_owned(),
                });
            }
            total_raw_bytes = total_raw_bytes.saturating_add(unit.source().raw_byte_len());
            digest_in.extend_from_slice(b"unit:");
            digest_in.extend_from_slice(unit.id().as_str().as_bytes());
            digest_in.push(b':');
            digest_in.extend_from_slice(unit.source().snapshot_sha256());
            digest_in.push(b'\n');
        }
        if total_raw_bytes > MAX_PROBLEM_BYTES {
            return Err(ProblemError::LimitExceeded {
                what: "problem bytes",
                found: total_raw_bytes,
                max: MAX_PROBLEM_BYTES,
            });
        }
        Ok(Self {
            header,
            units,
            total_raw_bytes,
            problem_sha256: sha256_bytes(&digest_in),
        })
    }

    pub fn load_dir(dir: &Path) -> Result<Self, ProblemError> {
        let dir_clean = ensure_regular_dir(dir)?;
        let manifest_bytes =
            read_bounded_no_symlink(&dir_clean.join("problem.toml"), MAX_MANIFEST_BYTES)?;
        let manifest = parse_problem_manifest(&manifest_bytes)?;
        let mut total_raw = manifest
            .header
            .preamble()
            .map_or(0, NormalizedSource::raw_byte_len);
        let mut units = Vec::with_capacity(manifest.units.len());
        for entry in manifest.units {
            let path = resolve_safe_relative_path(&dir_clean, &entry.file)?;
            let raw = read_bounded_no_symlink(&path, MAX_UNIT_BYTES)?;
            total_raw = total_raw.saturating_add(raw.len());
            if total_raw > MAX_PROBLEM_BYTES {
                return Err(ProblemError::LimitExceeded {
                    what: "problem bytes",
                    found: total_raw,
                    max: MAX_PROBLEM_BYTES,
                });
            }
            let source = NormalizedSource::ingest_bytes(&raw, SourceTextLimits::UNIT_DEFAULT)
                .map_err(|error| ProblemError::SourceText {
                    context: format!("unit '{}' ({})", entry.id, entry.file),
                    error,
                })?;
            units.push(ProblemUnit {
                id: entry.id,
                relative_path: Some(entry.file),
                source,
            });
        }
        Self::from_parts(manifest.header, units)
    }

    pub fn load_single_file(path: &Path, header: ProblemHeader) -> Result<Self, ProblemError> {
        let rel = path
            .file_name()
            .and_then(|n| n.to_str())
            .map(str::to_owned)
            .ok_or_else(|| ProblemError::InvalidField {
                field: "unit path",
                value: truncate_for_error(&path.to_string_lossy()),
                detail: "standalone file must have a valid UTF-8 '.lean' filename".to_owned(),
            })?;
        validate_relative_lean_path(&rel)?;
        let raw = read_bounded_no_symlink(path, MAX_UNIT_BYTES)?;
        let source = NormalizedSource::ingest_bytes(&raw, SourceTextLimits::UNIT_DEFAULT).map_err(
            |error| ProblemError::SourceText {
                context: path.display().to_string(),
                error,
            },
        )?;
        let unit = ProblemUnit::new("main", Some(rel), source)?;
        Self::from_parts(header, vec![unit])
    }

    pub fn header(&self) -> &ProblemHeader {
        &self.header
    }

    pub fn units(&self) -> &[ProblemUnit] {
        &self.units
    }

    pub const fn total_raw_bytes(&self) -> usize {
        self.total_raw_bytes
    }

    pub const fn problem_sha256(&self) -> &[u8; 32] {
        &self.problem_sha256
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum SyntheticAttribution {
    Exact,
    AttachedToPrecedingUnitEnd,
    ExtendsIntoSeparator,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum DiagnosticOwner {
    Header {
        virtual_range: ByteRange,
    },
    Unit {
        range: UnitByteRange,
        attribution: SyntheticAttribution,
    },
    CrossBoundary {
        virtual_range: ByteRange,
        touched_units: Vec<UnitByteRange>,
    },
}

/// Typed key for per-bucket diagnostic truncation counts (cannot collide with unit IDs).
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum DiagnosticBucket {
    Header,
    Unit(UnitId),
    CrossBoundary,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct UnitAssemblyBounds {
    pub id: UnitId,
    pub unit_virtual_range: ByteRange,
    pub unit_byte_len: usize,
    pub leading_ws_boundary_byte: usize,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AssembledModule {
    index: VirtualModuleIndex,
    header_sentinel_range: ByteRange,
    header_sentinel_end_line_start: usize,
    unit_bounds: Vec<UnitAssemblyBounds>,
    virtual_sha256: [u8; 32],
}

impl AssembledModule {
    pub fn text(&self) -> &str {
        self.index.source().text()
    }
    pub fn index(&self) -> &VirtualModuleIndex {
        &self.index
    }
    pub const fn header_sentinel_range(&self) -> ByteRange {
        self.header_sentinel_range
    }
    pub const fn header_sentinel_end_line_start(&self) -> usize {
        self.header_sentinel_end_line_start
    }
    pub fn unit_bounds(&self) -> &[UnitAssemblyBounds] {
        &self.unit_bounds
    }
    pub const fn virtual_sha256(&self) -> &[u8; 32] {
        &self.virtual_sha256
    }

    /// Attributes a virtual-module diagnostic byte range without dropping
    /// diagnostics that land on assembler-inserted separator bytes.
    pub fn attribute_virtual_range(&self, vr: ByteRange) -> Result<DiagnosticOwner, PositionError> {
        match self.index.segments().virtual_range_to_mapping(vr)? {
            VirtualRangeMapping::SingleUnit(range) => Ok(DiagnosticOwner::Unit {
                range,
                attribution: SyntheticAttribution::Exact,
            }),
            VirtualRangeMapping::HeaderOnly(virtual_range) => {
                Ok(DiagnosticOwner::Header { virtual_range })
            }
            VirtualRangeMapping::SyntheticOnly(virtual_range) => {
                if virtual_range.start() < self.header_sentinel_range.end() {
                    return Ok(DiagnosticOwner::Header { virtual_range });
                }
                if let Some(prev) = self
                    .unit_bounds
                    .iter()
                    .rev()
                    .find(|b| b.unit_virtual_range.end() <= virtual_range.start())
                {
                    return Ok(DiagnosticOwner::Unit {
                        range: UnitByteRange::new(
                            prev.id.clone(),
                            ByteRange::point(prev.unit_byte_len),
                        ),
                        attribution: SyntheticAttribution::AttachedToPrecedingUnitEnd,
                    });
                }
                Ok(DiagnosticOwner::Header { virtual_range })
            }
            VirtualRangeMapping::CrossBoundary {
                virtual_range,
                touched_units,
            } => {
                if touched_units.is_empty()
                    && virtual_range.end() <= self.header_sentinel_range.end()
                {
                    return Ok(DiagnosticOwner::Header { virtual_range });
                }
                if touched_units.len() == 1
                    && virtual_range.start() >= self.header_sentinel_range.end()
                    && let Some(idx) = self
                        .unit_bounds
                        .iter()
                        .position(|b| b.id == touched_units[0].unit)
                {
                    let bound = &self.unit_bounds[idx];
                    let before_next_unit = self
                        .unit_bounds
                        .get(idx + 1)
                        .is_none_or(|next| virtual_range.end() <= next.unit_virtual_range.start());
                    if virtual_range.start() >= bound.unit_virtual_range.start() && before_next_unit
                    {
                        return Ok(DiagnosticOwner::Unit {
                            range: touched_units[0].clone(),
                            attribution: SyntheticAttribution::ExtendsIntoSeparator,
                        });
                    }
                }
                Ok(DiagnosticOwner::CrossBoundary {
                    virtual_range,
                    touched_units,
                })
            }
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AttributedDiagnostic {
    pub owner: DiagnosticOwner,
    pub adjustments: Vec<LenientAdjustment>,
    pub raw: RawLspDiagnostic,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AttributedDiagnosticsBatch {
    pub version: Option<i64>,
    pub diagnostics: Vec<AttributedDiagnostic>,
    pub truncated_buckets: BTreeMap<DiagnosticBucket, usize>,
}

/// Maps raw LSP diagnostics onto an [`AssembledModule`] using `fullRange` when
/// present (falling back to `range`), preserving lenient position adjustments,
/// and enforcing [`MAX_DIAGNOSTICS_PER_UNIT`] (`1024`) per [`DiagnosticBucket`].
pub fn attribute_diagnostics(
    assembled: &AssembledModule,
    notif: &PublishDiagnosticsNotification,
) -> Result<AttributedDiagnosticsBatch, PositionError> {
    let mut counts: BTreeMap<DiagnosticBucket, usize> = BTreeMap::new();
    let mut truncated_buckets: BTreeMap<DiagnosticBucket, usize> = BTreeMap::new();
    let mut out = Vec::new();
    for raw in &notif.diagnostics {
        let target_range = raw.full_range.unwrap_or(raw.range);
        let utf8 = assembled
            .index()
            .source()
            .lsp_range_to_utf8_lenient(target_range);
        let owner = assembled.attribute_virtual_range(utf8.value)?;
        let bucket = match &owner {
            DiagnosticOwner::Unit { range, .. } => DiagnosticBucket::Unit(range.unit.clone()),
            DiagnosticOwner::Header { .. } => DiagnosticBucket::Header,
            DiagnosticOwner::CrossBoundary { .. } => DiagnosticBucket::CrossBoundary,
        };
        let count = counts.entry(bucket.clone()).or_insert(0);
        *count += 1;
        if *count <= MAX_DIAGNOSTICS_PER_UNIT {
            out.push(AttributedDiagnostic {
                owner,
                adjustments: utf8.adjustments,
                raw: raw.clone(),
            });
        } else {
            truncated_buckets.insert(bucket, *count);
        }
    }
    Ok(AttributedDiagnosticsBatch {
        version: notif.version,
        diagnostics: out,
        truncated_buckets,
    })
}

/// Pure, deterministic virtual-module assembler.
pub fn assemble_problem(problem: &ProblemSnapshot) -> Result<AssembledModule, ProblemError> {
    let mut text = String::new();
    let mut segments = Vec::new();

    for imp in problem.header().imports() {
        text.push_str("import ");
        text.push_str(imp);
        text.push('\n');
    }
    if !text.is_empty() {
        segments.push(ModuleSegment::header(
            ByteRange::new(0, text.len()).map_err(ProblemError::Position)?,
        ));
    }

    // Close Lean's module header structurally before options/preamble whenever a
    // preamble is present so `preamble` cannot smuggle `import`/`prelude`/`module`.
    if problem.header().preamble().is_some() {
        let pre_start = text.len();
        text.push_str(HEADER_PREAMBLE_SENTINEL);
        segments.push(ModuleSegment::synthetic(
            ByteRange::new(pre_start, text.len()).map_err(ProblemError::Position)?,
        ));
    }

    let hdr_rest_start = text.len();
    for opt in problem.header().options() {
        text.push_str(&format!("set_option {} {}\n", opt.name(), opt.value()));
    }
    if let Some(p) = problem.header().preamble() {
        text.push_str(p.text());
        if !p.text().ends_with('\n') {
            text.push('\n');
        }
    }
    if text.len() > hdr_rest_start {
        segments.push(ModuleSegment::header(
            ByteRange::new(hdr_rest_start, text.len()).map_err(ProblemError::Position)?,
        ));
    }

    let sent_start = text.len();
    let header_sentinel_end_line_start = sent_start + "section _krino_hdr\n".len();
    text.push_str(HEADER_SENTINEL);
    let header_sentinel_range =
        ByteRange::new(sent_start, text.len()).map_err(ProblemError::Position)?;
    segments.push(ModuleSegment::synthetic(header_sentinel_range));

    let mut unit_bounds = Vec::with_capacity(problem.units().len());
    let mut next_ws_boundary = header_sentinel_end_line_start;
    for (idx, unit) in problem.units().iter().enumerate() {
        let u_start = text.len();
        let u_text = unit.source().text();
        text.push_str(u_text);
        let u_range = ByteRange::new(u_start, text.len()).map_err(ProblemError::Position)?;
        segments.push(ModuleSegment::unit(u_range, unit.id().clone(), 0));
        unit_bounds.push(UnitAssemblyBounds {
            id: unit.id().clone(),
            unit_virtual_range: u_range,
            unit_byte_len: u_text.len(),
            leading_ws_boundary_byte: next_ws_boundary,
        });
        let is_last = idx + 1 == problem.units().len();
        let needs_nl = !u_text.is_empty() && !u_text.ends_with('\n');
        if !is_last || needs_nl {
            let sep_start = text.len();
            if needs_nl {
                text.push('\n');
            }
            if !is_last {
                next_ws_boundary = text.len() + "section _krino_sep\n".len();
                text.push_str(UNIT_SEPARATOR);
            }
            segments.push(ModuleSegment::synthetic(
                ByteRange::new(sep_start, text.len()).map_err(ProblemError::Position)?,
            ));
        }
    }

    let virtual_sha256 = sha256_bytes(text.as_bytes());
    let table = SegmentTable::new(text.len(), segments).map_err(ProblemError::Position)?;
    let source = SourceIndex::new(text).map_err(ProblemError::Position)?;
    let index = VirtualModuleIndex::new(source, table).map_err(ProblemError::Position)?;
    Ok(AssembledModule {
        index,
        header_sentinel_range,
        header_sentinel_end_line_start,
        unit_bounds,
        virtual_sha256,
    })
}

fn validate_lean_module_name(module: &str) -> Result<(), ProblemError> {
    let bad = || ProblemError::InvalidField {
        field: "import",
        value: truncate_for_error(module),
        detail: "invalid ASCII Lean module name".to_owned(),
    };
    if module.is_empty() || module.len() > 256 {
        return Err(bad());
    }
    for seg in module.split('.') {
        let mut chars = seg.chars();
        let Some(first) = chars.next() else {
            return Err(bad());
        };
        if !(first.is_ascii_alphabetic() || first == '_')
            || !chars.all(|c| c.is_ascii_alphanumeric() || matches!(c, '_' | '\''))
        {
            return Err(bad());
        }
    }
    Ok(())
}

fn validate_manifest_unit_id(raw: &str) -> Result<UnitId, ProblemError> {
    if raw.is_empty()
        || raw.len() > 128
        || raw == "."
        || raw == ".."
        || raw.starts_with('-')
        || !raw
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'-' | b'.'))
    {
        return Err(ProblemError::InvalidField {
            field: "unit id",
            value: truncate_for_error(raw),
            detail: "must be 1..=128 ASCII [A-Za-z0-9_.-] bytes, not '.', '..', or leading '-'"
                .to_owned(),
        });
    }
    UnitId::new(raw).map_err(|_| ProblemError::InvalidField {
        field: "unit id",
        value: truncate_for_error(raw),
        detail: "invalid unit id".to_owned(),
    })
}

fn validate_relative_lean_path(raw: &str) -> Result<(), ProblemError> {
    let err = |detail: &str| ProblemError::InvalidField {
        field: "unit path",
        value: truncate_for_error(raw),
        detail: detail.to_owned(),
    };
    if raw.is_empty() || raw.len() > 512 {
        return Err(err("path must be 1..=512 bytes"));
    }
    if raw.contains('\0')
        || raw.contains('\\')
        || raw.contains(':')
        || raw.chars().any(char::is_control)
    {
        return Err(err("forbidden control char, ':', or backslash"));
    }
    if raw.starts_with('/') || raw.ends_with('/') {
        return Err(err(
            "unit file path must be relative with no leading/trailing '/'",
        ));
    }
    if !raw.ends_with(".lean") {
        return Err(err("unit file must end with '.lean'"));
    }
    for seg in raw.split('/') {
        if seg.is_empty() || seg == "." || seg == ".." {
            return Err(err("only normal non-empty relative path segments allowed"));
        }
    }
    Ok(())
}

fn ensure_regular_dir(dir: &Path) -> Result<PathBuf, ProblemError> {
    let clean = dir.components().as_path().to_path_buf();
    let meta = fs::symlink_metadata(&clean).map_err(|e| ProblemError::Io {
        path: clean.display().to_string(),
        detail: e.to_string(),
    })?;
    if meta.file_type().is_symlink() || !meta.is_dir() {
        return Err(ProblemError::Io {
            path: clean.display().to_string(),
            detail: "problem root must be a regular directory, not a symlink".to_owned(),
        });
    }
    Ok(clean)
}

fn resolve_safe_relative_path(root: &Path, rel: &str) -> Result<PathBuf, ProblemError> {
    let mut cur = root.to_path_buf();
    let segs: Vec<&str> = rel.split('/').collect();
    for (idx, seg) in segs.iter().enumerate() {
        cur.push(seg);
        let meta = fs::symlink_metadata(&cur).map_err(|e| ProblemError::Io {
            path: cur.display().to_string(),
            detail: e.to_string(),
        })?;
        if meta.file_type().is_symlink() {
            return Err(ProblemError::Io {
                path: cur.display().to_string(),
                detail: "symlinks are forbidden in problem directories".to_owned(),
            });
        }
        if idx + 1 < segs.len() && !meta.is_dir() {
            return Err(ProblemError::Io {
                path: cur.display().to_string(),
                detail: "expected directory component".to_owned(),
            });
        }
    }
    Ok(cur)
}

fn read_bounded_no_symlink(path: &Path, max_bytes: usize) -> Result<Vec<u8>, ProblemError> {
    let io_err = |detail: String| ProblemError::Io {
        path: path.display().to_string(),
        detail,
    };
    let meta = fs::symlink_metadata(path).map_err(|e| io_err(e.to_string()))?;
    if !meta.is_file() {
        return Err(io_err("path is not a regular file".to_owned()));
    }
    let mut opts = fs::OpenOptions::new();
    opts.read(true);
    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    opts.custom_flags(0o400000 | 0o4000); // O_NOFOLLOW | O_NONBLOCK
    #[cfg(all(target_os = "linux", target_arch = "aarch64"))]
    opts.custom_flags(0o100000 | 0o4000); // O_NOFOLLOW | O_NONBLOCK
    let file = opts.open(path).map_err(|e| {
        if e.kind() == io::ErrorKind::NotFound {
            io_err("file not found".to_owned())
        } else {
            io_err(e.to_string())
        }
    })?;
    let fmeta = file.metadata().map_err(|e| io_err(e.to_string()))?;
    if !fmeta.is_file() {
        return Err(io_err("path is not a regular file".to_owned()));
    }
    #[cfg(unix)]
    if fmeta.dev() != meta.dev() || fmeta.ino() != meta.ino() {
        return Err(io_err(
            "file changed between symlink check and open".to_owned(),
        ));
    }
    let mut buf = Vec::with_capacity(max_bytes.min(4096));
    file.take(max_bytes.saturating_add(1) as u64)
        .read_to_end(&mut buf)
        .map_err(|e| io_err(e.to_string()))?;
    if buf.len() > max_bytes {
        return Err(ProblemError::SourceText {
            context: path.display().to_string(),
            error: SourceTextError::ExceedsMaxBytes {
                len: buf.len(),
                max_bytes,
            },
        });
    }
    Ok(buf)
}

fn set_once<T>(slot: &mut Option<T>, section: &str, key: &str, val: T) -> Result<(), ProblemError> {
    if slot.is_some() {
        return Err(ProblemError::KeyError {
            section: section.to_owned(),
            key: truncate_for_error(key),
            detail: "duplicate key",
        });
    }
    *slot = Some(val);
    Ok(())
}

/// Parses raw `problem.toml` bytes under the documented strict TOML subset.
pub fn parse_problem_manifest(raw: &[u8]) -> Result<ProblemManifest, ProblemError> {
    if raw.len() > MAX_MANIFEST_BYTES {
        return Err(ProblemError::LimitExceeded {
            what: "problem.toml bytes",
            found: raw.len(),
            max: MAX_MANIFEST_BYTES,
        });
    }
    if raw.contains(&0) {
        return Err(ProblemError::ManifestSyntax {
            line: 1,
            detail: "NUL byte forbidden".into(),
        });
    }
    let norm = NormalizedSource::ingest_bytes(
        raw,
        SourceTextLimits {
            max_bytes: MAX_MANIFEST_BYTES,
            max_line_bytes: MAX_LINE_BYTES,
        },
    )
    .map_err(|error| ProblemError::SourceText {
        context: "problem.toml".into(),
        error,
    })?;

    let mut cur = TomlCursor {
        src: norm.text(),
        bytes: norm.text().as_bytes(),
        pos: 0,
        line: 1,
    };
    let (mut sec, mut seen_hdr) = (Section::Root, false);
    let (mut schema_version, mut imports, mut options, mut preamble) = (None, None, None, None);
    let (mut units, mut cur_id, mut cur_file) = (Vec::new(), None, None);

    let flush_unit = |units: &mut Vec<UnitManifestEntry>,
                      id: &mut Option<UnitId>,
                      file: &mut Option<String>|
     -> Result<(), ProblemError> {
        let id = id.take().ok_or_else(|| ProblemError::KeyError {
            section: "[[units]]".into(),
            key: "id".into(),
            detail: "missing required key",
        })?;
        let file = file.take().ok_or_else(|| ProblemError::KeyError {
            section: "[[units]]".into(),
            key: "file".into(),
            detail: "missing required key",
        })?;
        validate_relative_lean_path(&file)?;
        units.push(UnitManifestEntry { id, file });
        if units.len() > MAX_PROBLEM_UNITS {
            return Err(ProblemError::LimitExceeded {
                what: "problem units",
                found: units.len(),
                max: MAX_PROBLEM_UNITS,
            });
        }
        Ok(())
    };

    loop {
        cur.skip_ws_and_comments()?;
        let Some(b) = cur.peek() else { break };
        let line = cur.line;
        if b == b'[' {
            if sec == Section::Unit {
                flush_unit(&mut units, &mut cur_id, &mut cur_file)?;
            }
            if cur.starts_with(b"[[") {
                cur.advance(2);
                let name = cur.read_table_name(b"]]")?;
                if name != "units" {
                    return Err(
                        cur.syn(line, format!("unknown '[[{}]]'", truncate_for_error(&name)))
                    );
                }
                cur.expect_line_end()?;
                sec = Section::Unit;
            } else {
                cur.advance(1);
                let name = cur.read_table_name(b"]")?;
                if name != "header" {
                    return Err(cur.syn(line, format!("unknown '[{}]'", truncate_for_error(&name))));
                }
                if seen_hdr {
                    return Err(ProblemError::KeyError {
                        section: "root".into(),
                        key: "[header]".into(),
                        detail: "duplicate table",
                    });
                }
                seen_hdr = true;
                cur.expect_line_end()?;
                sec = Section::Header;
            }
            continue;
        }
        let key = cur.read_bare_key()?;
        cur.skip_inline_ws();
        if cur.peek() != Some(b'=') {
            return Err(cur.syn(
                line,
                format!("expected '=' after '{}'", truncate_for_error(&key)),
            ));
        }
        cur.advance(1);
        cur.skip_inline_ws();
        match (sec, key.as_str()) {
            (Section::Root, "schema_version") => {
                let ver = cur.read_u32()?;
                cur.expect_line_end()?;
                if ver != PROBLEM_MANIFEST_SCHEMA_VERSION {
                    return Err(ProblemError::UnsupportedSchemaVersion {
                        found: ver,
                        expected: PROBLEM_MANIFEST_SCHEMA_VERSION,
                    });
                }
                set_once(&mut schema_version, "root", "schema_version", ver)?;
            }
            (Section::Header, "imports") => {
                let list = cur.read_string_array(MAX_HEADER_IMPORTS)?;
                cur.expect_line_end()?;
                set_once(&mut imports, "[header]", "imports", list)?;
            }
            (Section::Header, "options") => {
                let list = cur.read_string_array(MAX_HEADER_OPTIONS)?;
                cur.expect_line_end()?;
                let parsed: Result<Vec<_>, _> = list
                    .iter()
                    .map(|s| LeanOption::parse_whitelisted(s))
                    .collect();
                set_once(&mut options, "[header]", "options", parsed?)?;
            }
            (Section::Header, "preamble") => {
                let s = cur.read_string(true)?;
                cur.expect_line_end()?;
                set_once(&mut preamble, "[header]", "preamble", s)?;
            }
            (Section::Unit, "id") => {
                let s = cur.read_string(false)?;
                cur.expect_line_end()?;
                set_once(
                    &mut cur_id,
                    "[[units]]",
                    "id",
                    validate_manifest_unit_id(&s)?,
                )?;
            }
            (Section::Unit, "file") => {
                let s = cur.read_string(false)?;
                cur.expect_line_end()?;
                set_once(&mut cur_file, "[[units]]", "file", s)?;
            }
            (s, _) => {
                let name = match s {
                    Section::Root => "root",
                    Section::Header => "[header]",
                    Section::Unit => "[[units]]",
                };
                return Err(ProblemError::KeyError {
                    section: name.into(),
                    key: truncate_for_error(&key),
                    detail: "unknown key",
                });
            }
        }
    }
    if sec == Section::Unit {
        flush_unit(&mut units, &mut cur_id, &mut cur_file)?;
    }

    let schema_version = schema_version.ok_or_else(|| ProblemError::KeyError {
        section: "root".into(),
        key: "schema_version".into(),
        detail: "missing required key",
    })?;
    if units.is_empty() {
        return Err(ProblemError::EmptyUnits);
    }
    let mut seen_ids = BTreeSet::new();
    for u in &units {
        if !seen_ids.insert(u.id.clone()) {
            return Err(ProblemError::InvalidField {
                field: "unit id",
                value: u.id.as_str().to_owned(),
                detail: "duplicate unit id".to_owned(),
            });
        }
    }
    let header = ProblemHeader::new(
        imports.unwrap_or_default(),
        options.unwrap_or_default(),
        preamble.as_deref().map(str::as_bytes),
    )?;
    Ok(ProblemManifest {
        schema_version,
        header,
        units,
    })
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Section {
    Root,
    Header,
    Unit,
}

struct TomlCursor<'a> {
    src: &'a str,
    bytes: &'a [u8],
    pos: usize,
    line: u32,
}

impl<'a> TomlCursor<'a> {
    fn peek(&self) -> Option<u8> {
        self.bytes.get(self.pos).copied()
    }
    fn starts_with(&self, p: &[u8]) -> bool {
        self.bytes[self.pos..].starts_with(p)
    }
    fn syn(&self, line: u32, detail: impl Into<String>) -> ProblemError {
        ProblemError::ManifestSyntax {
            line,
            detail: detail.into(),
        }
    }
    fn advance(&mut self, n: usize) {
        for &b in &self.bytes[self.pos..self.pos + n] {
            if b == b'\n' {
                self.line = self.line.saturating_add(1);
            }
        }
        self.pos += n;
    }
    fn skip_inline_ws(&mut self) {
        while matches!(self.peek(), Some(b' ' | b'\t')) {
            self.pos += 1;
        }
    }
    fn consume_comment_line(&mut self) -> Result<(), ProblemError> {
        while let Some(b) = self.peek() {
            if matches!(b, 0x00..=0x08 | 0x0b..=0x1f | 0x7f) {
                return Err(self.syn(self.line, "control character forbidden in comment"));
            }
            self.advance(1);
            if b == b'\n' {
                break;
            }
        }
        Ok(())
    }
    fn skip_ws_and_comments(&mut self) -> Result<(), ProblemError> {
        loop {
            while matches!(self.peek(), Some(b' ' | b'\t' | b'\n')) {
                self.advance(1);
            }
            if self.peek() == Some(b'#') {
                self.consume_comment_line()?;
            } else {
                return Ok(());
            }
        }
    }
    fn expect_line_end(&mut self) -> Result<(), ProblemError> {
        self.skip_inline_ws();
        match self.peek() {
            None => Ok(()),
            Some(b'\n') => {
                self.advance(1);
                Ok(())
            }
            Some(b'#') => self.consume_comment_line(),
            Some(_) => Err(self.syn(self.line, "unexpected trailing tokens on line")),
        }
    }
    fn read_table_name(&mut self, close: &[u8]) -> Result<String, ProblemError> {
        self.skip_inline_ws();
        let start = self.pos;
        while matches!(self.peek(), Some(b) if b.is_ascii_alphanumeric() || b == b'_') {
            self.pos += 1;
        }
        let name = self.src[start..self.pos].to_owned();
        self.skip_inline_ws();
        if name.is_empty() || !self.starts_with(close) {
            return Err(self.syn(self.line, "malformed table header"));
        }
        self.advance(close.len());
        Ok(name)
    }
    fn read_bare_key(&mut self) -> Result<String, ProblemError> {
        let start = self.pos;
        while matches!(self.peek(), Some(b) if b.is_ascii_alphanumeric() || b == b'_') {
            self.pos += 1;
        }
        if self.pos == start {
            return Err(self.syn(self.line, "expected bare ASCII key"));
        }
        Ok(self.src[start..self.pos].to_owned())
    }
    fn read_u32(&mut self) -> Result<u32, ProblemError> {
        let start = self.pos;
        while matches!(self.peek(), Some(b'0'..=b'9')) {
            self.pos += 1;
        }
        let s = &self.src[start..self.pos];
        if s.is_empty() || (s.len() > 1 && s.starts_with('0')) {
            return Err(self.syn(self.line, "expected unsigned decimal integer"));
        }
        s.parse()
            .map_err(|_| self.syn(self.line, "integer out of u32 range"))
    }
    fn read_string(&mut self, allow_multiline: bool) -> Result<String, ProblemError> {
        let start_line = self.line;
        let multi = self.starts_with(b"\"\"\"");
        if multi && !allow_multiline {
            return Err(self.syn(start_line, "multi-line string not allowed here"));
        }
        if multi {
            self.advance(3);
            if self.peek() == Some(b'\n') {
                self.advance(1);
            }
        } else if self.peek() == Some(b'"') {
            self.advance(1);
        } else {
            return Err(self.syn(start_line, "expected basic double-quoted string"));
        }
        let mut out = String::new();
        while self.pos < self.bytes.len() {
            if multi && self.starts_with(b"\"\"\"") {
                self.advance(3);
                return Ok(out);
            }
            match self.bytes[self.pos] {
                b'"' if !multi => {
                    self.advance(1);
                    return Ok(out);
                }
                b'\n' if !multi => return Err(self.syn(start_line, "unterminated string")),
                b'\n' => {
                    self.advance(1);
                    out.push('\n');
                }
                b'\\' => {
                    self.advance(1);
                    let esc = self
                        .peek()
                        .ok_or_else(|| self.syn(start_line, "unterminated escape"))?;
                    self.advance(1);
                    out.push(match esc {
                        b'"' => '"',
                        b'\\' => '\\',
                        b'n' => '\n',
                        b't' => '\t',
                        _ => {
                            return Err(self.syn(
                                start_line,
                                format!("unsupported escape '\\{}'", esc.escape_ascii()),
                            ));
                        }
                    });
                }
                0x00..=0x08 | 0x0b..=0x1f | 0x7f => {
                    return Err(self.syn(self.line, "unescaped control character in string"));
                }
                _ => {
                    let ch = self.src[self.pos..].chars().next().unwrap();
                    self.pos += ch.len_utf8();
                    out.push(ch);
                }
            }
        }
        Err(self.syn(start_line, "unterminated string"))
    }
    fn read_string_array(&mut self, max: usize) -> Result<Vec<String>, ProblemError> {
        let start_line = self.line;
        if self.peek() != Some(b'[') {
            return Err(self.syn(start_line, "expected '['"));
        }
        self.advance(1);
        let mut items = Vec::new();
        loop {
            self.skip_ws_and_comments()?;
            if self.peek() == Some(b']') {
                self.advance(1);
                return Ok(items);
            }
            if items.len() >= max {
                return Err(self.syn(self.line, format!("array exceeds limit {max}")));
            }
            items.push(self.read_string(false)?);
            self.skip_ws_and_comments()?;
            match self.peek() {
                Some(b',') => self.advance(1),
                Some(b']') => {
                    self.advance(1);
                    return Ok(items);
                }
                _ => return Err(self.syn(self.line, "expected ',' or ']' in array")),
            }
        }
    }
}
