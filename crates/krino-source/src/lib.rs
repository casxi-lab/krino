//! Source snapshots, LF-only text ingestion, unified UTF-8 byte-range position
//! conversion, problem directory loading, deterministic virtual-module assembly,
//! and bounded JSON/LSP framing for krino.

#![forbid(unsafe_code)]

pub mod json;
pub mod lsp;
pub mod position;
pub mod problem;
pub mod progress;
pub mod segment;
pub mod session;
mod sha256;
pub mod staleness;
pub mod text;
pub mod version;

pub use json::{
    JsonError, JsonLimits, JsonNumber, JsonValue, MAX_JSON_DEPTH, MAX_JSON_NODES,
    MAX_JSON_STRING_BYTES, MAX_LSP_FRAME_BYTES, parse_json_bytes, parse_json_bytes_with_limits,
};
pub use lsp::{
    FileProgressKind, FileProgressNotification, FileProgressRange, LSP_ERROR_WORKER_CRASHED,
    LSP_ERROR_WORKER_EXITED, LspError, MAX_DIAGNOSTICS_PER_UNIT, MAX_DOCUMENT_SYMBOLS,
    MAX_LSP_HEADER_LINE_BYTES, MAX_LSP_HEADER_LINES, MAX_SERVER_STDERR_BYTES,
    PublishDiagnosticsNotification, RawLspDiagnostic, build_document_symbol_request,
    parse_document_symbol_spans, parse_file_progress, parse_lsp_position, parse_lsp_range,
    parse_publish_diagnostics, read_lsp_frame, read_lsp_frame_with_limits, write_lsp_frame,
};
pub use position::{
    ByteRange, LeanJsonPosition, LeanJsonRange, LenientAdjustment, LenientResult, LspPosition,
    LspRange, PositionError, SourceIndex,
};
pub use problem::{
    ALLOWED_BOOL_OPTIONS, ALLOWED_NAT_OPTIONS, AssembledModule, AttributedDiagnostic,
    AttributedDiagnosticsBatch, DiagnosticBucket, DiagnosticOwner, HEADER_PREAMBLE_SENTINEL,
    HEADER_SENTINEL, LeanOption, LeanOptionValue, MAX_HEADER_IMPORTS, MAX_HEADER_OPTIONS,
    MAX_MANIFEST_BYTES, PROBLEM_MANIFEST_SCHEMA_VERSION, ProblemError, ProblemHeader,
    ProblemManifest, ProblemSnapshot, ProblemUnit, SyntheticAttribution, UNIT_SEPARATOR,
    UnitAssemblyBounds, UnitManifestEntry, assemble_problem, attribute_diagnostics,
    parse_problem_manifest,
};
pub use progress::{
    ActiveProgressRanges, MAX_ACTIVE_PROGRESS_RANGES, ProblemProgressTracker, ProgressError,
    UnitElabState, UnitFailureReason, UnitProgress, VersionedDiagnosticsBatch,
};
pub use segment::{
    ModuleSegment, SegmentKind, SegmentTable, UnitByteOffset, UnitByteRange, UnitId,
    VirtualModuleIndex, VirtualRangeMapping,
};
#[cfg(target_os = "linux")]
pub use session::host_session::{
    HostCloseReport, HostSourceElabSession, HostSourceSessionConfig, build_source_worker_command,
};
pub use session::{
    BlobDescriptor, BlobIncarnationDir, DEFAULT_MAX_RESTARTS, DEFAULT_REQUEST_CANCEL_GRACE_NS,
    EditSubmission, LATEST_SOURCE_VERSION_FILE, MAX_ASSEMBLED_TEXT_BYTES, MAX_BLOB_FILES,
    MAX_BLOB_TOTAL_BYTES, MAX_NOTIFICATION_FILE_BYTES, ServerNotification, SettledSourceResponse,
    SourceElabSession, SourceElabTransport, SourceSessionError, estimated_sync_lsp_frame_len,
    read_verified_blob, read_verified_raw_bytes, write_file_atomic, write_response_blob,
};
pub use staleness::{
    DependencyProvenance, Freshness, HeaderFingerprint, ImportClosureDigest,
    ProblemFreshnessReport, ReservedStalenessSlot, StaleReason, ToolchainIdentity,
    evaluate_freshness, evaluate_problem_freshness,
};
pub use text::{
    MAX_LINE_BYTES, MAX_PROBLEM_BYTES, MAX_PROBLEM_UNITS, MAX_UNIT_BYTES, NormalizedSource,
    SourceTextError, SourceTextLimits,
};
pub use version::{
    ContextVersion, DepDigest, FilterDecision, FilterStats, LspVersionEntry, LspVersionMap,
    MAX_VERSION_MAP_ENTRIES, SourceVersion, VersionAdmission, VersionError, VersionFilter,
    VersionStamp, Versioned, admit_version,
};
