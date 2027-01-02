//! Source snapshots, LF-only text ingestion, unified UTF-8 byte-range position
//! conversion, and virtual-module segment mapping for krino.
//!
//! Every internal position in `krino-source` is represented as a half-open
//! UTF-8 byte range `[start, end)` against a [`NormalizedSource`] snapshot
//! (valid UTF-8 using LF line endings only), with both endpoints guaranteed to
//! fall on Unicode scalar-value boundaries. All conversions between UTF-8 byte
//! ranges, LSP UTF-16 positions, Lean `--json` codepoint positions, and
//! virtual-module unit segments go through the single converter in [`position`]
//! and [`segment`].

#![forbid(unsafe_code)]

pub mod position;
pub mod segment;
mod sha256;
pub mod text;

pub use position::{
    ByteRange, ConversionMode, LeanJsonPosition, LeanJsonRange, LenientAdjustment, LenientResult,
    LspPosition, LspRange, PositionError, SourceIndex,
};
pub use segment::{
    ModuleSegment, SegmentKind, SegmentTable, UnitByteOffset, UnitByteRange, UnitId,
    VirtualModuleIndex, VirtualRangeMapping,
};
pub use text::{
    MAX_LINE_BYTES, MAX_PROBLEM_BYTES, MAX_PROBLEM_UNITS, MAX_UNIT_BYTES, NormalizedSource,
    SourceTextError, SourceTextLimits,
};
