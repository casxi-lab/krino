//! Unified UTF-8 byte-range types and single-source position converter between:
//!
//! - UTF-8 byte offsets and half-open ranges `[start, end)` on char boundaries,
//! - LSP positions (`0`-based line, `0`-based UTF-16 code-unit column), and
//! - Lean `--json` positions (`1`-based line, `0`-based Unicode scalar-value
//!   column).
//!
//! All conversions are computed purely against krino's own UTF-8 bytes without
//! trusting or mirroring external internal byte offsets.

use std::fmt;

/// Half-open UTF-8 byte range `[start, end)` against a source snapshot.
///
/// Constructing a [`ByteRange`] enforces `start <= end`. Validating it against
/// a [`SourceIndex`] additionally guarantees `end <= text.len()` and that both
/// endpoints fall on UTF-8 character boundaries.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ByteRange {
    start: usize,
    end: usize,
}

impl ByteRange {
    /// Creates a half-open byte range `[start, end)`, rejecting `start > end`.
    pub const fn new(start: usize, end: usize) -> Result<Self, PositionError> {
        if start > end {
            return Err(PositionError::ReversedRange { start, end });
        }
        Ok(Self { start, end })
    }

    /// Creates an empty zero-width byte range `[offset, offset)`.
    pub const fn point(offset: usize) -> Self {
        Self {
            start: offset,
            end: offset,
        }
    }

    /// Inclusive start byte offset.
    pub const fn start(self) -> usize {
        self.start
    }

    /// Exclusive end byte offset.
    pub const fn end(self) -> usize {
        self.end
    }

    /// Length in UTF-8 bytes (`end - start`).
    pub const fn len(self) -> usize {
        self.end - self.start
    }

    /// Returns `true` when `start == end`.
    pub const fn is_empty(self) -> bool {
        self.start == self.end
    }

    /// Slices `text` using this range after verifying bounds and UTF-8
    /// character boundaries.
    pub fn slice(self, text: &str) -> Result<&str, PositionError> {
        validate_utf8_offset(text, self.start)?;
        validate_utf8_offset(text, self.end)?;
        Ok(&text[self.start..self.end])
    }
}

impl fmt::Display for ByteRange {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "[{}, {})", self.start, self.end)
    }
}

/// LSP position using `0`-based lines and `0`-based UTF-16 code-unit columns.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct LspPosition {
    pub line: u32,
    pub character: u32,
}

impl LspPosition {
    pub const fn new(line: u32, character: u32) -> Self {
        Self { line, character }
    }
}

/// Half-open LSP range (`start` inclusive, `end` exclusive).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct LspRange {
    pub start: LspPosition,
    pub end: LspPosition,
}

impl LspRange {
    pub const fn new(start: LspPosition, end: LspPosition) -> Self {
        Self { start, end }
    }
}

/// Lean `--json` diagnostic position using `1`-based lines and `0`-based
/// Unicode scalar-value (codepoint) columns.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct LeanJsonPosition {
    pub line: u32,
    pub column: u32,
}

impl LeanJsonPosition {
    pub const fn new(line: u32, column: u32) -> Self {
        Self { line, column }
    }
}

/// Half-open Lean `--json` range (`start` inclusive, `end` exclusive).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct LeanJsonRange {
    pub start: LeanJsonPosition,
    pub end: LeanJsonPosition,
}

impl LeanJsonRange {
    pub const fn new(start: LeanJsonPosition, end: LeanJsonPosition) -> Self {
        Self { start, end }
    }
}

/// Internal policy governing out-of-range coordinates, mid-surrogate-pair
/// UTF-16 columns, and other boundary anomalies during conversion.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum ConversionMode {
    Strict,
    Lenient,
}

/// Specific boundary adjustment applied during lenient conversion.
///
/// For range conversions (`*_range_to_*_lenient`), adjustments are appended in
/// deterministic order: start-endpoint adjustments, then end-endpoint
/// adjustments, followed by [`LenientAdjustment::ReversedRangeSwapped`] if the
/// converted endpoints were reversed.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum LenientAdjustment {
    /// A line index exceeded the last line of the document and was clamped to
    /// the end of the document.
    ///
    /// Line numbers are `0`-based for LSP conversions and `1`-based for Lean
    /// `--json` conversions.
    LineClampedToEof { requested_line: u32, max_line: u32 },
    /// A column exceeded the addressed line's content length and was clamped to
    /// that line's end (never crossing `\n` into the following line).
    ///
    /// `line` is `0`-based for LSP conversions and `1`-based for Lean `--json`
    /// conversions (recording the clamped line `1` if `line == 0` was supplied).
    ColumnClampedToLineEnd {
        line: u32,
        requested_column: u32,
        line_length: u32,
    },
    /// A Lean `--json` position supplied `line == 0` (invalid for 1-based line
    /// numbers) and was clamped to line `1`.
    JsonLineZeroClamped,
    /// A UTF-16 column landed on the trailing surrogate half of a non-BMP
    /// scalar value and was adjusted to the boundary after that scalar value.
    MidSurrogatePairAdjusted {
        line: u32,
        requested_character: u32,
        adjusted_character: u32,
    },
    /// A byte offset exceeded `text.len()` and was clamped to `text.len()`.
    ByteOffsetClampedToEof { requested: usize, len: usize },
    /// A byte offset landed inside a multi-byte UTF-8 character and was backed
    /// up to that character's starting byte boundary.
    NonCharBoundaryFloored { requested: usize, floored: usize },
    /// A byte offset landed between `\r` and `\n` of a CRLF line terminator
    /// and was clamped to the line's content end before `\r\n`.
    OffsetInsideCrlfClamped { requested: usize, clamped: usize },
    /// A converted range had `start > end` and its endpoints were swapped to
    /// restore a valid half-open range `[end, start)`.
    ReversedRangeSwapped { start: usize, end: usize },
}

/// Value produced by a lenient conversion together with every boundary
/// adjustment applied.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LenientResult<T> {
    pub value: T,
    pub adjustments: Vec<LenientAdjustment>,
}

impl<T> LenientResult<T> {
    /// Returns `true` when the conversion needed no clamping or adjustment.
    pub fn is_exact(&self) -> bool {
        self.adjustments.is_empty()
    }
}

/// Typed errors returned by strict position and segment conversions.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PositionError {
    /// Input bytes were not valid UTF-8.
    InvalidUtf8 { valid_up_to: usize },
    /// A byte offset exceeded the document length.
    ByteOffsetOutOfBounds { offset: usize, len: usize },
    /// A byte offset was inside a multi-byte UTF-8 scalar value.
    NotOnCharBoundary { offset: usize },
    /// A byte offset landed between `\r` and `\n` of a CRLF terminator.
    OffsetInsideCrlf { offset: usize },
    /// A range had `start > end`.
    ReversedRange { start: usize, end: usize },
    /// A `0`-based LSP line exceeded the document's last line index.
    LspLineOutOfBounds { line: u32, max_line: u32 },
    /// A `0`-based UTF-16 column exceeded the addressed line's UTF-16 length.
    LspColumnOutOfBounds {
        line: u32,
        character: u32,
        line_utf16_len: u32,
    },
    /// A UTF-16 column landed on the trailing half of a surrogate pair.
    MidSurrogatePair { line: u32, character: u32 },
    /// A Lean `--json` position supplied `line == 0` instead of a 1-based line.
    LeanJsonLineZero,
    /// A `1`-based Lean `--json` line exceeded the document's line count.
    LeanJsonLineOutOfBounds { line: u32, line_count: u32 },
    /// A `0`-based codepoint column exceeded the addressed line's scalar count.
    LeanJsonColumnOutOfBounds {
        line: u32,
        column: u32,
        line_codepoint_len: u32,
    },
    /// Document size or line/column count exceeded `u32::MAX`.
    CoordinateOverflow,
    /// A unit identifier was empty or invalid.
    InvalidUnitId,
    /// A segment table specification was malformed (gap, overlap, length
    /// mismatch, out-of-order segment, duplicate unit identifier, or directly
    /// adjacent unit segments).
    InvalidSegmentTable { detail: String },
    /// A unit identifier was not present in the segment table.
    UnknownUnit { unit: String },
    /// A unit-local offset or range was outside the unit's mapped segment.
    UnitOffsetOutOfBounds { unit: String, offset: usize },
}

impl fmt::Display for PositionError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::InvalidUtf8 { valid_up_to } => {
                write!(f, "invalid UTF-8 at byte offset {valid_up_to}")
            }
            Self::ByteOffsetOutOfBounds { offset, len } => {
                write!(f, "byte offset {offset} exceeds length {len}")
            }
            Self::NotOnCharBoundary { offset } => {
                write!(f, "byte offset {offset} is not on a UTF-8 char boundary")
            }
            Self::OffsetInsideCrlf { offset } => {
                write!(f, "byte offset {offset} splits a CRLF line terminator")
            }
            Self::ReversedRange { start, end } => {
                write!(f, "reversed byte range [{start}, {end})")
            }
            Self::LspLineOutOfBounds { line, max_line } => {
                write!(f, "LSP line {line} exceeds max line {max_line}")
            }
            Self::LspColumnOutOfBounds {
                line,
                character,
                line_utf16_len,
            } => write!(
                f,
                "LSP column {character} on line {line} exceeds UTF-16 length {line_utf16_len}"
            ),
            Self::MidSurrogatePair { line, character } => write!(
                f,
                "LSP UTF-16 column {character} on line {line} falls inside a surrogate pair"
            ),
            Self::LeanJsonLineZero => write!(f, "Lean --json line number must be >= 1, got 0"),
            Self::LeanJsonLineOutOfBounds { line, line_count } => {
                write!(f, "Lean --json line {line} exceeds line count {line_count}")
            }
            Self::LeanJsonColumnOutOfBounds {
                line,
                column,
                line_codepoint_len,
            } => write!(
                f,
                "Lean --json column {column} on line {line} exceeds codepoint length {line_codepoint_len}"
            ),
            Self::CoordinateOverflow => write!(f, "coordinate exceeds u32::MAX"),
            Self::InvalidUnitId => write!(f, "unit identifier must be non-empty"),
            Self::InvalidSegmentTable { detail } => write!(f, "invalid segment table: {detail}"),
            Self::UnknownUnit { unit } => write!(f, "unknown unit '{unit}'"),
            Self::UnitOffsetOutOfBounds { unit, offset } => {
                write!(f, "offset {offset} is outside unit '{unit}'")
            }
        }
    }
}

impl std::error::Error for PositionError {}

fn validate_utf8_offset(text: &str, offset: usize) -> Result<(), PositionError> {
    if offset > text.len() {
        return Err(PositionError::ByteOffsetOutOfBounds {
            offset,
            len: text.len(),
        });
    }
    if !text.is_char_boundary(offset) {
        return Err(PositionError::NotOnCharBoundary { offset });
    }
    Ok(())
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct LineSpan {
    /// Byte offset where this line starts.
    start: usize,
    /// Byte offset where this line's content ends (excluding `\n` or `\r\n`).
    content_end: usize,
    /// Number of UTF-16 code units in `text[start..content_end]`.
    utf16_len: u32,
    /// Number of Unicode scalar values in `text[start..content_end]`.
    codepoint_len: u32,
}

/// Precomputed line table over a UTF-8 source text for `O(log L + line_len)`
/// conversions between UTF-8 byte offsets, LSP UTF-16 positions, and Lean
/// `--json` codepoint positions.
///
/// Line endings recognized:
/// - `\n` (LF)
/// - `\r\n` (CRLF, where `\r\n` is treated as a single line terminator and
///   excluded from the line's content span)
///
/// A trailing newline adds a final empty line (matching LSP and Lean `FileMap`)
/// so that the EOF offset after a trailing `\n` maps to `(last_line, 0)`.
/// Standalone `\r` not followed by `\n` is treated as an ordinary character
/// inside the line (matching Lean's `FileMap`); problem snapshots reject
/// standalone `\r` during ingestion.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SourceIndex {
    text: String,
    lines: Vec<LineSpan>,
}

impl SourceIndex {
    /// Builds a [`SourceIndex`] from valid UTF-8 text.
    pub fn new(text: impl Into<String>) -> Result<Self, PositionError> {
        let text = text.into();
        let bytes = text.as_bytes();
        let mut lines = Vec::new();
        let mut line_start = 0usize;
        let mut i = 0usize;

        while i < bytes.len() {
            if bytes[i] == b'\n' {
                let content_end = if i > line_start && bytes[i - 1] == b'\r' {
                    i - 1
                } else {
                    i
                };
                lines.push(build_line_span(&text, line_start, content_end)?);
                line_start = i + 1;
            }
            i += 1;
        }
        lines.push(build_line_span(&text, line_start, bytes.len())?);
        if u32::try_from(lines.len()).is_err() {
            return Err(PositionError::CoordinateOverflow);
        }
        Ok(Self { text, lines })
    }

    /// Validates `bytes` as UTF-8 and builds a [`SourceIndex`].
    pub fn from_utf8(bytes: &[u8]) -> Result<Self, PositionError> {
        let s = std::str::from_utf8(bytes).map_err(|e| PositionError::InvalidUtf8 {
            valid_up_to: e.valid_up_to(),
        })?;
        Self::new(s)
    }

    /// Underlying UTF-8 source text.
    pub fn text(&self) -> &str {
        &self.text
    }

    /// Length of the indexed source in UTF-8 bytes.
    pub fn len(&self) -> usize {
        self.text.len()
    }

    /// Returns `true` when the indexed source is empty.
    pub fn is_empty(&self) -> bool {
        self.text.is_empty()
    }

    /// Total number of logical lines (always `>= 1`).
    pub fn line_count(&self) -> u32 {
        self.lines.len() as u32
    }

    /// Validates that `offset` is within bounds and on a UTF-8 char boundary.
    pub fn validate_offset(&self, offset: usize) -> Result<(), PositionError> {
        validate_utf8_offset(&self.text, offset)
    }

    /// Validates that `range` is within bounds and both endpoints fall on UTF-8
    /// char boundaries.
    pub fn validate_range(&self, range: ByteRange) -> Result<(), PositionError> {
        validate_utf8_offset(&self.text, range.start())?;
        validate_utf8_offset(&self.text, range.end())?;
        Ok(())
    }

    /// Locates the 0-based line index whose byte range covers `offset`, or the
    /// last line when `offset == text.len()`.
    fn line_index_for_offset(&self, offset: usize) -> usize {
        if offset == self.text.len() {
            return self.lines.len() - 1;
        }
        let idx = self.lines.partition_point(|line| line.start <= offset);
        idx.saturating_sub(1)
    }

    fn normalize_utf8_offset(
        &self,
        offset: usize,
        mode: ConversionMode,
        adjustments: &mut Vec<LenientAdjustment>,
    ) -> Result<(usize, usize), PositionError> {
        let mut eff = offset;
        if eff > self.text.len() {
            match mode {
                ConversionMode::Strict => {
                    return Err(PositionError::ByteOffsetOutOfBounds {
                        offset,
                        len: self.text.len(),
                    });
                }
                ConversionMode::Lenient => {
                    eff = self.text.len();
                    adjustments.push(LenientAdjustment::ByteOffsetClampedToEof {
                        requested: offset,
                        len: self.text.len(),
                    });
                }
            }
        }
        if !self.text.is_char_boundary(eff) {
            match mode {
                ConversionMode::Strict => {
                    return Err(PositionError::NotOnCharBoundary { offset: eff });
                }
                ConversionMode::Lenient => {
                    let requested = eff;
                    while eff > 0 && !self.text.is_char_boundary(eff) {
                        eff -= 1;
                    }
                    adjustments.push(LenientAdjustment::NonCharBoundaryFloored {
                        requested,
                        floored: eff,
                    });
                }
            }
        }
        let line_idx = self.line_index_for_offset(eff);
        let span = self.lines[line_idx];
        if eff > span.content_end {
            // Offset falls inside a CRLF terminator (specifically on `\n` right after `\r`).
            match mode {
                ConversionMode::Strict => {
                    return Err(PositionError::OffsetInsideCrlf { offset: eff });
                }
                ConversionMode::Lenient => {
                    adjustments.push(LenientAdjustment::OffsetInsideCrlfClamped {
                        requested: eff,
                        clamped: span.content_end,
                    });
                    eff = span.content_end;
                }
            }
        }
        Ok((line_idx, eff))
    }

    // -----------------------------------------------------------------------
    // UTF-8 <-> LSP (0-based line, UTF-16 code-unit column)
    // -----------------------------------------------------------------------

    /// Converts a UTF-8 byte offset to an [`LspPosition`] in strict mode.
    pub fn utf8_offset_to_lsp_strict(&self, offset: usize) -> Result<LspPosition, PositionError> {
        let mut adj = Vec::new();
        self.utf8_offset_to_lsp_inner(offset, ConversionMode::Strict, &mut adj)
    }

    /// Converts a UTF-8 byte offset to an [`LspPosition`] in lenient mode.
    pub fn utf8_offset_to_lsp_lenient(&self, offset: usize) -> LenientResult<LspPosition> {
        let mut adjustments = Vec::new();
        let value = self
            .utf8_offset_to_lsp_inner(offset, ConversionMode::Lenient, &mut adjustments)
            .expect("lenient UTF-8 -> LSP conversion is infallible");
        LenientResult { value, adjustments }
    }

    fn utf8_offset_to_lsp_inner(
        &self,
        offset: usize,
        mode: ConversionMode,
        adjustments: &mut Vec<LenientAdjustment>,
    ) -> Result<LspPosition, PositionError> {
        let (line_idx, eff) = self.normalize_utf8_offset(offset, mode, adjustments)?;
        let span = self.lines[line_idx];
        let mut utf16_col = 0u32;
        for ch in self.text[span.start..eff].chars() {
            utf16_col = utf16_col
                .checked_add(ch.len_utf16() as u32)
                .ok_or(PositionError::CoordinateOverflow)?;
        }
        Ok(LspPosition::new(line_idx as u32, utf16_col))
    }

    /// Converts a UTF-8 [`ByteRange`] to an [`LspRange`] in strict mode.
    pub fn utf8_range_to_lsp_strict(&self, range: ByteRange) -> Result<LspRange, PositionError> {
        let start = self.utf8_offset_to_lsp_strict(range.start())?;
        let end = self.utf8_offset_to_lsp_strict(range.end())?;
        Ok(LspRange::new(start, end))
    }

    /// Converts a UTF-8 [`ByteRange`] to an [`LspRange`] in lenient mode.
    pub fn utf8_range_to_lsp_lenient(&self, range: ByteRange) -> LenientResult<LspRange> {
        let mut adjustments = Vec::new();
        let start = self
            .utf8_offset_to_lsp_inner(range.start(), ConversionMode::Lenient, &mut adjustments)
            .expect("lenient UTF-8 -> LSP conversion is infallible");
        let end = self
            .utf8_offset_to_lsp_inner(range.end(), ConversionMode::Lenient, &mut adjustments)
            .expect("lenient UTF-8 -> LSP conversion is infallible");
        LenientResult {
            value: LspRange::new(start, end),
            adjustments,
        }
    }

    /// Converts an [`LspPosition`] to a UTF-8 byte offset in strict mode.
    pub fn lsp_to_utf8_offset_strict(&self, pos: LspPosition) -> Result<usize, PositionError> {
        let mut adj = Vec::new();
        self.lsp_to_utf8_offset_inner(pos, ConversionMode::Strict, &mut adj)
    }

    /// Converts an [`LspPosition`] to a UTF-8 byte offset in lenient mode.
    ///
    /// Out-of-range columns clamp to the addressed line's content end and
    /// never walk across `\n` into the next line.
    pub fn lsp_to_utf8_offset_lenient(&self, pos: LspPosition) -> LenientResult<usize> {
        let mut adjustments = Vec::new();
        let value = self
            .lsp_to_utf8_offset_inner(pos, ConversionMode::Lenient, &mut adjustments)
            .expect("lenient LSP -> UTF-8 conversion is infallible");
        LenientResult { value, adjustments }
    }

    fn lsp_to_utf8_offset_inner(
        &self,
        pos: LspPosition,
        mode: ConversionMode,
        adjustments: &mut Vec<LenientAdjustment>,
    ) -> Result<usize, PositionError> {
        let max_line = (self.lines.len() - 1) as u32;
        if pos.line > max_line {
            return match mode {
                ConversionMode::Strict => Err(PositionError::LspLineOutOfBounds {
                    line: pos.line,
                    max_line,
                }),
                ConversionMode::Lenient => {
                    adjustments.push(LenientAdjustment::LineClampedToEof {
                        requested_line: pos.line,
                        max_line,
                    });
                    Ok(self.text.len())
                }
            };
        }
        let span = self.lines[pos.line as usize];
        if pos.character > span.utf16_len {
            return match mode {
                ConversionMode::Strict => Err(PositionError::LspColumnOutOfBounds {
                    line: pos.line,
                    character: pos.character,
                    line_utf16_len: span.utf16_len,
                }),
                ConversionMode::Lenient => {
                    adjustments.push(LenientAdjustment::ColumnClampedToLineEnd {
                        line: pos.line,
                        requested_column: pos.character,
                        line_length: span.utf16_len,
                    });
                    Ok(span.content_end)
                }
            };
        }
        let line_text = &self.text[span.start..span.content_end];
        let mut utf16_acc = 0u32;
        for (rel_byte, ch) in line_text.char_indices() {
            if utf16_acc == pos.character {
                return Ok(span.start + rel_byte);
            }
            let ch_u16 = ch.len_utf16() as u32;
            let next_u16 = utf16_acc + ch_u16;
            if pos.character < next_u16 {
                // Target lands on the trailing surrogate half of a 2-unit UTF-16 char.
                return match mode {
                    ConversionMode::Strict => Err(PositionError::MidSurrogatePair {
                        line: pos.line,
                        character: pos.character,
                    }),
                    ConversionMode::Lenient => {
                        adjustments.push(LenientAdjustment::MidSurrogatePairAdjusted {
                            line: pos.line,
                            requested_character: pos.character,
                            adjusted_character: next_u16,
                        });
                        Ok(span.start + rel_byte + ch.len_utf8())
                    }
                };
            }
            utf16_acc = next_u16;
        }
        Ok(span.content_end)
    }

    /// Converts an [`LspRange`] to a UTF-8 [`ByteRange`] in strict mode.
    pub fn lsp_range_to_utf8_strict(&self, range: LspRange) -> Result<ByteRange, PositionError> {
        let start = self.lsp_to_utf8_offset_strict(range.start)?;
        let end = self.lsp_to_utf8_offset_strict(range.end)?;
        ByteRange::new(start, end)
    }

    /// Converts an [`LspRange`] to a UTF-8 [`ByteRange`] in lenient mode.
    pub fn lsp_range_to_utf8_lenient(&self, range: LspRange) -> LenientResult<ByteRange> {
        let mut adjustments = Vec::new();
        let start = self
            .lsp_to_utf8_offset_inner(range.start, ConversionMode::Lenient, &mut adjustments)
            .expect("lenient LSP -> UTF-8 conversion is infallible");
        let end = self
            .lsp_to_utf8_offset_inner(range.end, ConversionMode::Lenient, &mut adjustments)
            .expect("lenient LSP -> UTF-8 conversion is infallible");
        let value = normalize_lenient_range(start, end, &mut adjustments);
        LenientResult { value, adjustments }
    }

    // -----------------------------------------------------------------------
    // UTF-8 <-> Lean --json (1-based line, 0-based codepoint column)
    // -----------------------------------------------------------------------

    /// Converts a UTF-8 byte offset to a [`LeanJsonPosition`] in strict mode.
    pub fn utf8_offset_to_lean_json_strict(
        &self,
        offset: usize,
    ) -> Result<LeanJsonPosition, PositionError> {
        let mut adj = Vec::new();
        self.utf8_offset_to_lean_json_inner(offset, ConversionMode::Strict, &mut adj)
    }

    /// Converts a UTF-8 byte offset to a [`LeanJsonPosition`] in lenient mode.
    pub fn utf8_offset_to_lean_json_lenient(
        &self,
        offset: usize,
    ) -> LenientResult<LeanJsonPosition> {
        let mut adjustments = Vec::new();
        let value = self
            .utf8_offset_to_lean_json_inner(offset, ConversionMode::Lenient, &mut adjustments)
            .expect("lenient UTF-8 -> LeanJson conversion is infallible");
        LenientResult { value, adjustments }
    }

    fn utf8_offset_to_lean_json_inner(
        &self,
        offset: usize,
        mode: ConversionMode,
        adjustments: &mut Vec<LenientAdjustment>,
    ) -> Result<LeanJsonPosition, PositionError> {
        let (line_idx, eff) = self.normalize_utf8_offset(offset, mode, adjustments)?;
        let span = self.lines[line_idx];
        let col = u32::try_from(self.text[span.start..eff].chars().count())
            .map_err(|_| PositionError::CoordinateOverflow)?;
        let line_1based = u32::try_from(line_idx)
            .ok()
            .and_then(|l| l.checked_add(1))
            .ok_or(PositionError::CoordinateOverflow)?;
        Ok(LeanJsonPosition::new(line_1based, col))
    }

    /// Converts a UTF-8 [`ByteRange`] to a [`LeanJsonRange`] in strict mode.
    pub fn utf8_range_to_lean_json_strict(
        &self,
        range: ByteRange,
    ) -> Result<LeanJsonRange, PositionError> {
        let start = self.utf8_offset_to_lean_json_strict(range.start())?;
        let end = self.utf8_offset_to_lean_json_strict(range.end())?;
        Ok(LeanJsonRange::new(start, end))
    }

    /// Converts a UTF-8 [`ByteRange`] to a [`LeanJsonRange`] in lenient mode.
    pub fn utf8_range_to_lean_json_lenient(
        &self,
        range: ByteRange,
    ) -> LenientResult<LeanJsonRange> {
        let mut adjustments = Vec::new();
        let start = self
            .utf8_offset_to_lean_json_inner(
                range.start(),
                ConversionMode::Lenient,
                &mut adjustments,
            )
            .expect("lenient UTF-8 -> LeanJson conversion is infallible");
        let end = self
            .utf8_offset_to_lean_json_inner(range.end(), ConversionMode::Lenient, &mut adjustments)
            .expect("lenient UTF-8 -> LeanJson conversion is infallible");
        LenientResult {
            value: LeanJsonRange::new(start, end),
            adjustments,
        }
    }

    /// Converts a [`LeanJsonPosition`] to a UTF-8 byte offset in strict mode.
    pub fn lean_json_to_utf8_offset_strict(
        &self,
        pos: LeanJsonPosition,
    ) -> Result<usize, PositionError> {
        let mut adj = Vec::new();
        self.lean_json_to_utf8_offset_inner(pos, ConversionMode::Strict, &mut adj)
    }

    /// Converts a [`LeanJsonPosition`] to a UTF-8 byte offset in lenient mode.
    pub fn lean_json_to_utf8_offset_lenient(&self, pos: LeanJsonPosition) -> LenientResult<usize> {
        let mut adjustments = Vec::new();
        let value = self
            .lean_json_to_utf8_offset_inner(pos, ConversionMode::Lenient, &mut adjustments)
            .expect("lenient LeanJson -> UTF-8 conversion is infallible");
        LenientResult { value, adjustments }
    }

    fn lean_json_to_utf8_offset_inner(
        &self,
        pos: LeanJsonPosition,
        mode: ConversionMode,
        adjustments: &mut Vec<LenientAdjustment>,
    ) -> Result<usize, PositionError> {
        let line_count = self.lines.len() as u32;
        let line_idx = if pos.line == 0 {
            match mode {
                ConversionMode::Strict => return Err(PositionError::LeanJsonLineZero),
                ConversionMode::Lenient => {
                    adjustments.push(LenientAdjustment::JsonLineZeroClamped);
                    0usize
                }
            }
        } else if pos.line > line_count {
            return match mode {
                ConversionMode::Strict => Err(PositionError::LeanJsonLineOutOfBounds {
                    line: pos.line,
                    line_count,
                }),
                ConversionMode::Lenient => {
                    adjustments.push(LenientAdjustment::LineClampedToEof {
                        requested_line: pos.line,
                        max_line: line_count,
                    });
                    Ok(self.text.len())
                }
            };
        } else {
            (pos.line - 1) as usize
        };

        let effective_line = (line_idx as u32) + 1;
        let span = self.lines[line_idx];
        if pos.column > span.codepoint_len {
            return match mode {
                ConversionMode::Strict => Err(PositionError::LeanJsonColumnOutOfBounds {
                    line: pos.line,
                    column: pos.column,
                    line_codepoint_len: span.codepoint_len,
                }),
                ConversionMode::Lenient => {
                    adjustments.push(LenientAdjustment::ColumnClampedToLineEnd {
                        line: effective_line,
                        requested_column: pos.column,
                        line_length: span.codepoint_len,
                    });
                    Ok(span.content_end)
                }
            };
        }

        let line_text = &self.text[span.start..span.content_end];
        for (cp_acc, (rel_byte, _)) in line_text.char_indices().enumerate() {
            if cp_acc == pos.column as usize {
                return Ok(span.start + rel_byte);
            }
        }
        Ok(span.content_end)
    }

    /// Converts a [`LeanJsonRange`] to a UTF-8 [`ByteRange`] in strict mode.
    pub fn lean_json_range_to_utf8_strict(
        &self,
        range: LeanJsonRange,
    ) -> Result<ByteRange, PositionError> {
        let start = self.lean_json_to_utf8_offset_strict(range.start)?;
        let end = self.lean_json_to_utf8_offset_strict(range.end)?;
        ByteRange::new(start, end)
    }

    /// Converts a [`LeanJsonRange`] to a UTF-8 [`ByteRange`] in lenient mode.
    pub fn lean_json_range_to_utf8_lenient(
        &self,
        range: LeanJsonRange,
    ) -> LenientResult<ByteRange> {
        let mut adjustments = Vec::new();
        let start = self
            .lean_json_to_utf8_offset_inner(range.start, ConversionMode::Lenient, &mut adjustments)
            .expect("lenient LeanJson -> UTF-8 conversion is infallible");
        let end = self
            .lean_json_to_utf8_offset_inner(range.end, ConversionMode::Lenient, &mut adjustments)
            .expect("lenient LeanJson -> UTF-8 conversion is infallible");
        let value = normalize_lenient_range(start, end, &mut adjustments);
        LenientResult { value, adjustments }
    }
}

fn build_line_span(
    text: &str,
    start: usize,
    content_end: usize,
) -> Result<LineSpan, PositionError> {
    let mut utf16_len = 0u32;
    let mut codepoint_len = 0u32;
    for ch in text[start..content_end].chars() {
        utf16_len = utf16_len
            .checked_add(ch.len_utf16() as u32)
            .ok_or(PositionError::CoordinateOverflow)?;
        codepoint_len = codepoint_len
            .checked_add(1)
            .ok_or(PositionError::CoordinateOverflow)?;
    }
    Ok(LineSpan {
        start,
        content_end,
        utf16_len,
        codepoint_len,
    })
}

fn normalize_lenient_range(
    start: usize,
    end: usize,
    adjustments: &mut Vec<LenientAdjustment>,
) -> ByteRange {
    if start <= end {
        ByteRange::new(start, end).expect("start <= end")
    } else {
        adjustments.push(LenientAdjustment::ReversedRangeSwapped { start, end });
        ByteRange::new(end, start).expect("end < start")
    }
}
