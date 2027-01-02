//! Bidirectional virtual-module segment table mapping between assembled virtual
//! module UTF-8 byte offsets/ranges and `(UnitId, unit-local byte offset/range)`.
//!
//! Bytes synthesized during assembly (problem header, header-closing sentinel,
//! inserted trailing newlines, unit separators) belong to [`SegmentKind::Header`]
//! or [`SegmentKind::Synthetic`] and never claim ownership by any proof unit.

use std::collections::BTreeMap;
use std::fmt;

use crate::position::{
    ByteRange, LeanJsonRange, LenientResult, LspPosition, LspRange, PositionError, SourceIndex,
};

/// Stable identifier of a proof unit within a problem.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct UnitId(String);

impl UnitId {
    /// Creates a validated non-empty [`UnitId`].
    pub fn new(id: impl Into<String>) -> Result<Self, PositionError> {
        let s = id.into();
        if s.is_empty() {
            return Err(PositionError::InvalidUnitId);
        }
        Ok(Self(s))
    }

    pub fn as_str(&self) -> &str {
        &self.0
    }
}

impl fmt::Display for UnitId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0)
    }
}

/// UTF-8 byte offset inside a specific proof unit's normalized snapshot.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct UnitByteOffset {
    pub unit: UnitId,
    pub offset: usize,
}

impl UnitByteOffset {
    pub const fn new(unit: UnitId, offset: usize) -> Self {
        Self { unit, offset }
    }
}

/// Half-open UTF-8 byte range inside a specific proof unit's normalized
/// snapshot.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct UnitByteRange {
    pub unit: UnitId,
    pub range: ByteRange,
}

impl UnitByteRange {
    pub const fn new(unit: UnitId, range: ByteRange) -> Self {
        Self { unit, range }
    }
}

/// Ownership classification for a contiguous byte span in an assembled virtual
/// module.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum SegmentKind {
    /// Bytes verbatim from the named proof unit's normalized source.
    Unit(UnitId),
    /// Bytes emitted for the problem header (imports, whitelisted options,
    /// normalized preamble, and any trailing newline inserted after preamble).
    Header,
    /// Assembler-inserted bytes (header-closing sentinel, inserted trailing
    /// newline, unit separators) belonging to no proof unit.
    Synthetic,
}

/// One contiguous segment in the assembled virtual module.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct ModuleSegment {
    /// Half-open UTF-8 byte range inside the assembled virtual module.
    pub virtual_range: ByteRange,
    /// Ownership of this span.
    pub kind: SegmentKind,
    /// Starting UTF-8 byte offset inside the proof unit when `kind` is
    /// [`SegmentKind::Unit`]; `0` for non-unit segments.
    pub unit_start: usize,
}

impl ModuleSegment {
    /// Builds a proof-unit segment whose virtual and unit lengths match.
    pub const fn unit(virtual_range: ByteRange, unit: UnitId, unit_start: usize) -> Self {
        Self {
            virtual_range,
            kind: SegmentKind::Unit(unit),
            unit_start,
        }
    }

    /// Builds a problem-header segment.
    pub const fn header(virtual_range: ByteRange) -> Self {
        Self {
            virtual_range,
            kind: SegmentKind::Header,
            unit_start: 0,
        }
    }

    /// Builds an assembler-inserted synthetic segment.
    pub const fn synthetic(virtual_range: ByteRange) -> Self {
        Self {
            virtual_range,
            kind: SegmentKind::Synthetic,
            unit_start: 0,
        }
    }

    /// Exclusive unit-local end byte offset when this segment belongs to a unit.
    pub fn unit_end(&self) -> Option<usize> {
        match &self.kind {
            SegmentKind::Unit(_) => self.unit_start.checked_add(self.virtual_range.len()),
            SegmentKind::Header | SegmentKind::Synthetic => None,
        }
    }
}

/// Classification of a virtual-module byte range after mapping back through a
/// [`SegmentTable`].
///
/// Empty (zero-byte) proof units have zero byte overlap with non-empty ranges
/// and therefore do not appear in non-empty range mappings; a zero-width point
/// range at an empty unit's exact virtual offset maps to
/// [`VirtualRangeMapping::SingleUnit`] with `[unit_start, unit_start)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum VirtualRangeMapping {
    /// The entire range lies within a single proof unit.
    SingleUnit(UnitByteRange),
    /// The entire range lies inside the problem header.
    HeaderOnly(ByteRange),
    /// The entire range lies inside synthetic assembler bytes.
    SyntheticOnly(ByteRange),
    /// The range crosses segment or unit boundaries; `touched_units` lists the
    /// overlapping unit-local slices in document order (possibly empty if only
    /// header + synthetic bytes were crossed).
    CrossBoundary {
        virtual_range: ByteRange,
        touched_units: Vec<UnitByteRange>,
    },
}

/// Validated bidirectional segment table covering `[0, virtual_len)` of an
/// assembled virtual module without gaps or overlaps.
///
/// Each [`UnitId`] may appear in at most one [`SegmentKind::Unit`] segment, and
/// two unit segments must always be separated by a non-unit segment, ensuring
/// exact bidirectional roundtrips for all unit offsets and ranges.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SegmentTable {
    virtual_len: usize,
    segments: Vec<ModuleSegment>,
    /// Per-unit index into `segments` (at most one segment per unit).
    unit_segments: BTreeMap<UnitId, usize>,
}

impl SegmentTable {
    /// Validates and constructs a [`SegmentTable`] covering `0..virtual_len`.
    pub fn new(virtual_len: usize, segments: Vec<ModuleSegment>) -> Result<Self, PositionError> {
        let mut cursor = 0usize;
        let mut unit_segments: BTreeMap<UnitId, usize> = BTreeMap::new();

        for (idx, seg) in segments.iter().enumerate() {
            if seg.virtual_range.start() != cursor {
                return Err(PositionError::InvalidSegmentTable {
                    detail: format!(
                        "segment {idx} starts at {} instead of expected contiguous offset {cursor}",
                        seg.virtual_range.start()
                    ),
                });
            }
            if seg.virtual_range.end() > virtual_len {
                return Err(PositionError::InvalidSegmentTable {
                    detail: format!(
                        "segment {idx} ends at {} beyond virtual_len {virtual_len}",
                        seg.virtual_range.end()
                    ),
                });
            }
            if seg.virtual_range.is_empty() && !matches!(seg.kind, SegmentKind::Unit(_)) {
                return Err(PositionError::InvalidSegmentTable {
                    detail: format!("non-unit segment {idx} must be non-empty"),
                });
            }
            if idx > 0
                && matches!(segments[idx - 1].kind, SegmentKind::Unit(_))
                && matches!(seg.kind, SegmentKind::Unit(_))
            {
                return Err(PositionError::InvalidSegmentTable {
                    detail: format!(
                        "adjacent unit segments {} and {idx} must be separated by a non-unit segment",
                        idx - 1
                    ),
                });
            }
            match &seg.kind {
                SegmentKind::Unit(unit) => {
                    if seg
                        .unit_start
                        .checked_add(seg.virtual_range.len())
                        .is_none()
                    {
                        return Err(PositionError::InvalidSegmentTable {
                            detail: format!("unit '{}' segment {idx} overflows usize", unit),
                        });
                    }
                    if unit_segments.contains_key(unit) {
                        return Err(PositionError::InvalidSegmentTable {
                            detail: format!(
                                "duplicate unit '{}' at segment {idx}; each unit may appear in at most one segment",
                                unit
                            ),
                        });
                    }
                    unit_segments.insert(unit.clone(), idx);
                }
                SegmentKind::Header | SegmentKind::Synthetic => {
                    if seg.unit_start != 0 {
                        return Err(PositionError::InvalidSegmentTable {
                            detail: format!("non-unit segment {idx} must have unit_start == 0"),
                        });
                    }
                }
            }
            cursor = seg.virtual_range.end();
        }

        if cursor != virtual_len {
            return Err(PositionError::InvalidSegmentTable {
                detail: format!(
                    "segments end at {cursor} instead of covering virtual_len {virtual_len}"
                ),
            });
        }

        Ok(Self {
            virtual_len,
            segments,
            unit_segments,
        })
    }

    /// Total length of the assembled virtual module in UTF-8 bytes.
    pub const fn virtual_len(&self) -> usize {
        self.virtual_len
    }

    /// Ordered segments covering `[0, virtual_len)`.
    pub fn segments(&self) -> &[ModuleSegment] {
        &self.segments
    }

    /// Maps a virtual-module byte offset to a unit-local byte offset.
    ///
    /// Returns `Ok(None)` when `virtual_offset` falls inside a header or
    /// synthetic segment. When an offset sits at the exact boundary between a
    /// unit segment's end and the following non-unit segment (such as an
    /// inserted trailing newline), it maps to the unit's end offset if the
    /// preceding segment is a unit and the offset equals its `virtual_range.end()`.
    pub fn virtual_offset_to_unit(
        &self,
        virtual_offset: usize,
    ) -> Result<Option<UnitByteOffset>, PositionError> {
        if virtual_offset > self.virtual_len {
            return Err(PositionError::ByteOffsetOutOfBounds {
                offset: virtual_offset,
                len: self.virtual_len,
            });
        }
        if self.segments.is_empty() {
            return Ok(None);
        }

        // Locate the first segment whose exclusive end exceeds `virtual_offset`.
        // (Zero-length unit segments at `virtual_offset` are skipped here and
        // handled by the preceding-unit boundary check below.)
        let pos = self
            .segments
            .partition_point(|s| s.virtual_range.end() <= virtual_offset);

        // `partition_point` places `pos` at the first segment with `end > virtual_offset`.
        if let Some(seg) = self.segments.get(pos)
            && seg.virtual_range.start() <= virtual_offset
            && virtual_offset < seg.virtual_range.end()
        {
            if let SegmentKind::Unit(unit) = &seg.kind {
                let rel = virtual_offset - seg.virtual_range.start();
                return Ok(Some(UnitByteOffset::new(
                    unit.clone(),
                    seg.unit_start + rel,
                )));
            }
            // Offset is at the boundary entering a non-unit segment: if the
            // immediately preceding segment is a unit ending here, preserve
            // the unit's EOF position.
            if pos > 0
                && virtual_offset == seg.virtual_range.start()
                && let SegmentKind::Unit(unit) = &self.segments[pos - 1].kind
            {
                let prev = &self.segments[pos - 1];
                return Ok(Some(UnitByteOffset::new(
                    unit.clone(),
                    prev.unit_start + prev.virtual_range.len(),
                )));
            }
            return Ok(None);
        }

        // `virtual_offset == self.virtual_len`: map to the final segment if it is a unit.
        if virtual_offset == self.virtual_len
            && let Some(last) = self.segments.last()
            && let SegmentKind::Unit(unit) = &last.kind
        {
            return Ok(Some(UnitByteOffset::new(
                unit.clone(),
                last.unit_start + last.virtual_range.len(),
            )));
        }

        Ok(None)
    }

    /// Maps a virtual-module half-open byte range back to unit/header/synthetic
    /// ownership without losing cross-boundary ranges.
    pub fn virtual_range_to_mapping(
        &self,
        virtual_range: ByteRange,
    ) -> Result<VirtualRangeMapping, PositionError> {
        if virtual_range.end() > self.virtual_len {
            return Err(PositionError::ByteOffsetOutOfBounds {
                offset: virtual_range.end(),
                len: self.virtual_len,
            });
        }
        if virtual_range.is_empty() {
            return self.map_empty_virtual_range(virtual_range.start());
        }

        let start = virtual_range.start();
        let end = virtual_range.end();
        let first_idx = self
            .segments
            .partition_point(|s| s.virtual_range.end() <= start);

        let mut single_header = true;
        let mut single_synthetic = true;
        let mut touched_units: Vec<UnitByteRange> = Vec::new();
        let mut single_unit_candidate: Option<UnitByteRange> = None;
        let mut seg_count = 0usize;

        for seg in &self.segments[first_idx..] {
            if seg.virtual_range.start() >= end {
                break;
            }
            let ov_start = start.max(seg.virtual_range.start());
            let ov_end = end.min(seg.virtual_range.end());
            if ov_start >= ov_end {
                continue;
            }
            seg_count += 1;
            match &seg.kind {
                SegmentKind::Header => {
                    single_synthetic = false;
                }
                SegmentKind::Synthetic => {
                    single_header = false;
                }
                SegmentKind::Unit(unit) => {
                    single_header = false;
                    single_synthetic = false;
                    let u_start = seg.unit_start + (ov_start - seg.virtual_range.start());
                    let u_end = seg.unit_start + (ov_end - seg.virtual_range.start());
                    let ur = UnitByteRange::new(
                        unit.clone(),
                        ByteRange::new(u_start, u_end).expect("ov_start < ov_end"),
                    );
                    if seg_count == 1 && ov_start == start && ov_end == end {
                        single_unit_candidate = Some(ur.clone());
                    }
                    touched_units.push(ur);
                }
            }
        }

        if let Some(unit_range) = single_unit_candidate
            && seg_count == 1
        {
            return Ok(VirtualRangeMapping::SingleUnit(unit_range));
        }
        if seg_count > 0 && single_header {
            return Ok(VirtualRangeMapping::HeaderOnly(virtual_range));
        }
        if seg_count > 0 && single_synthetic {
            return Ok(VirtualRangeMapping::SyntheticOnly(virtual_range));
        }
        Ok(VirtualRangeMapping::CrossBoundary {
            virtual_range,
            touched_units,
        })
    }

    fn map_empty_virtual_range(&self, offset: usize) -> Result<VirtualRangeMapping, PositionError> {
        if let Some(u_off) = self.virtual_offset_to_unit(offset)? {
            return Ok(VirtualRangeMapping::SingleUnit(UnitByteRange::new(
                u_off.unit,
                ByteRange::point(u_off.offset),
            )));
        }
        let pos = self
            .segments
            .partition_point(|s| s.virtual_range.end() <= offset);
        let seg = self.segments.get(pos).or_else(|| self.segments.last());
        if matches!(seg.map(|s| &s.kind), Some(SegmentKind::Header)) {
            Ok(VirtualRangeMapping::HeaderOnly(ByteRange::point(offset)))
        } else {
            Ok(VirtualRangeMapping::SyntheticOnly(ByteRange::point(offset)))
        }
    }

    /// Maps a unit-local UTF-8 byte offset forward to its virtual-module byte
    /// offset.
    pub fn unit_offset_to_virtual(&self, pos: &UnitByteOffset) -> Result<usize, PositionError> {
        let Some(&idx) = self.unit_segments.get(&pos.unit) else {
            return Err(PositionError::UnknownUnit {
                unit: pos.unit.as_str().to_owned(),
            });
        };
        let seg = &self.segments[idx];
        let seg_unit_end = seg.unit_start + seg.virtual_range.len();
        if pos.offset >= seg.unit_start && pos.offset <= seg_unit_end {
            return Ok(seg.virtual_range.start() + (pos.offset - seg.unit_start));
        }
        Err(PositionError::UnitOffsetOutOfBounds {
            unit: pos.unit.as_str().to_owned(),
            offset: pos.offset,
        })
    }

    /// Maps a unit-local half-open UTF-8 byte range forward to a virtual-module
    /// byte range.
    pub fn unit_range_to_virtual(&self, range: &UnitByteRange) -> Result<ByteRange, PositionError> {
        let start = self.unit_offset_to_virtual(&UnitByteOffset::new(
            range.unit.clone(),
            range.range.start(),
        ))?;
        let end = self
            .unit_offset_to_virtual(&UnitByteOffset::new(range.unit.clone(), range.range.end()))?;
        ByteRange::new(start, end)
    }
}

/// Combined single-source converter over an assembled virtual module's
/// [`SourceIndex`] and [`SegmentTable`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VirtualModuleIndex {
    source: SourceIndex,
    segments: SegmentTable,
}

impl VirtualModuleIndex {
    /// Creates a [`VirtualModuleIndex`] after verifying that the segment table
    /// matches `source.len()` and every segment boundary falls on a UTF-8 char
    /// boundary of `source`.
    pub fn new(source: SourceIndex, segments: SegmentTable) -> Result<Self, PositionError> {
        if segments.virtual_len() != source.len() {
            return Err(PositionError::InvalidSegmentTable {
                detail: format!(
                    "segment table virtual_len {} does not match source len {}",
                    segments.virtual_len(),
                    source.len()
                ),
            });
        }
        for seg in segments.segments() {
            source.validate_range(seg.virtual_range)?;
        }
        Ok(Self { source, segments })
    }

    pub fn source(&self) -> &SourceIndex {
        &self.source
    }

    pub fn segments(&self) -> &SegmentTable {
        &self.segments
    }

    /// Converts a unit-local UTF-8 byte offset to an [`LspPosition`] in the
    /// assembled virtual module (strict mode).
    pub fn unit_offset_to_lsp_strict(
        &self,
        pos: &UnitByteOffset,
    ) -> Result<LspPosition, PositionError> {
        let v_off = self.segments.unit_offset_to_virtual(pos)?;
        self.source.utf8_offset_to_lsp_strict(v_off)
    }

    /// Converts a unit-local UTF-8 byte range to an [`LspRange`] in the
    /// assembled virtual module (strict mode).
    pub fn unit_range_to_lsp_strict(
        &self,
        range: &UnitByteRange,
    ) -> Result<LspRange, PositionError> {
        let v_range = self.segments.unit_range_to_virtual(range)?;
        self.source.utf8_range_to_lsp_strict(v_range)
    }

    /// Converts an LSP range in the virtual module back to its virtual byte
    /// range and unit/header/synthetic mapping (strict mode).
    pub fn lsp_range_to_mapping_strict(
        &self,
        range: LspRange,
    ) -> Result<VirtualRangeMapping, PositionError> {
        let v_range = self.source.lsp_range_to_utf8_strict(range)?;
        self.segments.virtual_range_to_mapping(v_range)
    }

    /// Converts an LSP range in the virtual module back to its mapping in
    /// lenient mode, preserving all boundary adjustments.
    pub fn lsp_range_to_mapping_lenient(
        &self,
        range: LspRange,
    ) -> LenientResult<VirtualRangeMapping> {
        let res = self.source.lsp_range_to_utf8_lenient(range);
        let mapping = self
            .segments
            .virtual_range_to_mapping(res.value)
            .expect("lenient virtual byte range is always in bounds");
        LenientResult {
            value: mapping,
            adjustments: res.adjustments,
        }
    }

    /// Converts a Lean `--json` range in the virtual module back to its
    /// unit/header/synthetic mapping (strict mode).
    pub fn lean_json_range_to_mapping_strict(
        &self,
        range: LeanJsonRange,
    ) -> Result<VirtualRangeMapping, PositionError> {
        let v_range = self.source.lean_json_range_to_utf8_strict(range)?;
        self.segments.virtual_range_to_mapping(v_range)
    }

    /// Converts a Lean `--json` range in the virtual module back to its
    /// mapping in lenient mode.
    pub fn lean_json_range_to_mapping_lenient(
        &self,
        range: LeanJsonRange,
    ) -> LenientResult<VirtualRangeMapping> {
        let res = self.source.lean_json_range_to_utf8_lenient(range);
        let mapping = self
            .segments
            .virtual_range_to_mapping(res.value)
            .expect("lenient virtual byte range is always in bounds");
        LenientResult {
            value: mapping,
            adjustments: res.adjustments,
        }
    }
}
