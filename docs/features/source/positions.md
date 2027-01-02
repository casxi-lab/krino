# Source text normalization and unified position conversion

This document specifies the host-side source text ingestion and coordinate
conversion layer implemented in [`krino-source`](../../../crates/krino-source/src/lib.rs).
Host runs are development-only (`ExecutionMode::HostSimulated`), do not claim
device isolation, and never imply that a proof has been checked.

## LF-only source snapshots

Every internal position in `krino-source` addresses bytes of a
[`NormalizedSource`](../../../crates/krino-source/src/text.rs) snapshot: valid
UTF-8 using LF (`\n`) line endings only.

- **CRLF normalization.** When raw disk bytes contain CRLF (`\r\n`),
  `NormalizedSource::ingest_bytes` converts every `\r\n` to `\n`, sets
  `crlf_normalized() == true`, records `crlf_count()`, and retains both
  `raw_sha256()` (over the original disk bytes) and `snapshot_sha256()` (over
  the normalized LF-only bytes). When `crlf_normalized()` is `true`, snapshot
  byte offsets must never be indexed directly against the unnormalized disk
  bytes.
- **Standalone CR rejection.** Any standalone CR (`U+000D` not immediately
  followed by `U+000A`) is unconditionally rejected with
  `SourceTextError::StandaloneCarriageReturn`. On the pinned Lean v4.37.1
  toolchain, both `lean --server` and `lean --json` reject isolated carriage
  returns while keeping subsequent text on the same line, whereas generic LSP
  clients treat standalone CR as a line break, causing line and column numbers
  to diverge.
- **Frozen size caps.** Source ingestion rejects oversized inputs without
  truncation: `MAX_UNIT_BYTES` (`1 MiB`, measured against raw disk bytes before
  CRLF normalization) and `MAX_LINE_BYTES` (`16 KiB`, measured against
  normalized line content bytes excluding `\n`). The problem-level caps
  `MAX_PROBLEM_BYTES` (`4 MiB`) and `MAX_PROBLEM_UNITS` (`256`) are defined
  here as frozen constants and will be enforced by the subsequent problem
  assembly step.

## Unified UTF-8 byte-range representation

Internal positions across `krino-source` use half-open UTF-8 byte ranges
`ByteRange` (`[start, end)` with `start <= end`) whose endpoints lie on Unicode
scalar-value boundaries of the indexed text.

One single-source converter (`SourceIndex` in
[position.rs](../../../crates/krino-source/src/position.rs) and `SegmentTable`
/ `VirtualModuleIndex` in
[segment.rs](../../../crates/krino-source/src/segment.rs)) performs all three
coordinate conversions against krino's own UTF-8 bytes without trusting
external internal byte offsets:

1. **LSP UTF-16 positions** (`LspPosition` / `LspRange`): `0`-based line,
   `0`-based UTF-16 code-unit column.
2. **Lean `--json` positions** (`LeanJsonPosition` / `LeanJsonRange`):
   `1`-based line, `0`-based Unicode scalar-value (codepoint) column.
3. **Virtual-module segment mapping** (`SegmentTable` / `VirtualModuleIndex`):
   bidirectional mapping between assembled virtual-module UTF-8 byte ranges and
   `(UnitId, unit-local ByteRange)`. Assembler-synthesized spans
   (`SegmentKind::Header` and `SegmentKind::Synthetic`) belong to no proof
   unit; ranges spanning boundaries return `VirtualRangeMapping::CrossBoundary`
   with the exact overlapping unit slices. `SegmentTable::new` rejects directly
   adjacent `SegmentKind::Unit` segments with no intervening non-unit segment,
   preserving bijective unit-EOF roundtrips across assembled modules.

`SourceIndex` also handles CRLF line terminators on arbitrary non-snapshot text
for interoperability testing; this general converter property does not alter
the LF-only snapshot rule above.

## Strict and lenient modes

- **`ConversionMode::Strict`** rejects every boundary error with a typed
  `PositionError`: invalid UTF-8, byte offset out of bounds, non-UTF-8-char
  boundary, offset splitting `\r\n`, reversed range (`start > end`), LSP line
  or UTF-16 column out of bounds, UTF-16 column landing inside a surrogate
  pair, Lean `--json` line `0`, and Lean `--json` line or codepoint column out
  of bounds.
- **`ConversionMode::Lenient`** never panics and returns a `LenientResult<T>`
  listing every explicit `LenientAdjustment` applied:
  - **Out-of-range line:** clamps to document EOF (`text.len()`) with
    `LenientAdjustment::LineClampedToEof` (consistent with Lean's
    `FileMap.lineStartPos` returning the final offset); Lean `--json` line `0`
    clamps to line `1` with `LenientAdjustment::JsonLineZeroClamped`.
  - **Out-of-range column (intentional divergence from Lean v4.37.1):**
    clamps to the addressed line's content end (`content_end`) with
    `LenientAdjustment::ColumnClampedToLineEnd` and never walks across `\n`
    into the following line. Measured behavior on pinned Lean v4.37.1
    (`6be762c4`) walks out-of-range UTF-16 columns on non-last lines across
    `\n` into subsequent lines (for example, `$/lean/plainGoal` at `(0, 36)` on
    a 10-character first line reads line 2). `krino-source` deliberately does
    not copy that cross-line walk.
  - **Mid-surrogate-pair UTF-16 column:** advances to the character boundary
    immediately after the non-BMP scalar value with
    `LenientAdjustment::MidSurrogatePairAdjusted`, matching measured Lean
    v4.37.1 behavior (where inserting at UTF-16 column 5 on `def 𝔽 : Nat := 1`
    places the text immediately after `𝔽` at column 6).
  - **Reversed range:** swaps endpoints to `[end, start)` and records
    `LenientAdjustment::ReversedRangeSwapped`.

## Verification

- **Fixed-seed zero-dependency property tests**
  ([position_properties.rs](../../../crates/krino-source/tests/position_properties.rs)),
  checked against an independent stdlib-only reference oracle built solely on
  `str::char_indices` and `char::encode_utf16`:
  - `prop_utf8_lsp_utf16_roundtrip_and_oracle_agreement`
  - `prop_utf8_lean_json_codepoint_roundtrip_and_oracle_agreement`
  - `prop_strict_rejects_invalid_boundaries_and_surrogate_middles`
  - `prop_lenient_clamps_oob_to_line_end_never_crosses_lf`
  - `prop_lenient_utf8_offset_and_range_conversions_and_adjustments`
  - `prop_virtual_module_segment_table_bidirectional_roundtrip`
  - `normalized_source_accepts_lf_normalizes_crlf_and_rejects_lone_cr`
  - `segment_table_rejects_gaps_overlaps_and_mismatched_lengths`
  - `sha256::tests::fips_180_4_and_block_boundary_vectors` (unit test)
- **Pinned-toolchain multi-byte end-to-end test**
  ([position_e2e_lean.rs](../../../crates/krino-source/tests/position_e2e_lean.rs),
  `#[ignore = "requires pinned Lean toolchain"]`):
  - `e2e_multibyte_diagnostics_map_to_exact_unit_identifiers`: runs both
    `lean --server` and `lean --json` on a multi-unit virtual module containing
    `𝔽` (4-byte UTF-8 / UTF-16 surrogate pair), `ℕ` (3-byte UTF-8), and a
    combining sequence (`a` + `U+0301`) on the same line, asserts UTF-16 and
    codepoint columns diverge, and verifies both convert back to the exact
    failing identifier slice in unit 2.
