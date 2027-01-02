# Source text normalization and unified position conversion

This document specifies the pure host-side source text ingestion and coordinate
conversion layer implemented in [`krino-source`](../../../crates/krino-source/src/lib.rs).
The unified position and segment converter (`position.rs`, `segment.rs`) is at
verification level **A1** (fixed-seed property tests checked against an
independent standard-library reference oracle plus pinned-toolchain end-to-end
tests; not a formal proof). Source text ingestion and SHA-256 hashing
(`text.rs`, private `sha256.rs`) are at verification level **A0** (deterministic
unit, boundary, and FIPS 180-4 vector tests). `krino-source` is a pure text and
coordinate library: it never claims device isolation and never produces
proof-checking verdicts.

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
  followed by `U+000A`) is unconditionally rejected everywhere with
  `SourceTextError::StandaloneCarriageReturn`. On the pinned Lean v4.37.1
  toolchain, Lean's parser rejects isolated CR in whitespace while leaving
  isolated CR inside line comments accepted without advancing the line counter,
  whereas generic LSP clients treat standalone CR as a line break, causing line
  and column numbers to diverge. Rejecting standalone CR unconditionally during
  ingestion eliminates both failure modes.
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
   with the exact overlapping unit slices. `SegmentTable::new` requires each
   `UnitId` to appear in at most one segment and rejects directly adjacent
   `SegmentKind::Unit` segments with no intervening non-unit segment,
   preserving exact bidirectional roundtrips for all unit offsets and ranges.
   Empty (zero-byte) units have zero byte overlap with non-empty ranges and are
   therefore omitted from non-empty range mappings, while a zero-width point
   range at an empty unit's exact virtual offset maps to
   `VirtualRangeMapping::SingleUnit(unit, [unit_start, unit_start))`.

`SourceIndex` also handles CRLF line terminators on arbitrary non-snapshot text
for interoperability testing; this general converter property does not alter
the LF-only snapshot rule above.

## Public interface and example

All `SourceIndex` coordinate conversions and `VirtualModuleIndex` range-mapping
entry points are exposed as paired `*_strict` and `*_lenient` methods;
unit-to-LSP helpers are strict-only, and `SegmentTable` mapping methods are
exact byte-offset operations:

- `SourceIndex`: `utf8_offset_to_{lsp,lean_json}_{strict,lenient}`,
  `utf8_range_to_{lsp,lean_json}_{strict,lenient}`,
  `{lsp,lean_json}_to_utf8_offset_{strict,lenient}`,
  `{lsp,lean_json}_range_to_utf8_{strict,lenient}`.
- `SegmentTable` / `VirtualModuleIndex`: `unit_offset_to_virtual`,
  `unit_range_to_virtual`, `virtual_offset_to_unit`,
  `virtual_range_to_mapping`, `unit_{offset,range}_to_lsp_strict`,
  `{lsp,lean_json}_range_to_mapping_{strict,lenient}`.

```rust
use krino_source::{LspPosition, NormalizedSource};

let snap = NormalizedSource::ingest_unit_bytes("def 𝔽 := Nat\r\n".as_bytes())?;
assert!(snap.crlf_normalized());
// `𝔽` occupies 4 UTF-8 bytes (4..8) and 2 UTF-16 code units (cols 4..6).
let after_f = snap.index().lsp_to_utf8_offset_strict(LspPosition::new(0, 6))?;
assert_eq!(&snap.text()[after_f..], " := Nat\n");
```

## Strict and lenient modes

- **Strict mode (`*_strict`)** rejects every boundary error with a typed
  `PositionError`: invalid UTF-8, byte offset out of bounds, non-UTF-8-char
  boundary, offset splitting `\r\n`, reversed range (`start > end`), LSP line
  or UTF-16 column out of bounds, UTF-16 column landing inside a surrogate
  pair, Lean `--json` line `0`, and Lean `--json` line or codepoint column out
  of bounds.
- **Lenient mode (`*_lenient`)** never panics and returns a `LenientResult<T>`
  recording every `LenientAdjustment` applied (for range conversions, start
  adjustments appear first, followed by end adjustments, followed by
  `ReversedRangeSwapped` if swapped). All eight variants are:
  - **`ByteOffsetClampedToEof`:** clamps a UTF-8 byte offset beyond
    `text.len()` to `text.len()`.
  - **`NonCharBoundaryFloored`:** floors a UTF-8 byte offset inside a
    multi-byte character **backward** to the start of that scalar value (in
    contrast to mid-surrogate-pair UTF-16 columns below, which advance forward).
  - **`OffsetInsideCrlfClamped`:** clamps a UTF-8 byte offset landing on `\n`
    of a `\r\n` terminator back to the line's `content_end`.
  - **`JsonLineZeroClamped`:** clamps Lean `--json` `line == 0` to `1`.
  - **`LineClampedToEof`:** clamps an out-of-range line index to document EOF
    (`text.len()`, consistent with Lean's `FileMap.lineStartPos`); line numbers
    are `0`-based for LSP and `1`-based for Lean `--json`.
  - **`ColumnClampedToLineEnd` (intentional divergence from Lean v4.37.1):**
    clamps an out-of-range column to the addressed line's `content_end` and
    never walks across `\n` into the following line. Measured behavior on
    pinned Lean v4.37.1 (`6be762c4`) walks out-of-range UTF-16 columns on
    non-last lines across `\n` into subsequent lines (for example,
    `$/lean/plainGoal` at `(0, 36)` on a 10-character first line reads line 2).
    `krino-source` deliberately does not copy that cross-line walk. For Lean
    `--json`, `line` records the `1`-based clamped line (`1` when `line == 0`
    was supplied).
  - **`MidSurrogatePairAdjusted`:** advances a UTF-16 column landing inside a
    surrogate pair **forward** to the character boundary immediately after the
    non-BMP scalar value, matching measured Lean v4.37.1 behavior (where
    inserting at UTF-16 column 5 on `def 𝔽 : Nat := 1` places the text
    immediately after `𝔽` at column 6).
  - **`ReversedRangeSwapped`:** swaps reversed endpoints `[start, end)` to
    `[end, start)`.

## Limitations

- `SourceIndex` assumes coordinate counts fit in `u32` (inputs exceeding
  `u32::MAX` lines or columns return `PositionError::CoordinateOverflow`).
- Problem directories, `problem.toml` loading (enforcing `MAX_PROBLEM_BYTES` and
  `MAX_PROBLEM_UNITS`), deterministic virtual-module assembly, diagnostic
  attribution, and bounded JSON/LSP framing are documented in
  [problem-format.md](problem-format.md); see
  [channel-comparison.md](channel-comparison.md) for the selected interactive
  elaboration channel (`lean --server` + RPC).

## Verification

- **Fixed-seed zero-dependency A1 property tests**
  ([position_properties.rs](../../../crates/krino-source/tests/position_properties.rs)),
  checked against an independent standard-library reference oracle using
  `str::char_indices`, `char::encode_utf16`, `str::is_char_boundary`, and
  `str::chars`:
  - `prop_utf8_lsp_utf16_roundtrip_and_oracle_agreement`
  - `prop_utf8_lean_json_codepoint_roundtrip_and_oracle_agreement`
  - `prop_strict_rejects_invalid_boundaries_and_surrogate_middles`
  - `prop_lenient_clamps_oob_to_line_end_never_crosses_lf`
  - `prop_lenient_utf8_offset_and_range_conversions_and_adjustments`
  - `prop_virtual_module_segment_table_bidirectional_roundtrip`
  - `segment_table_rejects_gaps_overlaps_and_mismatched_lengths`
- **A0 source-ingestion and digest tests**:
  - `normalized_source_accepts_lf_normalizes_crlf_and_rejects_lone_cr`
    ([position_properties.rs](../../../crates/krino-source/tests/position_properties.rs))
  - `sha256::tests::fips_180_4_and_block_boundary_vectors`
    ([sha256.rs](../../../crates/krino-source/src/sha256.rs))
- **Pinned-toolchain multi-byte end-to-end test**
  ([position_e2e_lean.rs](../../../crates/krino-source/tests/position_e2e_lean.rs),
  `#[ignore = "requires pinned Lean toolchain"]`):
  - `e2e_multibyte_diagnostics_map_to_exact_unit_identifiers`: runs both
    `lean --server` and `lean --json` (both with bounded timeouts) on a
    multi-unit virtual module containing `𝔽` (4-byte UTF-8 / UTF-16 surrogate
    pair), `ℕ` (3-byte UTF-8), and a combining sequence (`a` + `U+0301`) on the
    same line, asserts unit 1 produces zero errors, asserts UTF-16 column equals
    codepoint column `+ 2` (from the two `𝔽` scalars), and verifies both
    convert back to the exact failing identifier slice in unit 2.
