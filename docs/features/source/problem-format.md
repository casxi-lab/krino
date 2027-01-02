# Problem Directories, Virtual-Module Assembly, and Bounded Protocol Framing

`krino-source` defines the on-disk problem directory format (`problem.toml`),
deterministic pure virtual-module assembly with named lookback isolation
sentinels, synthetic-byte diagnostic attribution, and zero-dependency bounded
JSON and LSP framing. For managed interactive Lean language-server sessions,
see [problem-session.md](problem-session.md).

## Problem directory format (`problem.toml`)

A problem directory contains a `problem.toml` manifest and one to `256`
relative `.lean` unit files. Standalone `.lean` files can also be loaded via
`ProblemSnapshot::load_single_file`.

### Example `problem.toml`

```toml
schema_version = 1

[header]
imports = ["Init"]
options = ["autoImplicit=false", "maxHeartbeats=200000"]
preamble = """
open Nat
variable (n : Nat)
"""

[[units]]
id = "u1"
file = "units/u1.lean"

[[units]]
id = "u2"
file = "units/u2.lean"
```

### Strict TOML subset (`schema_version = 1`)

`problem.toml` is parsed by a zero-dependency strict TOML subset parser:

- Valid UTF-8 text using LF or CRLF line endings; standalone CR (`\r`), NUL
  bytes, and unescaped control characters in strings or `#` comments are
  rejected.
- Maximum manifest size: `64 KiB` (`MAX_MANIFEST_BYTES`); per-line cap:
  `16 KiB` (`MAX_LINE_BYTES`).
- Bare keys only (`[A-Za-z0-9_]+`); quoted keys, hyphenated keys, dotted keys,
  inline tables, and single-quoted literal strings are rejected.
- Supported string escapes: `\"`, `\\`, `\n`, `\t`. Multi-line `"""..."""`
  strings (permitted only for `[header].preamble`) strip a single immediately
  following newline and do not support line-ending backslash continuation.
- String arrays (`imports`, `options`) may span multiple lines, permit
  trailing commas, and allow `#` comments between elements.
- Root table: required `schema_version = 1` (no other root keys; unknown
  schema versions are rejected).
- Optional `[header]` table (at most once):
  - `imports = ["Init", ...]` — up to `64` unique ASCII dotted Lean module
    names (`MAX_HEADER_IMPORTS`; Lean guillemet identifiers `«»` are rejected).
  - `options = ["autoImplicit=false", ...]` — up to `64` unique `name=value`
    entries (optional inline whitespace around `=` permitted; numeric values
    accept unsigned ASCII decimal digits including leading zeros, checked
    against the whitelist ranges below) (`MAX_HEADER_OPTIONS`).
  - `preamble = "..."` or `"""..."""` — optional header declarations such as
    `open`, `universe`, or `variable` (named `preamble` rather than Lean's
    `prelude` keyword). An empty `preamble = ""` is treated as absent.
- One to `256` (`MAX_PROBLEM_UNITS`) `[[units]]` entries, each containing only:
  - `id = "..."` — unique ASCII identifier (`[A-Za-z0-9_.-]+`, `1..=128`
    bytes, rejecting `.`, `..`, and leading `-`).
  - `file = "<relative>.lean"` — relative `.lean` path split on `/` with
    non-empty normal segments only (no leading/trailing `/`, empty `//`, `.`,
    `..`, backslashes, `:`, control bytes, or symlinks). Multiple units may
    reference the same relative `.lean` file if desired (each unit gets its
    own unique `id` and snapshot copy).
- Unknown tables, unknown keys, duplicate keys/imports/options, and symlinks
  (root directory including trailing `/` and `/.` forms, intermediate
  directories, manifest, single-file target, or unit files) are rejected.
  Checking intermediate directory segments before opening files is non-atomic
  on host filesystems; leaf opens use `O_NOFOLLOW | O_NONBLOCK` on Linux
  (`x86_64` / `aarch64`) and verify `(dev, ino)` equality across
  `symlink_metadata` and the opened file descriptor on Unix.
- Validated structs (`LeanOption`, `ProblemHeader`, `ProblemUnit`,
  `ProblemSnapshot`, `ProblemManifest`, `UnitManifestEntry`) keep private
  fields with read-only getters and enforce unit (`1 MiB`), line (`16 KiB`),
  and total raw problem (`4 MiB`) caps on every constructor (`ProblemUnit::new`
  and `ProblemSnapshot::from_parts` match `load_dir`). `problem_sha256` hashes
  the header, ordered unit IDs, and normalized unit digests (independent of
  on-disk relative paths).

### Allowed `[header].options` whitelist

This whitelist governs `[header].options` only; `set_option` commands written
inside `preamble` or proof unit bodies are not filtered here, and kernel-bypass
protection is enforced by the separate checking stage rather than source
assembly.

| Option | Allowed value |
| --- | --- |
| `autoImplicit`, `relaxedAutoImplicit` | `true` or `false` |
| `pp.all`, `pp.explicit`, `pp.universes`, `pp.coercions`, `pp.funBinderTypes`, `pp.piBinderTypes`, `pp.proofs`, `pp.unicode.fun` | `true` or `false` |
| `linter.unusedVariables`, `linter.deprecated` | `true` or `false` |
| `maxHeartbeats`, `synthInstance.maxHeartbeats` | integer in `1..=10_000_000` |
| `maxRecDepth`, `synthInstance.maxSize` | integer in `1..=10_000` |

### Frozen source limits

- Per-unit file size: `<= 1 MiB` (`MAX_UNIT_BYTES`, raw bytes before CRLF
  normalization).
- Per-line length: `<= 16 KiB` (`MAX_LINE_BYTES`).
- Total problem source bytes: `<= 4 MiB` (`MAX_PROBLEM_BYTES`, raw bytes).
- Maximum units per problem: `<= 256` (`MAX_PROBLEM_UNITS`).
- Manifest file size: `<= 64 KiB` (`MAX_MANIFEST_BYTES`).

## Deterministic virtual-module assembly

`assemble_problem` is a pure function: identical `ProblemSnapshot` inputs
always produce byte-for-byte identical virtual-module text, segment tables,
and SHA-256 digests.

Assembly layout:

1. Imports (`SegmentKind::Header`, when non-empty): emitted `import ...` lines.
2. Preamble header-closing sentinel (`SegmentKind::Synthetic`, emitted whenever
   `[header].preamble` is non-empty): `section _krino_pre\nend _krino_pre\n`.
   Placing this named empty section directly after `[header].imports`
   structurally closes Lean's module header so `preamble` cannot smuggle
   `import`, `prelude`, or `module` directives past `[header].imports`.
   Because Lean parses an `import` command after the header as a terminal
   command, smuggling `import` inside `preamble` emits an error attributed to
   `DiagnosticOwner::Header` and halts elaboration before any unit runs (zero
   unit diagnostics does not mean the units elaborated; see
   [version-progress-staleness.md](version-progress-staleness.md) for fail-closed
   per-unit progress tracking and `documentSymbol` separator verification).
   Similarly, `#exit` in `preamble` is a terminal command that emits only a
   warning (not an error) while still halting elaboration before any unit runs.
3. Header options and preamble (`SegmentKind::Header`, when non-empty): emitted
   `set_option ...` lines followed by `preamble` (if `preamble` lacks a
   trailing `\n`, one newline is appended inside the `Header` segment).
4. Named header sentinel (`SegmentKind::Synthetic`):
   `section _krino_hdr\nend _krino_hdr\n`, preventing Lean's `end <opt-ident>`
   grammar from swallowing an indented identifier at the start of unit 1 and
   isolating unit-1 leading-whitespace edits from the header.
5. Ordered proof units (`SegmentKind::Unit`), separated by a synthetic newline
   (when a unit lacks a trailing `\n`) and a named unit separator
   (`SegmentKind::Synthetic`): `section _krino_sep\nend _krino_sep\n`.

Each `UnitAssemblyBounds` records `unit_virtual_range` and
`leading_ws_boundary_byte` (the start of the preceding `end _krino_hdr` or
`end _krino_sep` line, strictly after the prior unit's end).

## Diagnostic attribution and per-unit caps

Diagnostics reported on the assembled virtual module are mapped back through
`AssembledModule::attribute_virtual_range` and `attribute_diagnostics`:

- `attribute_diagnostics` maps using `fullRange` when present and falls back to
  `range` (which Lean truncates to the first line on many multiline elaboration
  diagnostics), records any `LenientAdjustment`s on each
  `AttributedDiagnostic`, and propagates `PositionError`.
- Diagnostics in header bytes, `section _krino_pre` / `end _krino_pre`, or
  `section _krino_hdr` / `end _krino_hdr` attribute to `DiagnosticOwner::Header`.
- Diagnostics strictly inside a proof unit attribute to `DiagnosticOwner::Unit`
  with `SyntheticAttribution::Exact`.
- Diagnostics landing solely on assembler-inserted separator bytes
  (`section _krino_sep` / `end _krino_sep`, or a unit's synthetic trailing
  newline) attribute to the immediately preceding unit's EOF zero-width point
  with `SyntheticAttribution::AttachedToPrecedingUnitEnd`.
- Diagnostics starting inside a proof unit and extending only into its
  immediately following synthetic separator bytes (such as an incomplete
  `theorem foo : True :=` at the end of a unit with a trailing newline, where
  Lean spans from `:=` through `section`) attribute to that same unit with
  `SyntheticAttribution::ExtendsIntoSeparator` (retaining the unit-local range)
  rather than spilling into `CrossBoundary`.
- `DiagnosticOwner::CrossBoundary` covers spans crossing multiple units,
  crossing between header and unit bytes, starting inside separator bytes and
  entering the following unit (which lists only that single touched unit), or
  whole-file server diagnostics (such as Lean file-worker fatal or
  stale-dependency diagnostics whose `fullRange` spans the entire document,
  listing all touched non-empty units). A synthetic-only range starting inside
  `_krino_hdr` and extending past an empty first unit into `_krino_sep` is
  attributed to `Header` because its start precedes
  `header_sentinel_range.end()`.
- Note on unclosed block comments: Lean reports an unclosed `/-` at EOF, so its
  diagnostic attributes to the final unit rather than the unit containing `/-`.
- At most `1,024` diagnostics (`MAX_DIAGNOSTICS_PER_UNIT`) are retained per
  typed `DiagnosticBucket` (`Header`, `Unit(UnitId)`, or `CrossBoundary`,
  preventing collisions with unit IDs such as `"_header"`); overflows record
  the original count in `AttributedDiagnosticsBatch::truncated_buckets`.

## Bounded JSON and LSP framing

All JSON and LSP frames received from an interactive language server are
untrusted input decoded under frozen bounds (clamped via `JsonLimits::clamped`
so callers cannot relax frozen ceilings):

- Maximum LSP frame payload: `16 MiB` (`MAX_LSP_FRAME_BYTES`).
- Maximum JSON nesting depth: `64` (`MAX_JSON_DEPTH`).
- Maximum single JSON string length: `1 MiB` (`MAX_JSON_STRING_BYTES`).
- Implementation cap on parsed JSON nodes per frame: `262,144`
  (`MAX_JSON_NODES`; not a frozen protocol limit — to be calibrated against
  real goal snapshots when goal decoding is added). Measured peak heap
  allocation at this cap on 64-bit macOS aarch64 (excluding up to `16 MiB` raw
  frame buffer and string contents): `~12.0 MiB` for flat `[0,...]`,
  `~31.6 MiB` for 63-deep nested arrays, `~83.1 MiB` for flat single-key
  objects `[{"a":0},...]`, and `~155.9 MiB` for 63-deep single-key object
  chains (`1.48 MiB` payload, `262,081` nodes at depth `64`) because each
  `BTreeMap` allocates a full leaf node. Exceeding `MAX_JSON_NODES` rejects the
  entire frame before per-unit `1,024` truncation runs (at ~18 nodes per
  minimal diagnostic, roughly 14,500 diagnostics in one full-document
  `publishDiagnostics` frame hit this cap).
- Maximum LSP header line length: `8 KiB` (`MAX_LSP_HEADER_LINE_BYTES`);
  maximum header lines per frame: `32` (`MAX_LSP_HEADER_LINES`).
- Stream synchronization contract: `read_lsp_frame` consumes the full
  `Content-Length` body before JSON parsing, so only `Err(LspError::Json(_))`
  leaves the reader aligned at the next frame header; all other errors leave
  the stream desynchronized. Even when the stream stays aligned after a
  content-limit rejection, that frame's contents are lost, so callers must
  surface an overflow/failure signal and never treat the dropped frame as empty
  diagnostics.
- Duplicate JSON object keys and duplicate `Content-Length` headers are
  rejected; untrusted values echoed in error messages are debug-escaped and
  truncated to `64` bytes to prevent terminal control-sequence injection.
- `parse_publish_diagnostics` rejects `isIncremental: true`, restricts
  `severity` to `1..=4` when present, and preserves `version: Option<i64>`.
- `parse_file_progress` accepts only `FileProgressKind::Processing` (`1` or
  omitted) and `FileProgressKind::FatalError` (`2`), rejecting unknown kinds.

## Limitations and verification

- Host filesystem directory traversal cannot make intermediate-directory
  symlink checks atomic; interactive elaboration is untrusted host simulation
  and never a proof-checking verdict.
- Unit and protocol invariants are verified by `tests/problem_and_protocol.rs`
  (manifest subset, option whitelist, symlink/root checks, exact size caps,
  assembly segment tables, `ExtendsIntoSeparator` / `AttachedToPrecedingUnitEnd`
  attribution, typed buckets, end-to-end LSP diagnostic frame decoding, and
  JSON/LSP adversarial bounds) under `cargo xtask check`.
