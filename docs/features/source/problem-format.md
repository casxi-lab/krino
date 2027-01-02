# Problem Directories, Virtual-Module Assembly, and Bounded Protocol Framing

`krino-source` defines the on-disk problem directory format (`problem.toml`), deterministic pure virtual-module assembly with named lookback isolation sentinels, synthetic-byte diagnostic attribution, and zero-dependency bounded JSON and LSP framing.

## Problem directory format (`problem.toml`)

A problem directory contains a `problem.toml` manifest and one to `256` relative `.lean` unit files. Standalone `.lean` files can also be loaded via `ProblemSnapshot::load_single_file`.

`problem.toml` uses a strict, zero-dependency TOML subset (`schema_version = 1`):

- Valid UTF-8 text using LF or CRLF line endings; standalone CR (`\r`), NUL bytes, and unescaped control characters in strings or `#` comments are rejected.
- Maximum manifest size: `64 KiB` (`MAX_MANIFEST_BYTES`).
- Supported string escapes: `\"`, `\\`, `\n`, `\t`. Multi-line `"""..."""` strings (permitted only for `[header].preamble`) strip a single immediately following newline and do not support line-ending backslash continuation.
- Root table: required `schema_version = 1` (no other root keys; unknown schema versions are rejected).
- Optional `[header]` table (at most once):
  - `imports = ["Init", ...]` — up to `64` unique ASCII dotted Lean module names (`MAX_HEADER_IMPORTS`; Lean guillemet identifiers `«»` are not accepted).
  - `options = ["autoImplicit=false", ...]` — up to `64` unique `name=value` entries checked against the explicit safe frontend option whitelist (`MAX_HEADER_OPTIONS`).
  - `preamble = "..."` or `"""..."""` — optional header declarations such as `open`, `universe`, or `variable` (named `preamble` rather than Lean's `prelude` keyword).
- One to `256` (`MAX_PROBLEM_UNITS`) `[[units]]` entries, each containing only:
  - `id = "..."` — unique ASCII identifier (`[A-Za-z0-9_.-]+`, `1..=128` bytes).
  - `file = "<relative>.lean"` — relative `.lean` path split on `/` with non-empty normal segments only (no leading/trailing `/`, empty `//`, `.`, `..`, backslashes, or symlinks).
- Inline tables, dotted keys, single-quoted strings, unknown tables, unknown keys, duplicate keys/imports/options, and symlinks (root directory including trailing `/` and `/.` forms, intermediate directories, manifest, or unit files) are rejected. Note that checking intermediate directory segments before opening files is non-atomic on host filesystems; the leaf file open uses `O_NOFOLLOW | O_NONBLOCK` on Linux.
- Validated structs (`LeanOption`, `ProblemHeader`, `ProblemUnit`, `ProblemSnapshot`, `ProblemManifest`) keep private fields with read-only getters so invariants cannot be bypassed or mutated after construction. `ProblemSnapshot::problem_sha256` hashes the header, ordered unit IDs, and normalized unit digests (independent of on-disk relative file paths).

### Allowed `[header].options` whitelist

This whitelist governs `[header].options` only; `set_option` commands written inside `preamble` or proof unit bodies are not filtered here, and kernel-bypass protection is enforced by the separate checking stage rather than source assembly.

| Option | Allowed value |
| --- | --- |
| `autoImplicit`, `relaxedAutoImplicit` | `true` or `false` |
| `pp.all`, `pp.explicit`, `pp.universes`, `pp.coercions`, `pp.funBinderTypes`, `pp.piBinderTypes`, `pp.proofs`, `pp.unicode.fun` | `true` or `false` |
| `linter.unusedVariables`, `linter.deprecated` | `true` or `false` |
| `maxHeartbeats`, `synthInstance.maxHeartbeats` | integer in `1..=10_000_000` |
| `maxRecDepth`, `synthInstance.maxSize` | integer in `1..=10_000` |

### Frozen source limits

- Per-unit file size: `<= 1 MiB` (`MAX_UNIT_BYTES`).
- Per-line length: `<= 16 KiB` (`MAX_LINE_BYTES`).
- Total problem source bytes: `<= 4 MiB` (`MAX_PROBLEM_BYTES`).
- Maximum units per problem: `<= 256` (`MAX_PROBLEM_UNITS`).
- Manifest file size: `<= 64 KiB` (`MAX_MANIFEST_BYTES`).

## Deterministic virtual-module assembly

`assemble_problem` is a pure function: identical `ProblemSnapshot` inputs always produce byte-for-byte identical virtual-module text, segment tables, and SHA-256 digests.

Assembly layout:

1. Imports (`SegmentKind::Header`, when non-empty): emitted `import ...` lines.
2. Preamble header-closing sentinel (`SegmentKind::Synthetic`, emitted whenever `[header].preamble` is present): `section _krino_pre\nend _krino_pre\n`. Placing this named empty section directly after `[header].imports` structurally closes Lean's module header so `preamble` cannot smuggle `import`, `prelude`, or `module` directives past `[header].imports` (Lean reports them as header errors).
3. Header options and preamble (`SegmentKind::Header`, when non-empty): emitted `set_option ...` lines followed by `preamble`.
4. Named header sentinel (`SegmentKind::Synthetic`): `section _krino_hdr\nend _krino_hdr\n`, preventing Lean's `end <opt-ident>` grammar from swallowing an indented identifier at the start of unit 1 and isolating unit-1 leading-whitespace edits from the header.
5. Ordered proof units (`SegmentKind::Unit`), separated by a synthetic newline (when a unit lacks a trailing `\n`) and a named unit separator (`SegmentKind::Synthetic`): `section _krino_sep\nend _krino_sep\n`.

Each `UnitAssemblyBounds` records `unit_virtual_range` and `leading_ws_boundary_byte` (the start of the preceding `end _krino_hdr` or `end _krino_sep` line, strictly after the prior unit's end).

## Diagnostic attribution and per-unit caps

Diagnostics reported on the assembled virtual module are mapped back through `AssembledModule::attribute_virtual_range` and `attribute_diagnostics`:

- `attribute_diagnostics` maps using `fullRange` when present and falls back to `range` (since Lean truncates `range` to the first line on multiline diagnostics), records any `LenientAdjustment`s on each `AttributedDiagnostic`, and propagates `PositionError` rather than silently reclassifying errors.
- Diagnostics in header bytes, `section _krino_pre` / `end _krino_pre`, or `section _krino_hdr` / `end _krino_hdr` are attributed to `DiagnosticOwner::Header`.
- Diagnostics inside a proof unit are attributed to `DiagnosticOwner::Unit` with `SyntheticAttribution::Exact`.
- Diagnostics landing on assembler-inserted separator bytes (`section _krino_sep` / `end _krino_sep`, such as when a unit ends with an incomplete `theorem foo : True := by`) are attributed to the immediately preceding unit's EOF zero-width point with `SyntheticAttribution::AttachedToPrecedingUnitEnd`.
- `DiagnosticOwner::CrossBoundary` covers any span crossing beyond a single segment kind (including unit + synthetic separator or header + unit, not only multi-unit spans), carrying all touched unit slices.
- Note on unclosed block comments: Lean reports an unclosed `/-` at EOF, so its diagnostic attributes to the final unit rather than the unit containing the opening `/-`.
- At most `1,024` diagnostics (`MAX_DIAGNOSTICS_PER_UNIT`) are retained per typed `DiagnosticBucket` (`Header`, `Unit(UnitId)`, or `CrossBoundary`, preventing name collisions with unit IDs); overflows record the original count in `AttributedDiagnosticsBatch::truncated_buckets`.

## Bounded JSON and LSP framing

All JSON and LSP frames received from an interactive language server are untrusted input decoded under frozen bounds:

- Maximum LSP frame payload: `16 MiB` (`MAX_LSP_FRAME_BYTES`).
- Maximum JSON nesting depth: `64` (`MAX_JSON_DEPTH`).
- Maximum single JSON string length: `1 MiB` (`MAX_JSON_STRING_BYTES`).
- Implementation cap on parsed JSON nodes per frame: `262,144` (`MAX_JSON_NODES`; not a frozen protocol limit — to be calibrated against real goal snapshots when goal decoding is added). Peak heap allocation at this cap depends strongly on JSON shape (on 64-bit macOS aarch64: `~12.0 MiB` for flat `[0,...]`, `~20.0 MiB` for `[[0],...]`, `~63.6 MiB` for minimal diagnostic objects, and `~83.1 MiB` for single-key objects `[{"a":0},...]` because each `BTreeMap` allocates a full leaf node). Exceeding `MAX_JSON_NODES` rejects the entire frame before per-unit `1,024` truncation runs (at ~18 nodes per minimal diagnostic, roughly 14,500 diagnostics in one full-document `publishDiagnostics` frame hit this cap).
- Maximum LSP header line length: `8 KiB` (`MAX_LSP_HEADER_LINE_BYTES`); maximum header lines per frame: `32` (`MAX_LSP_HEADER_LINES`).
- Duplicate JSON object keys and duplicate `Content-Length` headers are rejected; untrusted values echoed in error messages are truncated to `64` bytes.
- `krino-source` does not advertise `incrementalDiagnosticSupport`; `parse_publish_diagnostics` rejects `isIncremental: true` as a protocol error and preserves `version: Option<i64>` faithfully without fabricating `0`.
- `parse_file_progress` accepts only `FileProgressKind::Processing` (`1` or omitted) and `FileProgressKind::FatalError` (`2`), rejecting unknown numeric kinds as protocol errors.
