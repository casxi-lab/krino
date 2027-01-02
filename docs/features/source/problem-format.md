# Problem Directories, Virtual-Module Assembly, and Bounded Protocol Framing

`krino-source` defines the on-disk problem directory format (`problem.toml`), deterministic pure virtual-module assembly with named lookback isolation sentinels, synthetic-byte diagnostic attribution, and zero-dependency bounded JSON and LSP framing.

## Problem directory format (`problem.toml`)

A problem directory contains a `problem.toml` manifest and one to `256` relative `.lean` unit files. Standalone `.lean` files can also be loaded via `ProblemSnapshot::load_single_file`.

`problem.toml` uses a strict, zero-dependency TOML subset (`schema_version = 1`):

- Valid UTF-8 text using LF or CRLF line endings; standalone CR (`\r`) and NUL bytes are rejected.
- Maximum manifest size: `64 KiB` (`MAX_MANIFEST_BYTES`).
- `#` line comments outside double-quoted strings and blank lines.
- Root table: required `schema_version = 1` (no other root keys; unknown schema versions are rejected).
- Optional `[header]` table (at most once):
  - `imports = ["Init", ...]` — up to `64` dotted Lean module names (`MAX_HEADER_IMPORTS`).
  - `options = ["autoImplicit=false", ...]` — up to `64` `name=value` entries checked against the explicit safe frontend option whitelist (`MAX_HEADER_OPTIONS`).
  - `preamble = "..."` or multi-line `"""..."""` — optional header declarations such as `open`, `universe`, or `variable` (named `preamble` rather than Lean's `prelude` keyword).
- One to `256` (`MAX_PROBLEM_UNITS`) `[[units]]` entries, each containing only:
  - `id = "..."` — unique ASCII identifier (`[A-Za-z0-9_.-]+`, `1..=128` bytes).
  - `file = "<relative>.lean"` — relative `.lean` path with normal path segments only (no `..`, leading `/`, backslashes, or symlinks).
- Inline tables, dotted keys, single-quoted strings, unknown tables, unknown keys, duplicate keys, and symlinks at the root directory, intermediate directories, manifest, or unit files are rejected.

### Allowed `[header].options` whitelist

Only explicitly listed frontend options are accepted; kernel-bypass, solver, plugin, and unknown options (such as `debug.skipKernelTC`, `sat.solver`, or `maxHeartbeats=0`) are rejected:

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

1. Header (`SegmentKind::Header`): emitted `import ...`, `set_option ...`, and optional `preamble`.
2. Named header sentinel (`SegmentKind::Synthetic`): `section _krino_hdr\nend _krino_hdr\n`. Using a named empty section prevents Lean's `end <opt-ident>` grammar from swallowing an indented identifier at the start of unit 1 and isolates unit-1 leading-whitespace edits from the header.
3. Ordered proof units (`SegmentKind::Unit`), separated by a synthetic newline (when a unit lacks a trailing `\n`) and a named unit separator (`SegmentKind::Synthetic`): `section _krino_sep\nend _krino_sep\n`.

Inserting `section _krino_sep\nend _krino_sep\n` preserves `open`, `variable`, and `namespace` declarations across units while providing an incremental re-parsing barrier. Each `UnitAssemblyBounds` records both `unit_virtual_range` and `leading_ws_boundary_byte` (the start of the preceding `end _krino_hdr` or `end _krino_sep` line, strictly after the prior unit's end).

## Diagnostic attribution and per-unit caps

Diagnostics reported on the assembled virtual module are mapped back through `AssembledModule::attribute_virtual_range` and `attribute_diagnostics` and are never silently dropped:

- Diagnostics in header bytes or `section _krino_hdr` / `end _krino_hdr` are attributed to `DiagnosticOwner::Header`.
- Diagnostics inside a proof unit are attributed to `DiagnosticOwner::Unit` with `SyntheticAttribution::Exact`.
- Diagnostics landing on assembler-inserted separator bytes (`section _krino_sep` / `end _krino_sep`, such as when a unit ends with an incomplete `theorem foo : True := by`) are attributed to the immediately preceding unit's EOF zero-width point with `SyntheticAttribution::AttachedToPrecedingUnitEnd`.
- Diagnostics spanning multiple units are attributed to `DiagnosticOwner::CrossBoundary` carrying all touched unit slices.
- At most `1,024` diagnostics (`MAX_DIAGNOSTICS_PER_UNIT`) are retained per unit bucket; when a bucket exceeds `1,024`, the first `1,024` are retained and `AttributedDiagnosticsBatch::truncated_units` records the original count.

## Bounded JSON and LSP framing

All JSON and LSP frames received from an interactive language server are untrusted input and decoded with frozen bounds:

- Maximum LSP frame payload: `16 MiB` (`MAX_LSP_FRAME_BYTES`).
- Maximum JSON nesting depth: `64` (`MAX_JSON_DEPTH`).
- Maximum single JSON string length: `1 MiB` (`MAX_JSON_STRING_BYTES`).
- Maximum LSP header line length: `8 KiB` (`MAX_LSP_HEADER_LINE_BYTES`); maximum header lines per frame: `32` (`MAX_LSP_HEADER_LINES`).
- Duplicate JSON object keys and duplicate `Content-Length` headers are rejected.
- `parse_publish_diagnostics` and `parse_file_progress` preserve `version: Option<i64>` faithfully without fabricating `0` when the server omits a version stamp.
