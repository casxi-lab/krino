# Export and sealing

`krino-check` holds the trusted export validation code for krino. Its current
scope on the host checking bench is `partial`: today it implements the strict
first-line export header parser and pinned whitelist verifier, while streaming
body and dependency-closure validation, export sealing, statement-side rewrite
and comparison, axiom and unfinished-item analysis, and acceptance policy are
planned; running the proof checkers is planned outside this crate.

## Trust boundary

`crates/krino-check` is kept separate by both crate structure and repository checks:

- **No unsafe code.** `crates/krino-check/src/lib.rs` enforces
  `#![forbid(unsafe_code)]`.
- **Zero third-party dependencies.** `crates/krino-check/Cargo.toml` declares
  no dependencies, dev-dependencies, or build-dependencies.
- **No dependency on `krino-job`.** [Repository layout](../../layout.md#allowed-intra-workspace-dependencies)
  restricts `krino-check` to `none` for intra-workspace path dependencies,
  enforced across all dependency tables by the `deps` step of
  `cargo xtask check`.
- **No process spawning in library code.** Nothing under
  `crates/krino-check/src/` uses `std::process`; running `leanexport` belongs
  to the planned `krino-export` crate. Any caller invoking `leanexport` must
  explicitly set `LEAN_SYSROOT` to the digest-verified toolchain directory:
  when `LEAN_SYSROOT` is unset, `leanexport` resolves the sysroot by running
  `lean --print-prefix` from `PATH`, which may name another installation. Lean
  refuses compiled files that record another commit, but not those of a
  different build that records the same commit, and the first line of the
  export does not show the difference. Because `leanexport` prints line 1
  before exporting the body, callers must also verify that `leanexport` exits
  with status 0 before trusting its output.
- **Bounded input parsing.** The first-line reader reads at most
  `MAX_HEADER_LINE_BYTES` (4096 bytes, including the terminating `\n`) into a
  fixed-capacity buffer without reallocating, and the JSON parser rejects
  container nesting deeper than `MAX_HEADER_NESTING_DEPTH` (8).

## Pinned first-line export whitelist

Neither proof checker validates the metadata header on line 1 of an export
stream; see [Lean version](../../lean-version.md). `krino-check` therefore
verifies exact string equality on the decoded fields before any downstream
parsing or sealing consumes line 2.

| Field | Constant in [whitelist.rs](../../../crates/krino-check/src/whitelist.rs) | Pinned value | Source key in `toolchain/lean.toml` |
| --- | --- | --- | --- |
| `meta.exporter.name` | `EXPORTER_NAME` | `"lean4export"` | `exporter` |
| `meta.exporter.version` | `EXPORTER_VERSION` | `"3.1.0"` | `exporter-version` |
| `meta.format.version` | `FORMAT_VERSION` | `"3.1.0"` | `export-format` |
| `meta.lean.version` | `LEAN_VERSION` | `"4.37.1"` | `version` |
| `meta.lean.githash` | `LEAN_GITHASH` | `"6be762c4573d467cf3159beda61a8e74cc269a36"` | `commit` |

`toolchain/lean.toml` is the single source of truth. The `pins` step of
`cargo xtask check` parses `crates/krino-check/src/whitelist.rs` and fails if
any constant is missing, duplicated, malformed, or differs from
`toolchain/lean.toml`. Matching is strictly exact: there is no major-version
compatibility, no prefix matching, and no whitespace trimming inside field
values. The comparison is on the decoded strings, so key order, spaces and tabs
between tokens, and `\uXXXX` escapes do not matter.

## Interface

- [whitelist.rs](../../../crates/krino-check/src/whitelist.rs) exposes the five
  pinned constants, `HeaderField` (with `ALL`, `path`, and `expected`), and
  `ExportHeader` (with `expected`, `field`, and `first_mismatch`).
- [header.rs](../../../crates/krino-check/src/header.rs) exposes:
  - `MAX_HEADER_LINE_BYTES` (`4096`) and `MAX_HEADER_NESTING_DEPTH` (`8`);
  - `read_and_verify_header<R: BufRead>(reader: &mut R) -> Result<ExportHeader, HeaderError>`,
    which reads at most `MAX_HEADER_LINE_BYTES` up to and including the first
    `\n` and leaves `reader` positioned at byte 0 of line 2 on success;
  - `parse_and_verify_header_line(bytes: &[u8]) -> Result<ExportHeader, HeaderError>`,
    which verifies the first line of an in-memory byte slice;
  - `HeaderError`, `HeaderErrorKind` (with exhaustive `is_parse_rejection`),
    and the single exhaustive `ALL_REJECTION_KINDS` table.

```rust
use std::io::BufReader;

use krino_check::header::read_and_verify_header;

let sample = concat!(
    r#"{"meta":{"exporter":{"name":"lean4export","version":"3.1.0"},"#,
    r#""format":{"version":"3.1.0"},"#,
    r#""lean":{"version":"4.37.1","githash":"6be762c4573d467cf3159beda61a8e74cc269a36"}}}"#,
    "\n",
    r#"{"in":1,"str":{"pre":0,"str":"Nat"}}"#,
    "\n",
);
let mut reader = BufReader::new(sample.as_bytes());
let header = read_and_verify_header(&mut reader)?;
assert_eq!(header.lean_version, "4.37.1");
```

## Header rejection table

Every invalid or non-whitelisted first line returns a typed `HeaderError` with
one of the following `HeaderErrorKind` values:

| `HeaderErrorKind` | Trigger condition | Security rationale |
| --- | --- | --- |
| `IoError` | Underlying `BufRead` returns an I/O error other than `Interrupted` | Fail closed on stream read failures rather than accepting partial data |
| `EmptyInput` | Zero bytes read before EOF | Reject empty files and truncated pipes immediately |
| `LineTooLong` | The first line, including its `\n`, is longer than 4096 bytes | Bound memory and CPU before JSON parsing starts |
| `MissingNewline` | EOF reached within 4096 bytes without a terminating `\n` | Reject truncated first lines rather than accepting incomplete framing |
| `CarriageReturn` | Byte `0x0D` (`\r`) appears anywhere in the first line | Enforce canonical LF-only export framing and prevent line-splitting ambiguity |
| `InvalidUtf8` | First line bytes are not valid UTF-8 | Prevent encoding confusion before JSON lexical analysis |
| `EmptyLine` | First line contains only JSON spaces (`0x20`) and tabs (`0x09`) | Reject blank leading lines instead of skipping ahead into body records |
| `MalformedJson` | Invalid RFC 8259 JSON syntax (trailing comma, unescaped control byte `0x00..=0x1F`, leading zero in number, UTF-8 BOM, unclosed string/container, non-JSON token) | Prevent parser differentials between `krino-check` and downstream tools |
| `InvalidEscape` | Unknown string escape sequence or malformed `\uXXXX` hex digits | Reject non-standard escapes that another JSON reader might decode differently |
| `LoneSurrogate` | Unpaired UTF-16 high (`0xD800..=0xDBFF`) or low (`0xDC00..=0xDFFF`) surrogate | Reject ill-formed Unicode escape sequences consistently with UTF-8 |
| `NestingTooDeep` | Container (`{` or `[`) nesting exceeds `MAX_HEADER_NESTING_DEPTH` (8) | Prevent stack exhaustion on deeply nested attacker inputs |
| `TrailingContent` | Non-whitespace bytes remain after the top-level JSON value before `\n` | Reject concatenated JSON values smuggled onto line 1 |
| `NotAnObject` | Root value or `meta`, `meta.exporter`, `meta.format`, or `meta.lean` is not a JSON object | Enforce strict schema container types |
| `DuplicateKey` | Any object repeats a decoded key (including Unicode-escaped equivalents such as `"ver\u0073ion"`) | Prevent duplicate-key last-wins vs first-wins parser differentials |
| `UnknownKey` | Unexpected key in root, `meta`, `meta.exporter`, `meta.format`, or `meta.lean` (including non-meta export body records on line 1) | Reject unreviewed metadata extensions and misframed export streams |
| `MissingKey` | Missing `meta`, `exporter`, `format`, `lean`, `name`, `version`, or `githash` | Ensure every pinned identity field is explicitly present |
| `InvalidFieldType` | Any of the five leaf metadata fields is not a JSON string (for example a number, boolean, null, array, or object) | Prevent type coercion such as `3.1` vs `"3.1.0"` |
| `WhitelistMismatch(HeaderField)` | Any of the five decoded string fields (`ExporterName`, `ExporterVersion`, `FormatVersion`, `LeanVersion`, `LeanGithash`) differs from the compiled whitelist | Accept exports only from the exact pinned Lean release, exporter, and format |

## Verification

Verification level: **A1** for trusted code in `crates/krino-check/`.

- **Unit tests** ([header.rs](../../../crates/krino-check/src/header.rs)):
  verify canonical headers, reordered keys with RFC 8259 whitespace and valid
  `\uXXXX` escapes, multi-line reader positioning at byte 0 of line 2, exact
  4096-byte acceptance and 4097-byte rejection across single-slice and small
  chunked `BufReader` boundaries, `Interrupted` retries and I/O errors across
  start, mid-line, and 4096-byte probe boundaries, exact depth-8 nesting and
  sibling container depth decrements, escape and surrogate decoding plus raw
  control byte rejection across `0x00..=0x1F`, single-edit syntax and
  no-prefix-matching negatives, macro-generated exhaustiveness and uniqueness
  of `ALL_REJECTION_KINDS`, and deterministic rejection for every entry in
  `ALL_REJECTION_KINDS` (all 22 rejection kinds, including all five
  `WhitelistMismatch` fields and Unicode-escaped duplicate keys).
- **Deterministic fixed-seed fuzz tests**
  (`crates/krino-check/tests/header_fuzz.rs`): verifies untouched template
  acceptance directly, then executes 16,384 deterministic iterations from a
  fixed `SplitMix64` seed combining raw random bytes, mutated valid headers,
  and structured grammar/schema/whitelist mutations; asserts zero panics,
  performs parser-independent template validation of every accepted sample
  alongside `ExportHeader::expected()`, and asserts every parse/whitelist kind
  in `ALL_REJECTION_KINDS` (`kind.is_parse_rejection()`) is hit at least once.
- **Pinned-toolchain `leanexport` integration test**
  (`crates/krino-check/tests/leanexport_header.rs`): marked
  `#[ignore = "requires pinned Lean toolchain"]`, compiles a minimal Lean
  theorem with the unpacked pinned `lean`, runs the pinned `leanexport` with a
  clean environment (`LEAN_SYSROOT`, `LEAN_PATH`, and `LEAN_ABORT_ON_PANIC=1`),
  verifies the real first line through `read_and_verify_header` (and checks
  that line 2 starts with `{`), and confirms that flipping a character in the
  real `githash` or `version` is rejected. The `lean` step of
  `cargo xtask check` discovers and runs this test automatically on AArch64
  Linux.
- **Compiled whitelist pin test**
  (`crates/krino-check/tests/whitelist_pins.rs`): reads `toolchain/lean.toml`
  directly and asserts that every compiled constant returned by
  `HeaderField::expected()` matches the corresponding top-level key in
  `toolchain/lean.toml`.

Run the non-toolchain test suite for `krino-check` with:

```sh
cargo test --manifest-path crates/Cargo.toml -p krino-check --locked
```

Run the ignored pinned-toolchain integration test on 64-bit Arm Linux after the
release package has been unpacked under `target/lean/package`:

```sh
KRINO_LEAN_TOOLCHAIN_DIR="$PWD/target/lean/package" cargo test --manifest-path crates/Cargo.toml -p krino-check --locked --lib --bins --tests -- --ignored
```

## Limits and planned work

- Only the first-line header whitelist is implemented today. Streaming export
  body and dependency-closure validation, sealed export hashing and packaging,
  statement-side rewrite and comparison, axiom and unfinished-item analysis,
  and acceptance policy evaluation remain planned in `krino-check` and
  `krino-export`. Running `leanchecker-paranoid` and `con-ron` is planned as
  well, outside `krino-check`, which starts no process. See
  [Scope](../../scope.md), [Repository layout](../../layout.md), and
  [Third-party code and data](../../third-party.md).
- Host checking runs are for development only and do not provide OS or hardware
  isolation or replace on-device checking.
