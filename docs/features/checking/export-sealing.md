# Export and sealing

`krino-check` holds the trusted export validation and sealing code for krino.
Its current scope on the host checking bench is `partial`: today it implements
the strict first-line export header parser and pinned whitelist verifier,
streaming Lean export format 3.1.0 body and dependency-closure validation,
FIPS 180-4 SHA-256 and RFC 8785 (JCS) canonical JSON encoding/verification,
`krino.seal/0` handoff sealing, `.olean` path and magic rejection, safe private
handoff opening (`open_for_check`), and post-check reverification
(`reverify_after_check`). Statement-side source rewriting and comparison, axiom
and unfinished-item analysis, and acceptance policy evaluation are planned;
running the proof checkers is planned outside this crate.

## Trust boundary

`crates/krino-check` is kept separate by both crate structure and repository checks:

- **No unsafe code.** `crates/krino-check/src/lib.rs` and every test target
  enforce `#![forbid(unsafe_code)]`.
- **Minimal third-party dependencies.** `crates/krino-check/Cargo.toml`
  declares no non-target dependencies, dev-dependencies, or build-dependencies,
  and reuses only the already-pinned `libc = "=0.2.192"` under
  `[target.'cfg(unix)'.dependencies]` for safe file-open flags and error
  constants (`O_NOFOLLOW`, `O_NONBLOCK`, and `ELOOP`). Strict RFC 8259 JSON
  parsing, RFC 8785 (JCS) canonicalization, and FIPS 180-4 SHA-256 are
  implemented in pure safe Rust inside `krino-check`.
- **No dependency on `krino-job`.** [Repository layout](../../layout.md#allowed-intra-workspace-dependencies)
  restricts `krino-check` to `none` for intra-workspace path dependencies,
  enforced across all dependency tables by the `deps` step of
  `cargo xtask check`.
- **No process spawning in library code.** Nothing under
  `crates/krino-check/src/` spawns subprocesses (`std::process::Command` is not
  used; `seal.rs` queries only `std::process::id()` for unique private directory
  names); running `leanexport` and the proof checkers belongs outside
  `krino-check`. Any caller invoking
  `leanexport` must explicitly set `LEAN_SYSROOT` to the digest-verified
  toolchain directory: when `LEAN_SYSROOT` is unset, `leanexport` resolves the
  sysroot by running `lean --print-prefix` from `PATH`, which may name another
  installation. Lean refuses compiled files that record another commit, but not
  those of a different build that records the same commit, and the first line
  of the export does not show the difference. Because `leanexport` prints line
  1 before exporting the body, callers must also verify that `leanexport` exits
  with status 0 before trusting its output.
- **Bounded input parsing.** The first-line reader reads at most
  `MAX_HEADER_LINE_BYTES` (4096 bytes, including `\n`) into a fixed-capacity
  buffer without reallocating, with container nesting capped at
  `MAX_HEADER_NESTING_DEPTH` (8). Streaming body validation bounds every body
  line (`ExportLimits::max_line_bytes`, default 16 MiB), total stream size
  (`ExportLimits::max_total_bytes`, default 256 MiB), and body JSON nesting
  depth (`MAX_BODY_NESTING_DEPTH`, 32). Each body line is parsed into a
  `JsonValue` AST before schema validation, so peak in-memory usage per line is
  bounded in proportion to the line cap, but can exceed the cap itself
  (empirical memory profiling is planned alongside body fuzzing). JCS canonicalization and
  raw-byte verification cap nesting at `MAX_JCS_NESTING_DEPTH` (32), and
  manifest reads and writes are capped at `MAX_MANIFEST_BYTES` (1 MiB).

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
values.

## Streaming format 3.1.0 body and closure validation

[export.rs](../../../crates/krino-check/src/export.rs) streams an export from
line 1 through EOF while computing its exact byte count, line count, and
SHA-256 digest on the fly (`validate_export_stream`):

- **Framing and strict JSON.** Every line must be LF-terminated UTF-8 with no
  `0x0D` (`\r`), no blank lines, no trailing tokens, no duplicate keys (even
  via `\uXXXX` escapes), and no `meta` record after line 1.
- **Sequential table indices.** Name records (`in`) start at `1` (`0` is
  implicit `Name.anonymous`), universe level records (`il`) start at `1` (`0`
  is implicit `Level.zero`), and expression records (`ie`) start at `0`. Every
  definition must equal the next sequential index (rejecting both duplicates
  and gaps), and every index reference must be strictly smaller than the
  current table length.
- **Strict record schema and safety rules.** Every record kind (`in`, `il`,
  `ie`, `axiom`, `def`, `opaque`, `thm`, `quot`, and `inductive`) is validated
  against exact required keys and types for format 3.1.0 (with `def`
  `hints.regular` bounded to `u32`). `mdata` expression
  records are rejected (`UnsupportedMData`). Any `axiom`, `opaque`, or
  `inductive` type/constructor/recursor with `isUnsafe: true` and any `def`
  whose `safety` is not `"safe"` (including `"unsafe"` and `"partial"`) is
  rejected (`UnsafeDeclaration`).
- **Declaration-line closure settlement.** Constant references are not rejected
  prematurely on `ie` lines; they are settled when a declaration line consumes
  those expressions, using an iterative non-recursive DAG walk (`O(E)` total
  time across shared DAGs):
  - `inductive` blocks register all `types`, `ctors`, and `recs` names first
    (rejecting duplicates), then verify all block constant references and
    expression trees so self-references and mutual inductives resolve while
    missing external dependencies fail.
  - `natVal` literals require a prior structural `Nat` declaration, and
    `strVal` literals require prior structural `Char.ofNat` and `String.ofList`
    declarations (single-segment spoofed names such as `"Char.ofNat"` do not
    match).
  - `proj.typeName` is settled as a constant reference.
  - `def`, `opaque`, and `thm` `all` arrays validate name-table indices without
    requiring mutual siblings to have been declared yet.
- **Non-empty export and unambiguous target resolution.** Duplicate
  declarations are rejected, streams with zero declarations fail with
  `EmptyExport`, targets containing control characters or empty segments fail
  with `InvalidTarget`, and every requested target constant name must be
  structurally declared before EOF. Target resolution maps each `.`-separated
  segment 1-to-1 with zero ambiguity: segments matching canonical non-negative
  decimals (`0` or `[1-9][0-9]*`, fitting in `u64`) resolve exclusively to
  `Name.num`, and all other segments resolve exclusively to `Name.str`. Lean
  names containing literal dots (such as `«a.b»`) cannot be expressed in dotted
  notation and fail as `MissingTarget`.

## Canonical JCS sealing and check handoff

Sealing binds the exact handed-off export bytes (never re-derived bytes) so a
check operates on the exact artifact that was sealed.

- **JCS subset and SHA-256** ([sha256.rs](../../../crates/krino-check/src/sha256.rs),
  [jcs.rs](../../../crates/krino-check/src/jcs.rs)). Canonical JSON follows
  RFC 8785 restricted to ASCII object keys (sorted by ASCII byte / UTF-16 code
  unit order) and exact integers in `[-(2^53 - 1), 2^53 - 1]` (rejecting `-0`,
  fractions, exponents, and out-of-range integers). Shared golden vectors live
  in [canonical-json.json](../../../crates/test-vectors/canonical-json.json).
  `verify_canonical_jcs_bytes` strictly parses raw bytes, re-canonicalizes the
  value, and requires exact byte-for-byte equality with the input.
- **`krino.seal/0` manifest** ([seal.rs](../../../crates/krino-check/src/seal.rs)).
  A `SealManifest` records `schema` (`"krino.seal/0"`), pinned `header`,
  `proof` (`file`, `bytes`, `lines`, `sha256`), optional `statement` (a second
  independent export file in the same bundle), non-empty unique `targets`,
  optional sorted non-overlapping `rewrite_spans` (permitted only when
  `statement` is present; `rewrite_spans` with `"statement": null` is rejected
  as `InvalidManifest`), `source_sha256`, `toolchain` (`version` and `githash`),
  `exporter_sha256`, `compile_job_id`, and `compression` (currently only
  `null`). Absent optional fields (`statement`, `rewrite_spans`, `compression`)
  are always serialized as explicit `null` and never omitted, preventing
  canonical byte ambiguity. The seal digest is `SHA-256(JCS(manifest))`.
  - **Caller-supplied provenance fields.** No component currently verifies
    `source_sha256`, `exporter_sha256`, or `compile_job_id` against files or
    jobs on disk: `krino-check` validates their structure (64-character
    lowercase hex or safe integer) and binds them into the canonical seal
    digest, while verification is the caller's responsibility today.
    Integrating `exporter_sha256` verification against `toolchain/lean.toml`,
    `source_sha256` computation from the input source, and `compile_job_id`
    tracking into `krino-export` and `krino-job` is planned.
- **Opening for check (`open_for_check`).** Opens the manifest and each export
  file using `O_NOFOLLOW | O_NONBLOCK` on Unix (rejecting symlinks, FIFOs,
  directories, and other non-regular files without blocking), rejects `.olean`
  paths and magic bytes, requires the manifest file's raw bytes to match
  canonical JCS byte-for-byte and equal the expected seal digest, copies the
  manifest and export file(s) into a newly created private `0o700` directory
  with `0o400` read-only file modes, and re-validates every copied export
  stream against the manifest's `header`, `bytes`, `lines`, `sha256`, and
  `targets`. Unix `O_NOFOLLOW` applies only to the final path component;
  directory checks on `output_dir` (in `seal_export_bundle`), `handoff_dir`,
  `private_parent`, and `private_dir` (in `reverify_after_check` and `close`)
  are check-then-use (`symlink_metadata`) and cannot prevent concurrent
  replacement of intermediate directory components. The
  private `0o700`/`0o400` copy and no-follow opens reduce accidental tampering
  risk; they do not eliminate host TOCTOU races or provide OS or hardware
  isolation.
- **Post-check reverification (`reverify_after_check`) and cleanup (`close`).**
  `reverify_after_check` re-checks `private_dir`, re-opens the private manifest
  and export copies with no-follow opens, rejects `.olean` paths and magic, and
  re-verifies canonical JCS manifest bytes, seal digest, byte lengths, and
  SHA-256 digests so tampering or replacement still present when reverification
  runs is detected before any conclusion is accepted (consistent with host race
  limits, a swap-and-swap-back while checking is in progress is not guaranteed
  to be detected). Callers can call `CheckedHandoff::close` for error-checked
  removal of the private directory (checking that `private_dir` is still a real
  directory before removal; dropping performs best-effort cleanup when `close`
  was not called).

## Cache-only `.olean` rule and two-layer defense

Lean `.olean` files are pointer-bearing runtime memory dumps used only as a
compilation cache; they are never proof objects and must never enter the
checking boundary. Two distinct layers enforce this rule:

1. **Check-worker launch boundary (`krino-job`).** Before launching a check
   worker on a Linux host, `crates/krino-job/src/host/linux.rs` rejects any
   program path, command argument, environment variable, or working-directory
   entry referencing `.olean` artifacts, as well as `--plugin` /
   `--load-dynlib` flags and untrusted loader/Lean environment keys.
2. **Check-input boundary (`krino-check`).** Both `seal_export_bundle` and
   `open_for_check` (and `reverify_after_check`) reject any path component
   matching `.olean`, `*.olean`, or `*.olean.*` (case-insensitive) and reject
   any file whose first five bytes match the Lean `b"olean"` header magic, even
   when renamed to an unrelated extension.

## Interface

- [whitelist.rs](../../../crates/krino-check/src/whitelist.rs): five pinned
  constants, `HeaderField`, and `ExportHeader`.
- [json.rs](../../../crates/krino-check/src/json.rs): `JsonValue`,
  `JsonError`, `JsonErrorKind`, `parse_json_line`, and `parse_json`.
- [header.rs](../../../crates/krino-check/src/header.rs):
  `MAX_HEADER_LINE_BYTES` (`4096`), `MAX_HEADER_NESTING_DEPTH` (`8`),
  `read_and_verify_header`, `parse_and_verify_header_line`, `HeaderError`,
  `HeaderErrorKind`, and `ALL_REJECTION_KINDS`.
- [sha256.rs](../../../crates/krino-check/src/sha256.rs): `Digest`,
  `DigestParseError`, `Sha256`, and `sha256`.
- [jcs.rs](../../../crates/krino-check/src/jcs.rs): `JCS_MAX_SAFE_INT`,
  `JCS_MIN_SAFE_INT`, `MAX_JCS_NESTING_DEPTH` (`32`), `JcsError`,
  `JcsErrorKind`, `canonicalize_value`, `canonicalize_json_bytes`, and
  `verify_canonical_jcs_bytes`.
- [export.rs](../../../crates/krino-check/src/export.rs):
  `MAX_BODY_NESTING_DEPTH` (`32`), `DEFAULT_MAX_LINE_BYTES`,
  `DEFAULT_MAX_TOTAL_BYTES`, `ExportLimits`, `ValidatedExport`, `ExportError`,
  `ExportErrorKind`, `ALL_EXPORT_ERROR_KINDS`, and `validate_export_stream`.
- [seal.rs](../../../crates/krino-check/src/seal.rs): `SEAL_SCHEMA`,
  `OLEAN_MAGIC`, `MAX_MANIFEST_BYTES`, `is_forbidden_olean_path`,
  `ExportFileEntry`, `RewriteSpan`, `SealManifest`, `SealBundleRequest`,
  `SealedBundle`, `CheckedHandoff`, `CheckedHandoff::reverify_after_check`,
  `CheckedHandoff::close`, `SealError`, `SealErrorKind`, `seal_export_bundle`,
  and `open_for_check`.

```rust
use std::io::BufReader;

use krino_check::export::{ExportLimits, validate_export_stream};

let sample = concat!(
    r#"{"meta":{"exporter":{"name":"lean4export","version":"3.1.0"},"#,
    r#""format":{"version":"3.1.0"},"#,
    r#""lean":{"version":"4.37.1","githash":"6be762c4573d467cf3159beda61a8e74cc269a36"}}}"#,
    "\n",
    r#"{"in":1,"str":{"pre":0,"str":"Demo"}}"#,
    "\n",
    r#"{"ie":0,"sort":0}"#,
    "\n",
    r#"{"axiom":{"name":1,"levelParams":[],"type":0,"isUnsafe":false}}"#,
    "\n",
);
let mut reader = BufReader::new(sample.as_bytes());
let validated = validate_export_stream(&mut reader, &["Demo"], ExportLimits::default())?;
assert_eq!(validated.declaration_count, 1);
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

- **Header unit and deterministic fuzz tests**
  ([header.rs](../../../crates/krino-check/src/header.rs),
  `crates/krino-check/tests/header_fuzz.rs`,
  `crates/krino-check/tests/whitelist_pins.rs`): cover every entry in
  `ALL_REJECTION_KINDS`, 16,384 deterministic fixed-seed fuzz mutations, and
  compiled whitelist parity with `toolchain/lean.toml`.
- **SHA-256 and JCS vector tests** (`crates/krino-check/tests/jcs_sha256.rs`):
  verify NIST FIPS 180-4 SHA-256 vectors (including streaming chunk boundaries
  and the 1,000,000-byte vector), all 12 checked-in vectors in
  [canonical-json.json](../../../crates/test-vectors/canonical-json.json), and
  raw-byte canonical JCS negatives.
- **Export body and closure tests** (`crates/krino-check/tests/export_closure.rs`):
  exercise every format 3.1.0 record and declaration kind, inductive block
  mutual references, `proj.typeName` and implicit `Nat` / `Char.ofNat` /
  `String.ofList` literal dependencies (including spoofed single-segment name
  rejection), `all` sibling handling, linear-time exponential DAG walking, and
  framing, schema, index, `mdata`, safety, duplicate, and target negatives.
- **Sealing, handoff, and `.olean` tests**
  (`crates/krino-check/tests/seal_handoff.rs`): verify proof-only and
  proof-plus-statement round-trips, `0o700`/`0o400` permissions on Unix,
  export tampering/truncation/append/swap negatives, symlinks, real OS FIFOs,
  directories, raw-byte non-canonical manifests, omitted optional fields,
  mid-check file/manifest replacement caught by `reverify_after_check`, and
  `.olean` rejection by both filename pattern and `b"olean"` magic bytes.
- **Pinned-toolchain integration tests**
  (`crates/krino-check/tests/leanexport_header.rs`,
  `crates/krino-check/tests/leanexport_closure_seal.rs`): marked
  `#[ignore = "requires pinned Lean toolchain"]` and executed automatically by
  the `lean` step of `cargo xtask check` on 64-bit Arm Linux. They compile and
  export corpus modules with the pinned `lean` and `leanexport`, validate
  every real export stream, seal and open via `open_for_check`, verify closure
  self-sufficiency using the pinned `leanchecker-paranoid --from-export`,
  reverify after check, confirm that both `krino-check` and
  `leanchecker-paranoid` reject real exports missing `Nat` or `total`, and
  confirm that `krino-check` rejects real string-literal exports missing
  `Char.ofNat` or `String.ofList`.

Run the non-toolchain test suite for `krino-check` with:

```sh
cargo test --manifest-path crates/Cargo.toml -p krino-check --locked
```

Run the ignored pinned-toolchain integration tests on 64-bit Arm Linux after
the release package has been unpacked under `target/lean/package`:

```sh
KRINO_LEAN_TOOLCHAIN_DIR="$PWD/target/lean/package" cargo test --manifest-path crates/Cargo.toml -p krino-check --locked --lib --bins --tests -- --ignored
```

## Limits and planned work

- Statement-side source rewriting and comparison, axiom and unfinished-item
  analysis, acceptance policy evaluation, and the `krino-export` orchestration
  crate remain planned. Running `leanchecker-paranoid` and `con-ron` for actual
  proof checking is planned outside `krino-check`, which starts no process. See
  [Scope](../../scope.md), [Repository layout](../../layout.md), and
  [Third-party code and data](../../third-party.md).
- Sealed manifests currently accept only uncompressed exports
  (`"compression": null`).
- Host checking runs and `0o700`/`0o400` private copies are for development
  and accidental-tampering reduction only; they do not provide OS or hardware
  isolation or replace on-device checking.
