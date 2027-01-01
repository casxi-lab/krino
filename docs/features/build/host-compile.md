# Host native compilation

`krino-build` provides host native Lean compilation, canonical RFC 8785 (JCS)
build artifact manifests (`krino.build/0`), pure-Rust FIPS 180-4 SHA-256
hashing, and stage-attributed compile diagnostics on 64-bit Arm Linux
(`ubuntu-24.04-arm`). It has no crates.io dependencies beyond the workspace
crate `krino-job` ([Cargo.toml](../../../crates/krino-build/Cargo.toml)) and
enforces `#![forbid(unsafe_code)]` across its library and tests.

This document describes what is implemented today in `crates/krino-build/`.
Managed user-binary execution, interpreter execution, and restricted runtime
modes are planned as separate follow-up work and are not implemented in this
crate yet.

## Purpose and host honesty boundary

Host native compilation is at verification level **A0** and exists for
development, determinism checks, and CI verification:

- Every build executed through `compile_host` runs on the host OS via
  `krino_job::HostBackend` and records `ExecutionMode::HostSimulated` in
  `CompileRecord::execution_mode`.
- Host runs make no operating-system or hardware isolation claims.
- `krino-build` compiles Lean source to native artifacts and never performs
  proof checking, never produces proof-check conclusions, and never emits
  `"Proof passed"`. Proof checking belongs to the dual-checker pipeline
  described in [Lean version](../../lean-version.md).

## Four-stage pipeline

`compile_host` in [compile.rs](../../../crates/krino-build/src/compile.rs)
drives the pinned Lean toolchain binaries directly through
`krino_job::JobLayer` and `krino_job::HostBackend` without invoking
`lake build`:

| Step | Program | Logical stages covered | Key arguments | Output (in scratch) |
| --- | --- | --- | --- | --- |
| 1 | `bin/lean` | `Elaborate`, `LowerIr`, `EmitC` | `-j <P>`, `--memory <MiB>`, `-DmaxHeartbeats=<N>`, `--json`, `-o <stem>.olean`, `-i <stem>.ilean`, `-c <stem>.c`, `<source_path>` | `<stem>.c` (checked & hashed) |
| 2 | `bin/leanc` | `CCompile` | `-c`, `-O2`, `-ffile-prefix-map=<scratch>=.`, `-o <stem>.o`, `<stem>.c` | `<stem>.o` (checked & hashed) |
| 3 | `bin/leanc` | `Link` | `-o <stem>`, `<stem>.o`, `-Wl,--build-id=none`, `-Wl,--threads=<P>` | `<stem>` static native ELF (checked, hashed, copied) |

Pipeline invariants:

- **Validated source paths and derived scratch stems.** Before creating scratch
  directories or launching any process, `validate_compile_request` /
  `validate_compile_source_path` rejects any `source_path` that is not a clean
  relative `.lean` path with a non-empty filename stem or has any path segment
  starting with `-` (preventing option injection such as `--plugin=...` or
  `-o`). Scratch intermediate file stems (`<stem>.olean`, `<stem>.ilean`,
  `<stem>.c`, `<stem>.o`, `<stem>`) are derived from `source_path`, while Lean
  determines the module name itself from `source_path`.
- **Merged front-end step.** `lean` performs elaboration, IR lowering, and C
  emission in a single process; `StageRecord::merged_stages` records this
  honestly as `[Elaborate, LowerIr, EmitC]`. On a non-zero Step 1 exit,
  `compile_host` checks whether `<stem>.olean` was already emitted in scratch
  to distinguish post-frontend `EmitC` failures from `Elaborate` / `LowerIr`
  failures.
- **No `lake build`.** Each step runs the exact verified binary under the
  pinned unpacked toolchain directory (`bin/lean` and `bin/leanc`).
- **Explicit budget forwarding.** All three steps set
  `HostCommandSpec::with_forward_budget_args(false)`. Only Step 1 (`lean`)
  receives `WorkerBudgetEnv::cli_args()` (`-j <parallelism>`, `--memory <MiB>`,
  `-DmaxHeartbeats=<N>`) explicitly before `--json` and positional arguments.
  Step 3 forwards `-Wl,--threads=<parallelism>` to `ld.lld`.
- **Strict intermediate isolation and verified output copy.** Compilation runs
  inside a private `0o700` scratch directory; `.olean`, `.ilean`, `.c`, and
  `.o` remain strictly intermediate and are never published. Only after Step 3
  succeeds and passes bounded regular-file hashing does `compile_host` verify
  regular-file identity (`symlink_metadata().is_file()` plus Unix `dev`/`ino`
  match), create `output_artifact_path` with `OpenOptions::create_new(true)`
  (`0o755`), stream-copy while computing SHA-256 and verifying both exact byte
  count (`artifact_bytes`) and digest (`artifact_sha256`), and return
  `CompileOutcome::Built`. Any failure during copy, size/digest verification,
  or `set_permissions` removes the destination file on a best-effort basis so
  no partial artifact is left on disk (note: this is a verified `create_new`
  copy rather than a cross-filesystem atomic rename). Scratch cleanup runs
  unconditionally and surfaces I/O errors as `BuildError::CleanupFailed`.

## Environment whitelist and execution rights

- **Unconditional host environment stripping.** As specified in
  [Job model](../jobs/job-model.md), `krino_job::HostBackend` unconditionally
  strips inherited host environment variables for all three worker roles
  (`Compile`, `Run`, `Check`) in both cgroup v2 (`systemd-run --user --scope`
  + `/usr/bin/env -i`) and fallback modes, supplying protected
  `PATH=/usr/bin:/bin`, `TMPDIR`, `KRINO_REPORT_FILE`, and `LEAN_NUM_THREADS`
  after any `extra_env` entries so callers cannot override them.
- **Compile-only extra environment.** `compile_host` passes only `LEAN_SYSROOT`
  (pointing to the verified unpacked Lean package directory) and does not set
  `LEAN_PATH`. Single-unit compilation therefore supports importing only
  modules shipped inside the pinned release package (covered by
  `toolchain.package_sha256`); external workspace `.olean` imports are deferred
  to multi-module / Lake builds, which will record each imported `.olean` path
  and SHA-256 in `ArtifactIdentity::imports`.
- **Execution rights (`ExecRight`).** Document proof units default to
  `ExecRight::None`: launching the read-only toolchain binaries (`lean`,
  `leanc`, `clang`, `ld.lld`) writes output files without executing newly
  compiled user code. Requests that require plugin execution
  (`CompileRequest::with_requires_plugin_exec(true)`) require
  `ExecRight::Workspace`; when ungranted (`ExecRight::None`),
  `check_prestart_exec_right` short-circuits through `JobLayer` to
  `CompileOutcome::NeedsExecRight` before launching any process.

## Canonical build manifest (`krino.build/0`) and reproducibility

[manifest.rs](../../../crates/krino-build/src/manifest.rs) strictly separates
pure artifact identity from execution-record metadata.

### Identity fields (`ArtifactIdentity`)

`ArtifactIdentity` contains **only** deterministic identity fields — zero
timestamps, zero host absolute paths, and zero job IDs:

- `schema`: fixed string `"krino.build/0"` (`BUILD_MANIFEST_SCHEMA`).
- `sources` (non-empty) and `imports`: logical relative paths (rejecting
  absolute paths, `..`, `\`, and `\0`) paired with lowercase 64-hex SHA-256
  digests, sorted lexicographically during canonicalization. Single-unit builds
  emit `imports: []` because only release-package modules (covered by
  `toolchain.package_sha256`) can be imported.
- `toolchain`:
  - `version`, `githash`, `patchset`;
  - `package_sha256` from [toolchain/lean.toml](../../../toolchain/lean.toml)
    `[package].sha256`, covering static archives (`libInit.a`, `libleanrt.a`,
    GMP, libc) and `lib/lean` shared libraries in the release tarball. Because
    an archive digest cannot be recomputed from an unpacked directory, callers
    pass the digest already verified during toolchain installation (the `xtask`
    `lean` step) into `PinnedToolchain::load` for recording in the manifest;
  - `config_h_sha256` and parsed `LEAN_*` macros in `runtime_config` from
    `include/lean/config.h`.
- `programs`: measured 64-hex SHA-256 digests of `bin/lean`, `bin/leanc`,
  `bin/clang`, and `bin/ld.lld`, verified by `PinnedToolchain::load` against
  the caller-supplied `expected_programs` (pinned in
  [toolchain/lean.toml](../../../toolchain/lean.toml)). `PinnedToolchain` keeps
  all of its fields private behind read-only accessors so external callers
  cannot forge an unverified toolchain handle bypassing `PinnedToolchain::load`,
  and rejects non-UTF-8 toolchain or scratch directory paths before launching
  any process.
- `options`: semantic compiler/linker options affecting code generation and
  reproducibility (`--json`, `-O2`, `-ffile-prefix-map=<scratch>=.`,
  `-Wl,--build-id=none`), with scratch paths normalized to the literal
  placeholder `CANONICAL_PREFIX_MAP_OPTION`. Execution budget flags (`-j`,
  `--memory`, `-DmaxHeartbeats`, `-Wl,--threads`) are excluded from
  `ArtifactIdentity::options` and recorded only in
  `CompileRecord::stages[*].canonical_args`.
- `intermediate_c_sha256`, `intermediate_c_bytes`.
- `artifact_format` (`static_elf`, `shared_library`, `lean_ir`,
  `generated_c`, `olean`), `artifact_bytes`, `artifact_sha256`.
- `built_on`: host target pair (for example `"linux-aarch64"`).

### Record-only fields (`CompileRecord`)

`CompileRecord` holds non-identity execution metadata excluded from canonical
JCS bytes and staleness checks:

- `manifest_sha256`: SHA-256 hex digest of the canonical JCS bytes of
  `ArtifactIdentity`.
- `stages`: per-step `StageRecord` entries (`stage`, `merged_stages`,
  `program`, `program_version`, `program_sha256`, `canonical_args`,
  `exit_code`, `succeeded`), including per-run execution budget arguments such
  as `-j <P>`, `--memory <MiB>`, `-DmaxHeartbeats=<N>`, and `-Wl,--threads=<P>`.
- `diagnostics` and `diagnostics_complete`: non-error (`Warning` and `Info`)
  diagnostics collected from `lean --json` stdout on successful builds (for
  example `sorry` warnings), kept strictly outside `ArtifactIdentity` and
  `manifest_jcs`. `diagnostics_complete` is `true` only when Step 1's captured
  `stdout_snapshot` was not truncated (`!stdout_snapshot.truncated`); when
  stdout retention truncation occurs, `diagnostics_complete` is `false` to
  signal that warning or info diagnostics may have been dropped.
- `execution_mode`: `krino_job::ExecutionMode` (`HostSimulated` on host).
- `job_ids`: `krino_job::JobId` sequence allocated by `JobLayer`.
- `output_rel_path`: basename of the written output artifact.
- `intermediate_o_sha256`: SHA-256 hex digest of the intermediate `.o` object
  (used by reproducibility verification while `.o` remains inside scratch).

### Canonical JSON (JCS), SHA-256, and staleness

- [jcs.rs](../../../crates/krino-build/src/jcs.rs) implements RFC 8785 (JCS)
  serialization and strict parsing with ASCII object keys, exact integers in
  `-(2^53 - 1)..=(2^53 - 1)` (`-9_007_199_254_740_991` to
  `9_007_199_254_740_991`), UTF-16 surrogate pair decoding, duplicate-key
  rejection, and depth limiting, plus a lenient parser (`parse_json_lenient`)
  for `lean --json` diagnostics.
- [sha256.rs](../../../crates/krino-build/src/sha256.rs) implements pure-Rust
  FIPS 180-4 SHA-256 and `sha256_regular_file_bounded`, which refuses symlinks
  and non-regular files and enforces an upper byte bound during streaming reads.
- `ArtifactIdentity::is_stale(&other)` compares `canonical_jcs_bytes()` (and
  returns `true` if either side fails validation), so changing `sources` or
  `imports` input order or changing `CompileRecord` metadata never marks an
  artifact stale, whereas mutating any identity field (including
  `toolchain.package_sha256`) does.
- Both JCS and SHA-256 are verified against all 12 golden vectors in
  [canonical-json.json](../../../crates/test-vectors/canonical-json.json).

## Size ceilings

`SizeLimits` enforces caller-configurable byte ceilings after each tool
finishes writing its output inside the private scratch directory — blocking
subsequent compilation stages and output copying, rather than intercepting disk
writes mid-execution inside scratch:

| Limit | Default | Constant | Checked stage(s) |
| --- | --- | --- | --- |
| Per intermediate file (`.c`, `.o`) | `16_777_216` B (16 MiB) | `DEFAULT_MAX_INTERMEDIATE_BYTES` | `EmitC`, `CCompile` |
| Final output artifact | `33_554_432` B (32 MiB) | `DEFAULT_MAX_ARTIFACT_BYTES` | `Link` |

Exceeding a ceiling returns
`CompileOutcome::SizeLimitExceeded { stage, actual_bytes, limit_bytes, stages }`
and does not write `output_artifact_path`.

The 32 MiB default comfortably accommodates ordinary standalone Lean
executables (around 6 MiB on `linux-aarch64`) while blocking runaway builds and
unintentional compiler-library linkage. In particular, statically linked
executables that `import Lean` can reach roughly 283 MB and are refused under
the default limit. Callers that intentionally compile compiler-importing
binaries can raise the ceiling explicitly on the request:

```rust
use krino_build::SizeLimits;

let limits = SizeLimits::default()
    .with_max_intermediate_bytes(64 * 1024 * 1024)
    .with_max_artifact_bytes(300_000_000);
```

## Compile error attribution

[error.rs](../../../crates/krino-build/src/error.rs) classifies non-zero stage
exits into `CompileStage` (`Elaborate`, `LowerIr`, `EmitC`, `CCompile`, `Link`)
and `CompileErrorClass`:

| `CompileErrorClass` | Typical trigger | Attribution details |
| --- | --- | --- |
| `Source` | Lean type/syntax error (`Elaborate`) or IR/compiler lowering failure (`LowerIr`) | Parses `lean --json` NDJSON diagnostics, mapping 1-based line and 0-based Unicode column to half-open UTF-8 byte ranges (`Utf8ByteRange`) across LF and CRLF sources. Matches both named noncomputable kinds (`lean.dependsOnNoncomputable._namedError`) and anonymous-kind IR/compiler error text (`failed to compile`, `compiler ir`, `ir check`, `noncomputable`, `code generator`, `lcnf`) to `LowerIr`. |
| `Dependency` | Missing module prefix, incompatible `.olean` header, or missing object file (`Elaborate`) | Detected from `lean --json` / stderr dependency messages. |
| `ExternC` | Compiler error in a user-supplied C file (`CCompile`) | Parses `file:line:col: error:` lines from `clang`/`leanc` whose path is neither the generated `<stem>.c` nor a toolchain header under `include/lean/` or `include/clang/`. |
| `Link` | Undefined symbol or linker error (`Link`) | Extracts symbols from `ld.lld: error: undefined symbol: <sym>` (and `undefined reference to`), then reverse-searches the Lean source for `@[extern "<sym>"]` to populate `symbol`, `line`, `column`, and `byte_range`. |
| `Toolchain` | Error in generated `.c`, toolchain headers, driver invocation, or post-frontend C emission | Captures driver/toolchain faults separately from user source errors. |

## Interface and usage examples

### Rust API

```rust
use std::path::PathBuf;
use krino_build::{
    CompileOutcome, CompileRequest, HostCompileOptions, PinnedToolchain, ProgramDigests,
    SizeLimits, compile_host,
};
use krino_job::{JobBudget, ManualClock};

fn build_example(
    toolchain_dir: PathBuf,
    package_sha256: String,
    expected_programs: &ProgramDigests,
    source_bytes: Vec<u8>,
    output_bin: PathBuf,
) -> Result<(), Box<dyn std::error::Error>> {
    let tc = PinnedToolchain::load(
        toolchain_dir,
        "4.37.1",
        "6be762c4573d467cf3159beda61a8e74cc269a36",
        Vec::new(),
        package_sha256,
        expected_programs,
    )?;

    let req = CompileRequest::new("fib_args.lean", source_bytes, JobBudget::new(2, 500), output_bin)
        .with_size_limits(SizeLimits::default());

    match compile_host(&tc, &req, &HostCompileOptions::default(), ManualClock::new(0))? {
        CompileOutcome::Built { identity, manifest_jcs, record } => {
            assert_eq!(identity.canonical_jcs_bytes()?, manifest_jcs);
            assert!(!identity.is_stale(&identity));
            assert_eq!(record.stages.len(), 3);
        }
        other => return Err(format!("compile did not produce artifact: {other:?}").into()),
    }
    Ok(())
}
```

### Running tests

Portable tests (JCS golden vectors, SHA-256 NIST vectors, bounded regular-file
hashing, manifest staleness/validation, all five error classes, `corpus/build/`
manifest completeness, and zero-launch `NeedsExecRight` preflight):

```sh
cargo test --manifest-path crates/Cargo.toml --locked -p krino-build
```

Pinned-toolchain Linux integration tests (requiring `KRINO_LEAN_TOOLCHAIN_DIR`
pointing to an unpacked pinned Lean 4.37.1 release directory):

```sh
KRINO_LEAN_TOOLCHAIN_DIR=/path/to/lean-4.37.1 \
  cargo test --manifest-path crates/Cargo.toml --locked -p krino-build \
    --test host_compile_lean -- --ignored --nocapture

KRINO_LEAN_TOOLCHAIN_DIR=/path/to/lean-4.37.1 \
  cargo test --manifest-path crates/Cargo.toml --locked -p krino-job \
    --test lean_thread_budget -- --ignored --nocapture
```

## Frozen build samples (`corpus/build/`) and verification

Six small Lean 4.37.1 programs live in `corpus/build/` and are registered in
[corpus/build/corpus.toml](../../../corpus/build/corpus.toml) (separate from
`corpus/core/`). All expected exit codes stay outside `129..=192` so cgroup
shell wrappers and direct `waitpid` classify exits identically:

| Sample | Exit | Exercises |
| --- | --- | --- |
| `fib_args.lean` | `0` | Recursive Fibonacci computation, CLI argument forwarding (`one`, `two`), and clean exit 0. |
| `exit_code.lean` | `7` | Explicit non-zero `UInt32` exit status outside the POSIX signal range. |
| `unit_io.lean` | `0` | `IO Unit` entry point reading standard input to EOF and echoing to standard output. |
| `uncaught_io.lean` | `1` | Uncaught `IO.userError` exiting 1 with diagnostic text on standard error. |
| `mod_private.lean` | `5` | `module` file with a `private` helper and `public def main` entry point. |
| `panic_multi.lean` | `0` | Runtime-driven repeated `panic!` calls and out-of-bounds array indexing without CSE collapse. |

Test suites covering `krino-build` and its `krino-job` integration:

- [jcs_and_sha256.rs](../../../crates/krino-build/tests/jcs_and_sha256.rs):
  non-circular golden-vector test slicing raw `"value"` substrings directly
  from [canonical-json.json](../../../crates/test-vectors/canonical-json.json),
  negative parser cases, NIST SHA-256 vectors, and symlink/oversize file
  rejection.
- [manifest_and_errors.rs](../../../crates/krino-build/tests/manifest_and_errors.rs):
  identity vs record separation, order-insensitive `is_stale`, empty-field
  rejections, exact literal `SizeLimits` defaults and overrides, all five
  `CompileErrorClass` paths plus non-error warning/info retention (including
  UTF-8/CRLF spans, anonymous-kind IR lowering fallback, and `@[extern]` link
  lookup), `corpus/build/corpus.toml` completeness, `PinnedToolchain` expected
  digest and symlink verification, invalid source path pre-launch rejection,
  and pre-start `NeedsExecRight` zero-launch short-circuiting.
- [host_compile_lean.rs](../../../crates/krino-build/tests/host_compile_lean.rs):
  Linux suite testing pre-launch source-path rejection plus pinned-toolchain
  tests dual-building all 6 frozen samples in different-length scratch
  directories and under different `-j` parallelism budgets to assert
  byte-identical `.c`, `.o`, final ELF binary, and JCS manifest bytes, running
  each built ELF to check exit status and stdout/stderr, and exercising
  real-toolchain `LowerIr`, post-frontend `EmitC`, `sorry` warning retention
  outside `manifest_jcs`, `Link` (`@[extern]`), intermediate/artifact
  `SizeLimitExceeded`, and `NeedsExecRight` paths.
- [lean_thread_budget.rs](../../../crates/krino-job/tests/lean_thread_budget.rs):
  pinned-toolchain Linux test verifying `-j 1` vs `-j 4` propagated through
  `WorkerBudgetEnv::cli_args()` bounds Lean's worker thread pool.

Statically linked Lean executables built against the pinned release package
link GMP (`LGPL-3.0-or-later`); license terms and current non-distribution
status follow the existing record in
[Third-party code and data](../../third-party.md) without introducing new
distribution claims.
