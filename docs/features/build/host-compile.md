# Host native compilation

`krino-build` provides host native Lean compilation, canonical RFC 8785 (JCS)
build artifact manifests (`krino.build/0`), pure-Rust FIPS 180-4 SHA-256
hashing, and stage-attributed compile diagnostics on 64-bit Arm Linux
(`ubuntu-24.04-arm`). It has no crates.io dependencies beyond the workspace
crate `krino-job` ([Cargo.toml](../../../crates/krino-build/Cargo.toml)) and
enforces `#![forbid(unsafe_code)]` across its library and tests.

This document describes host native compilation in `crates/krino-build/`.
Managed native and interpreted execution are described in
[Host program execution](host-run.md), artifact formats and semantic
declarations are summarized in
[Artifact formats and semantics](artifact-semantics.md), and the
restricted-mode entry inventory, admission guards, and auxiliary
pre-elaboration syntax check are described in
[Restricted mode](restricted-mode.md).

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

## Artifact formats and semantics

`ArtifactFormat` defines the canonical format strings recorded in
`ArtifactIdentity::artifact_format`. Today `compile_host` produces **only**
`elf_executable`; the other four `ArtifactFormat` variants are planned or
scratch-only intermediates and are not emitted as public outputs by
`compile_host`, and LLVM bitcode (`--bc`) is unsupported:

| Format | `ArtifactFormat` string | Producer | Loader / executor | Counts as compiled artifact? | Status in `compile_host` |
| --- | --- | --- | --- | --- | --- |
| Native PIE ELF executable | `elf_executable` | `bin/leanc` link (`ld.lld`) | Host Linux dynamic loader (`/lib/ld-linux-aarch64.so.1`) | Yes | Implemented |
| Native shared library | `shared_library` | `bin/leanc -shared` | Host/runtime dynamic loader | Yes | Planned (not emitted) |
| Serialized Lean IR (`.ir` / `.ir.sig`) | `lean_ir` | `bin/lean` compiler IR | Module imports and interpreted execution | Intermediate / planned | Scratch-only intermediate for `module` files (public artifact planned) |
| Generated C source (`.c`) | `generated_c` | `bin/lean -c` | `bin/leanc -c` (`clang`) | Internal intermediate only | Scratch-only intermediate (not emitted) |
| Module archive (`.olean`/`.ilean`) | `olean` | `bin/lean -o`/`-i` | `bin/lean` elaborator | Elaboration / module artifact | Scratch-only intermediate (not emitted) |
| LLVM bitcode (`--bc`) | — | Not used | Not used | No | Unsupported |

Linkage model of `elf_executable`:

- `compile_host` emits a position-independent (`-pie`) ELF executable that
  statically links the Lean runtime and core archives (`libInit.a`,
  `libleanrt.a`, `libStd.a`), GMP, `libuv`, `libunwind`, `libssl`, `libcrypto`,
  and `libc++`/`libc++abi`.
- At runtime the executable still dynamically links the host's `glibc` and
  dynamic loader (`/lib/ld-linux-aarch64.so.1`). The `lib/glibc` files inside
  the release package are link-time stubs only; `toolchain.package_sha256` does
  not cover the host's runtime `glibc` or dynamic loader.

Semantic declarations:

1. **No portable bytecode.** Lean has no portable, stable bytecode format.
2. **Interpreted execution is not compiling.** Interpreting Lean code (for
   example `Lean.runMain` or `lean --run`) is not called compiling; see
   [Host program execution](host-run.md) for managed interpreted execution.
3. **Compiling is not checking a proof.** Compiled code is not protected by
   proof checking: a successful build or a program returning `true` never
   counts as a checked proof.
4. **Internal intermediates and numeric/runtime semantics.** Generated `.c`,
   `.o`, and (for `module` files such as `mod_private.lean`) `.ir`/`.ir.sig`
   files stay internal to scratch. Native executables follow the C toolchain's
   IEEE 754 floating-point rules (`-ffp-contract=off`), default to
   continue-on-panic mode (printing panic diagnostics to stderr and returning
   the type's `Inhabited` default value), map `IO Unit` to exit 0, `IO UInt32`
   to its numeric status, and uncaught `IO.Error` to stderr
   `uncaught exception: ...` with exit 1 (host cgroup wrappers classify status
   `129..=192` as POSIX signals), and configure their Lean task-manager thread
   pool from `LEAN_NUM_THREADS` with unspecified scheduling order across
   concurrent tasks (`-j` bounds `lean` itself; passing `-j` to a native
   executable forwards it as a user argument).
5. **Host results are development evidence only.** Every host build reports
   `ExecutionMode::HostSimulated`, and loadability is tied to the target
   architecture, host `glibc`/loader ABI, and pinned Lean toolchain commit
   (`.olean` headers are tied to the Lean release format and checked for commit
   githash when Lean is built with `CHECK_OLEAN_VERSION`).
6. **GMP licensing.** Statically linked Lean executables built against the
   pinned release package link GMP (`LGPL-3.0-or-later`); license terms and
   current non-distribution status follow
   [Third-party code and data](../../third-party.md) without introducing new
   device pre-installation or distribution compliance claims.

## Four-stage pipeline

`compile_host` in [compile.rs](../../../crates/krino-build/src/compile.rs)
drives the pinned Lean toolchain binaries directly through
`krino_job::JobLayer` and `krino_job::HostBackend` without invoking
`lake build`:

| Step | Program | Logical stages covered | Key arguments | Output (in scratch) |
| --- | --- | --- | --- | --- |
| 1 | `bin/lean` | `Elaborate`, `LowerIr`, `EmitC` | `-j <P>`, `--memory <MiB>`, `-DmaxHeartbeats=<N>`, `--json`, `-o <stem>.olean`, `-i <stem>.ilean`, `-c <stem>.c`, `<source_path>` | `<stem>.c` (checked & hashed) |
| 2 | `bin/leanc` | `CCompile` | `-c`, `-O2`, `-ffile-prefix-map=<scratch>=.`, `-o <stem>.o`, `<stem>.c` | `<stem>.o` (checked & hashed) |
| 3 | `bin/leanc` | `Link` | `-o <stem>`, `<stem>.o`, `-Wl,--build-id=none`, `-Wl,--threads=<P>` | `<stem>` PIE `elf_executable` (checked, hashed, copied) |

Pipeline invariants and operational limits:

- **Validated source paths, UTF-8 sources, and derived scratch stems.** Before
  creating scratch directories or launching any process,
  `validate_compile_request` / `validate_compile_source_path` rejects any
  `source_path` that is not a normalized relative `.lean` path (no leading or
  trailing `/`, no empty `//`, `.`, or `..` segments, no `\` or `\0`, non-empty
  filename stem, no segment starting with `-` to prevent option injection),
  rejects non-UTF-8 `source_bytes` (so `Utf8ByteRange` offsets are never skewed
  by replacement characters), and rejects non-UTF-8 toolchain or scratch
  directory paths. Scratch intermediate stems are derived from `source_path`,
  while Lean determines the module name itself from `source_path`.
- **Merged front-end step.** `lean` performs elaboration, IR lowering, and C
  emission in a single process; `StageRecord::merged_stages` records this
  honestly as `[Elaborate, LowerIr, EmitC]`. On a non-zero Step 1 exit,
  `compile_host` classifies post-frontend `EmitC` only when all three hold:
  `<stem>.olean` exists in scratch, no `severity: "error"` JSON diagnostics
  were emitted, and Step 1 stdout was not truncated.
- **No `lake build`.** Each step runs the exact verified binary under the
  pinned unpacked toolchain directory (`bin/lean` and `bin/leanc`).
- **Per-step budget and clock behavior.** All three steps set
  `HostCommandSpec::with_forward_budget_args(false)`. Only Step 1 (`lean`)
  receives `WorkerBudgetEnv::cli_args()` (`-j <parallelism>`, `--memory <MiB>`,
  `-DmaxHeartbeats=<N>`) explicitly before `--json` and positional arguments;
  Step 3 forwards `-Wl,--threads=<parallelism>` to `ld.lld`. `req.budget`
  applies independently to each of the 3 steps (so total wall-clock time across
  all steps can reach up to `3 × time_limit_ns`). `compile_host` uses the
  caller-supplied `JobClock` and currently exposes no external cancellation
  handle: a non-advancing `ManualClock` does not trigger wall-clock timeouts on
  non-terminating inputs.
- **Strict intermediate isolation, verified copy, `Stopped`, and `CleanupFailed`.**
  Compilation runs inside a private `0o700` scratch directory; `.olean`,
  `.ilean`, `.ir`/`.ir.sig` (for `module` files), `.c`, and `.o` remain
  strictly intermediate and are never published. If any build step terminates
  via signal (`FailureReason::WorkerCrash`), cancellation, or resource-budget
  exhaustion rather than a normal exit code, `compile_host` returns
  `CompileOutcome::Stopped { terminal, stages }` preserving completed `stages`
  without writing `output_artifact_path`. Only after Step 3 succeeds and passes
  bounded regular-file hashing does `compile_host` verify regular-file identity
  (`symlink_metadata().is_file()` plus Unix `dev`/`ino` match), create
  `output_artifact_path` with `OpenOptions::create_new(true)` (`0o755`),
  stream-copy while computing SHA-256 and verifying both exact byte count
  (`artifact_bytes`) and digest (`artifact_sha256`), and return
  `CompileOutcome::Built`. Any failure during copy, size/digest verification,
  or `set_permissions` removes the destination file on a best-effort basis
  (note: this is a verified `create_new` copy rather than a cross-filesystem
  atomic rename). Scratch cleanup runs unconditionally; if `remove_dir_all`
  fails, `compile_host` returns
  `BuildError::CleanupFailed { path, source, artifact_written, prior }`,
  preserving the prior `Result<CompileOutcome, BuildError>` and reporting
  accurately whether `output_artifact_path` had already been written.

## Environment whitelist, elaboration-time execution, and execution rights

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
- **Elaboration-time execution boundary (not a sandbox).** `ExecRight::None`
  governs workspace native plugin authorization only and is **not** a sandbox.
  During elaboration on the host, `lean` executes source-embedded `#eval`,
  macros, tactics, `run_tac`, `native_decide`, `initialize` hooks in imported
  modules (running when a file imports the module that defines them), and
  `include_str` with the host user's permissions without OS or hardware
  isolation. Files read at elaboration time via `include_str` are not tracked
  in `ArtifactIdentity::sources`.
- **Execution rights (`ExecRight`), restricted mode, and unsupported plugins.**
  Requests that require workspace plugin execution
  (`with_requires_plugin_exec(true)`) with `ExecRight::None` short-circuit
  through `check_prestart_exec_right` and `JobLayer` to
  `CompileOutcome::NeedsExecRight` before launching any process. When
  `CompileRequest::restricted_mode` is `true`, both native compilation and
  plugin requests are unconditionally refused before scratch creation or
  process launch with `CompileOutcome::RestrictedModeRefused` even when
  `ExecRight::Workspace` is granted; see [Restricted mode](restricted-mode.md).
  When `restricted_mode` is `false`, requests with
  `with_requires_plugin_exec(true)` and `ExecRight::Workspace` currently fail
  validation with
  `BuildError::InvalidRequest("plugin compilation is not supported yet")`,
  because workspace plugins are not yet implemented for single-unit host
  compilation.

## Canonical build manifest (`krino.build/0`) and reproducibility

[manifest.rs](../../../crates/krino-build/src/manifest.rs) strictly separates
pure artifact identity from execution-record metadata.

### Identity fields (`ArtifactIdentity`)

`ArtifactIdentity` contains **only** deterministic identity fields — zero
timestamps, zero host absolute paths, and zero job IDs:

- `schema`: fixed string `"krino.build/0"` (`BUILD_MANIFEST_SCHEMA`).
- `sources` (non-empty) and `imports`: normalized logical relative paths
  (rejecting leading/trailing `/`, empty `//`, `.`, `..`, `\`, and `\0`) paired
  with lowercase 64-hex SHA-256 digests, sorted lexicographically during
  canonicalization. Single-unit builds emit `imports: []`.
- `toolchain`:
  - `version` (`x.y.z`), `githash` (40 lowercase hex), `patchset`, and
    `package_sha256` (64 lowercase hex) validated for format by
    `PinnedToolchain::load` and transcribed from the `xtask`-verified
    [toolchain/lean.toml](../../../toolchain/lean.toml) (an unpacked directory
    cannot recompute the upstream release tarball digest);
  - `config_h_sha256` and parsed `LEAN_*` macros in `runtime_config` from a
    single bounded, non-symlink regular-file read of `include/lean/config.h`
    digest-verified against `[files]."include/lean/config.h"` in
    [toolchain/lean.toml](../../../toolchain/lean.toml).
- `programs`: measured 64-hex SHA-256 digests of `bin/lean`, `bin/leanc`,
  `bin/clang`, and `bin/ld.lld`, digest-verified by `PinnedToolchain::load`
  against the caller-supplied `expected_programs` (pinned in
  [toolchain/lean.toml](../../../toolchain/lean.toml)). `PinnedToolchain` keeps
  all of its fields private behind read-only accessors so external callers
  cannot forge an unverified toolchain handle bypassing `PinnedToolchain::load`.
- `options`: semantic compiler/linker options affecting code generation and
  reproducibility (`--json`, `-O2`, `-ffile-prefix-map=<scratch>=.`,
  `-Wl,--build-id=none`), with scratch paths normalized to
  `CANONICAL_PREFIX_MAP_OPTION`. Execution budget flags (`-j`, `--memory`,
  `-DmaxHeartbeats`, `-Wl,--threads`) are excluded from
  `ArtifactIdentity::options` and recorded only in
  `CompileRecord::stages[*].canonical_args`.
- `intermediate_c_sha256`, `intermediate_c_bytes`.
- `artifact_format` (`elf_executable` today; `shared_library`, `lean_ir`,
  `generated_c`, `olean` planned), `artifact_bytes`, `artifact_sha256`.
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
  `9_007_199_254_740_991`), strict 4-hex-digit `\uXXXX` and UTF-16 surrogate
  pair decoding, duplicate-key rejection, and depth limiting, plus a lenient
  parser (`parse_json_lenient`) for `lean --json` diagnostics.
- [sha256.rs](../../../crates/krino-build/src/sha256.rs) implements pure-Rust
  FIPS 180-4 SHA-256 along with `sha256_regular_file_bounded` and
  `read_regular_file_bounded`, which refuse symlinks and non-regular files and
  enforce upper byte bounds during streaming reads.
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
unintentional compiler-library linkage. In particular, executables that
`import Lean` can reach roughly 283 MB and are refused under the default limit.
Callers that intentionally compile compiler-importing binaries can raise the
ceiling explicitly on the request:

```rust
use krino_build::SizeLimits;

let limits = SizeLimits::default()
    .with_max_intermediate_bytes(64 * 1024 * 1024)
    .with_max_artifact_bytes(300_000_000);
```

## Compile error attribution

[error.rs](../../../crates/krino-build/src/error.rs) classifies non-zero stage
exits into `CompileStage` (`Elaborate`, `LowerIr`, `EmitC`, `CCompile`, `Link`)
and `CompileErrorClass`, returning `CompileOutcome::CompileError` with both
`diagnostics_complete: bool` and `attribution_indeterminate: bool`:

| `CompileErrorClass` | Typical trigger | Attribution details |
| --- | --- | --- |
| `Source` | Lean type/syntax error (`Elaborate`), IR/compiler lowering failure (`LowerIr`), or known user-declaration `EmitC` error (`EmitC`, e.g. extern `opaque main`) | Parses `lean --json` NDJSON diagnostics, mapping 1-based line and 0-based Unicode column to half-open UTF-8 byte ranges (`Utf8ByteRange`) across LF and CRLF sources. Uses `kind` first (`dependsOnNoncomputable` -> `LowerIr`; other named frontend kinds -> `Elaborate`), then anchored Lean 4.37.1 IR prefixes (`failed to compile definition`, ``failed to compile ` ``, `code generator does not support `). Known post-frontend `EmitC` user-declaration errors (`Expected Lean function declaration`, `invalid main function, incorrect arity when generating code`, `invalid export name '`, `failed to emit extern application '`) classify as `EmitC` / `Source`. Errors thrown by environment extensions and `[init]` code at the end of module import (`Environment.lean` from line 2374) have no fixed upstream message prefix and currently classify under `Source`. |
| `Dependency` | Missing module prefix, missing/corrupt/incompatible `.olean` or `.ir` module file, or duplicate import symbol (`Elaborate`) | Checked ahead of IR prefixes using exact Lean 4.37.1 import/module-load patterns (`unknown module prefix '`, `object file '...' of module ... does not exist`, `failed to open file '`, `failed to stat file '`, `failed to read file '`, or `failed to read '` whose quoted filename ends in `.olean`, `.olean.server`, `.olean.private`, `.ir`, or `.ir.sig`, `missing data file for module `, `missing IR data file for module `, and `import ... failed, environment already contains '`). |
| `ExternC` | Compiler `error:` or `fatal error:` in a user-supplied C file (`CCompile`) | Parses `file:line:col: error:` and `file:line:col: fatal error:` lines from `clang`/`leanc` whose path is neither the generated `<stem>.c` nor a toolchain header under `include/lean/` or `include/clang/`. |
| `Link` | Undefined symbol or linker error (`Link`) | Extracts symbols from `ld.lld: error: undefined symbol: <sym>` (and `undefined reference to`), then reverse-searches the Lean source for `@[extern "<sym>"]` (skipping `--` line comments, nested `/- ... -/` block comments, char literals, raw strings, and quoted string literals) to populate `symbol`, `line`, `column`, and `byte_range`. |
| `Toolchain` | Error in generated `.c`, toolchain headers, driver invocation, host module-region allocation failure (`failed to allocate <N> bytes for file '<path>'` for `.olean`, `.olean.server`, `.olean.private`, `.ir`, or `.ir.sig`), or unrecognized post-frontend `EmitC` failure | Captures host/driver/toolchain faults separately from user source and dependency errors. |

Truncated-output and indeterminate-attribution semantics:

- On Step 1 (`lean`), `diagnostics_complete` is `!stdout_snapshot.truncated`.
  If no `severity: "error"` JSON diagnostic survived **and**
  `stdout_snapshot.truncated` is `true` (regardless of whether `.olean`
  exists), `compile_host` refuses to guess `EmitC` or `Toolchain` and falls
  back to `(CompileStage::Elaborate, CompileErrorClass::Source)` with
  `diagnostics_complete = false` and `attribution_indeterminate = true`,
  emitting a diagnostic explaining that a larger output limit is needed to
  distinguish source from toolchain/EmitC failures.
- On Steps 2 and 3 (`CCompile` and `Link`), `diagnostics_complete` is
  `!stderr_snapshot.truncated`, and `attribution_indeterminate` is `true` when
  stderr was truncated and no structured compiler/linker diagnostic could be
  parsed.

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
    expected_config_h_sha256: &str,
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
        expected_config_h_sha256,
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

Portable tests (JCS golden vectors, SHA-256 NIST + boundary vectors, bounded
regular-file hashing/reading, manifest staleness/validation, all five error
classes including truncation/indeterminate attribution, `corpus/build/`
manifest completeness, `PinnedToolchain` digest/symlink/UTF-8 validation, and
`NeedsExecRight` / unsupported-plugin preflight):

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
| `uncaught_io.lean` | `1` | Uncaught `IO.userError` exiting 1 with empty stdout and diagnostic text on standard error. |
| `mod_private.lean` | `5` | `module` file with a `private` helper and `public def main` entry point. |
| `panic_multi.lean` | `0` | Runtime-driven repeated `panic!` calls and out-of-bounds array indexing without CSE collapse. |

Test suites covering `krino-build` and its `krino-job` integration:

- [jcs_and_sha256.rs](../../../crates/krino-build/tests/jcs_and_sha256.rs):
  non-circular golden-vector test slicing raw `"value"` substrings directly
  from [canonical-json.json](../../../crates/test-vectors/canonical-json.json),
  strict/lenient `\uXXXX` negative cases, NIST + 55/56-byte SHA-256 vectors,
  and symlink/oversize file rejection.
- [manifest_and_errors.rs](../../../crates/krino-build/tests/manifest_and_errors.rs):
  identity vs record separation, order-insensitive `is_stale`, normalized
  relative-path rejections, empty-field rejections, exact literal `SizeLimits`
  defaults and overrides, all five `CompileErrorClass` paths plus counterexamples,
  truncated-stdout indeterminate fallback (`has_olean` false and true), C
  `fatal error:` attribution, comment/string-skipping `@[extern]` lookup,
  non-error warning/info retention, `corpus/build/corpus.toml` completeness,
  `PinnedToolchain` digest/config.h/version/githash/symlink/UTF-8 checks,
  invalid source path & non-UTF-8 source rejection, unsupported workspace
  plugin rejection, and pre-start `NeedsExecRight` zero-launch short-circuiting.
- [host_compile_lean.rs](../../../crates/krino-build/tests/host_compile_lean.rs):
  Linux suite testing `corpus/build/corpus.toml` completeness, pre-launch
  source-path rejection, locked-parent `CleanupFailed` preservation on both
  `CompileError` and `Built` (`compile_host_cleanup_failed_preserves_built_and_artifact_written`),
  signal-killed worker termination (`compile_host_returns_stopped_when_worker_killed_by_signal`),
  deterministic `CCompile` `.o` ceiling and `actual == limit` boundary
  (`compile_host_enforces_c_compile_object_size_limit`), truncated `CCompile`
  and `Link` stderr handling
  (`compile_host_marks_c_compile_and_link_truncated_errors_incomplete`), and
  pinned-toolchain tests driven directly from `corpus/build/corpus.toml`
  dual-building all 6 frozen samples in different-length scratch directories
  and under different `-j` parallelism budgets, running each built ELF to check
  exit status and stdout/stderr, and exercising real-toolchain `LowerIr`,
  frontend `Elaborate` invalid `main`, post-frontend `EmitC` (`Source`),
  `sorry` warning retention & truncated `diagnostics_complete == false`,
  truncated failure `attribution_indeterminate == true`, `Link` (`@[extern]`),
  `.c`/artifact `SizeLimitExceeded`, and `NeedsExecRight`.
- [lean_thread_budget.rs](../../../crates/krino-job/tests/lean_thread_budget.rs):
  pinned-toolchain Linux test verifying `-j 1` vs `-j 4` propagated through
  `WorkerBudgetEnv::cli_args()` bounds Lean's worker thread pool.
