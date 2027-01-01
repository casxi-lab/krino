# Host program execution

`krino-build` provides managed host execution of compiled native Lean binaries
and interpreted Lean modules on 64-bit Arm Linux (`ubuntu-24.04-arm`) through
`krino-job`, with strict environment whitelisting, caller-controlled run
admission, full-stream panic counting and abort policies, core-dump suppression
limits, mutually exclusive exit classification, and strict type and label
isolation from proof checking.

**Interpreted execution is not compiling.** Running Lean code through
`Lean.runMain` or `lean --run` executes a program in Lean's interpreter; it
never counts as compilation and never produces a compiled build artifact.

## Purpose and host honesty boundary

Host program execution is at verification level **A0** and exists for
development and CI verification:

- Every managed run executes via `krino_job::HostBackend` and records
  `ExecutionMode::HostSimulated` in `RunRecord::execution_mode`.
- Host runs make no operating-system or hardware isolation claims.
- `RunRecord` is strictly distinct from `CompileOutcome` and from `krino-check`
  proof-check conclusions: isolation from `krino-check` is enforced by
  crate-graph separation (`Cargo.toml` has zero dependency in either
  direction), while non-convertibility between `CompileOutcome` and `RunRecord`
  is enforced by `compile_fail,E0277` doctests on `RunRecord` (stable rustdoc
  verifies compilation failure).
- Every `RunRecord` marks program output non-terminal
  (`non_terminal_output == true`), never authorizes proof-check conclusion
  submission (`may_submit_conclusion == false`), and emits program-only
  vocabulary from `RunRecord::status_label()` — never `"Proof passed"`,
  `"verified"`, `"proposition verified"`, or `"policy met"`. A program that
  returns `true` or prints `"Proof passed ✓"` never yields a check conclusion.

## Execution modes

`RunMode` in [run.rs](../../../crates/krino-build/src/run.rs) supports three
execution paths, all setting `HostCommandSpec::with_forward_budget_args(false)`:

| `RunMode` | Driver / binary | `merged_stages` | User `.lean` needed at run time? |
| --- | --- | --- | --- |
| `NativeCompiled` | Compiled PIE ELF binary | `[NativeRun]` | No |
| `InterpretedRunMain` | `bin/lean <budget_args> --run KrinoRunMain.lean <module> -- <user_args...>` | `[Interpret]` | No (pre-elaborated `.olean*` and `.ir`/`.ir.sig` only) |
| `InterpretedSource` | `bin/lean <budget_args> --run <source> <user_args...>` | `[Elaborate, Interpret]` | Yes (fallback merging elaboration and interpretation) |

- **`SnapshotDigest`, `binary_sha256`, absolute paths, and pre-launch TOCTOU
  boundary.** All host-side path inputs must be absolute: `binary_path`,
  `olean_dir`, `extra_lean_paths`, `HostRunOptions::{working_dir, scratch_parent}`,
  `elaborate_unit_for_interpret`'s `output_dir`, and the `PinnedToolchain`
  directory (`source_path` in `InterpretedSource` stays a logical relative
  `.lean` path inside private scratch). Before launching a native executable,
  `prepare_run_command` hashes the regular binary file's contents via
  `sha256_regular_file_bounded` (refusing symlinks, non-regular files, and
  files above `HostRunOptions::max_binary_bytes`, default 512 MiB), checks that
  at least one execute bit (`mode & 0o111 != 0`) is set, records the digest in
  `RunRecord::binary_sha256`, and binds the `JobLayer` `SnapshotDigest` to that
  content digest (the binary is executed in place rather than copied to
  scratch). By contrast, `RunRecord::manifest_sha256` is optional
  caller-declared metadata forwarded from
  `RunMode::NativeCompiled::manifest_sha256` and is **not** re-verified against
  a build manifest file on disk. Similarly, `InterpretedSource` binds
  `SnapshotDigest` to `source_bytes` before launch. Because `binary_sha256` and
  the execute-bit check run before process launch, they do **not** prove the
  kernel `exec`s the exact same bytes if the file is modified or replaced
  between hashing and execution (pre-launch TOCTOU window on the A0 host
  bench). By contrast, `InterpretedRunMain`'s `SnapshotDigest` hashes only the
  requested `module_name` and does **not** bind module artifact or transitive
  dependency file contents.
- **Backend honesty diagnostics and scratch cleanup preservation.**
  `RunRecord::teardown_scope`, `RunRecord::memory_enforcement`,
  `RunRecord::teardown_note`, and `RunRecord::core_dump_caveat` are `None` when
  a launch is refused before spawning (`ExitReason::LaunchRefused`) and forward
  `HostJobRecord`'s honesty fields whenever a job was submitted to
  `HostBackend`. If removing a run's private scratch directory or shutting down
  the backend (`unterminated` jobs or `runtime_dir_cleanup_error()`) fails
  after execution completes, `finalize_run_record` / `run_host` return
  `BuildError::RunCleanupFailed { path, source, record }` preserving the full
  completed `RunRecord`, and `run_host` unconditionally calls
  `JobLayer::shutdown()` on every exit path. Similarly,
  `elaborate_unit_for_interpret` rejects pre-existing output artifacts or
  symlinks, refuses to copy artifacts when backend teardown is unconfirmed
  (requiring `ProcessTreeConfirmed` or `ProcessGroupOnly`), copies bounded
  regular files with `create_new`, rolls back partial copies on error (with
  any backend shutdown error attached), and returns
  `BuildError::ElaborateCleanupFailed` preserving `artifacts_written` if
  cleanup fails after output.

### Interpreted `Lean.runMain`: Approach A vs Approach B

Two `Lean.runMain` driver designs were evaluated against the pinned Lean 4.37.1
release:

- **Approach A (implemented primary path — `InterpretedRunMain`).** Invokes
  `bin/lean <budget_args> --run KrinoRunMain.lean <module> -- <user_args...>`
  using a fixed module driver (16 non-empty lines, `public import Lean` +
  `import all Lean.Shell`) that calls `Lean.initSearchPath`,
  `Lean.enableInitializersExecution`, `Lean.importModules` (at default
  `.private` level so `module` files load `.ir` and `.ir.sig`), and
  `Lean.runMain`. Pre-elaborated user modules are supplied strictly via
  `LEAN_PATH` (`olean_dir` contains zero user `.lean` files), stdout matches
  native execution byte-for-byte, and a missing `@[extern]` symbol is caught by
  Lean's C++ shell driver and reported cleanly with exit status 1. Because
  Approach A imports `Lean` and `Lean.Shell`, its job memory budget must be
  large enough to map the `Lean` compiler library's `.olean`/`.ir` regions
  (larger than `Init`-only modules or native executables).
- **Approach B (evaluated alternative, not chosen as default).** Links a small
  compiled driver (~33 KiB) against `libleanshared` via `leanc -leanshared`,
  avoiding driver elaboration (~0.14 s vs ~0.70 s for Approach A). However, an
  uncaught C++ `lean::exception` on a missing user `@[extern]` symbol bypasses
  Lean's shell handler and aborts the process with `SIGABRT`.
- **Fallback (`InterpretedSource`).** Retains `lean --run <source>` as an
  explicit fallback when only source bytes are available, honestly recording
  `merged_stages = [Elaborate, Interpret]` on `RunRecord`.

### Clean user argument forwarding

Because `HostBackend` appends `WorkerBudgetEnv::cli_args()` when
`forward_budget_args` is `true`, all three run modes explicitly set
`forward_budget_args = false`:

- `NativeCompiled` passes only `req.args` directly to the ELF executable.
- `InterpretedRunMain` and `InterpretedSource` place
  `WorkerBudgetEnv::cli_args()` (`-j`, `--memory`, `-DmaxHeartbeats`) strictly
  before `--run`. Lean's `shell.cpp` stops option scanning immediately upon
  seeing `--run`, and the Approach A driver strips one leading `--` sentinel,
  so user arguments (including `--`, `-j`, or `--memory`) arrive verbatim with
  zero leaked budget flags.

## Run admission policy and environment whitelist

### `RunAdmissionPolicy`

`RunAdmissionPolicy` belongs strictly to `krino-build`'s run admission layer
and is **not** a third `ExecRight` tier on `krino_job::RunRoleConfig` (which
carries no execution-right field):

- Both `restricted_mode` and `allow_native_run` default to `false`: native
  compiled execution is denied by default (`ExitReason::LaunchRefused` before
  any process spawns), while interpreted runs are permitted unless
  `restricted_mode` is `true`.
- A run in `prepare_run_command` or `run_host` is restricted if **either**
  `req.admission.restricted_mode` **or** `opts.restricted_mode` is `true`:
  both native and interpreted runs are unconditionally refused with
  `ExitReason::LaunchRefused` before scratch creation or process spawn, even
  if `allow_native_run` is `true`. Likewise, `elaborate_unit_for_interpret`
  refuses with `BuildError::RestrictedModeRefused` when `opts.restricted_mode`
  is `true`; see [Restricted mode](restricted-mode.md) for the full entry
  inventory and auxiliary pre-elaboration syntax check.
- On host, admission checks declare, validate, and refuse launches inside
  `krino-build`; they do not claim OS-level confinement.

### Strict environment whitelist

`krino_job::HostBackend` unconditionally clears the inherited host environment
for all worker roles and supplies protected `PATH=/usr/bin:/bin`, `TMPDIR`,
`LEAN_NUM_THREADS`, and `KRINO_REPORT_FILE`. Beyond those four variables,
`build_run_env` whitelists only:

| Execution mode | Allowed extra environment variables |
| --- | --- |
| `NativeCompiled` | `LEAN_BACKTRACE=0`, optional `LEAN_ABORT_ON_PANIC=1` (only under `PanicPolicy::Terminate`), optional `LEAN_STACK_SIZE_KB` |
| `InterpretedRunMain` | `LEAN_SYSROOT`, `LEAN_PATH`, `LEAN_BACKTRACE=0`, optional `LEAN_ABORT_ON_PANIC=1` (only under `PanicPolicy::Terminate`), optional `LEAN_STACK_SIZE_KB` |
| `InterpretedSource` | `LEAN_SYSROOT`, optional `LEAN_PATH`, `LEAN_BACKTRACE=0`, optional `LEAN_ABORT_ON_PANIC=1` (only under `PanicPolicy::Terminate`), optional `LEAN_STACK_SIZE_KB` |

Native runs strictly omit `LEAN_SYSROOT` and `LEAN_PATH`. As a consequence, a
native compiled Lean binary that explicitly calls `Lean.findSysroot` will fail
to locate a sysroot under `NativeCompiled` by design.

**Sideband report opt-out and A0 same-user caveat.** `run_host`,
`elaborate_unit_for_interpret`, and `compile_host` all set
`HostCommandSpec::with_parse_sideband_report(false)`. `KRINO_REPORT_FILE`
remains exported per `HostBackend`'s environment contract and is still cleaned
up after exit, but `HostBackend` ignores its contents (skipping both stage
polling and final report parsing) so user programs or elaboration `#eval` code
writing to `$KRINO_REPORT_FILE` cannot forge stage outcomes, `NeedsExecRight`,
or protocol errors. On the A0 host bench, however, the user program still runs
as the same OS user as the host backend and can alter or occupy state files
inside the backend runtime directory; A0 host records do not defend against an
intentionally adversarial program.

## Panic policies and full-stream panic counting

[panic.rs](../../../crates/krino-build/src/panic.rs) defines `PanicPolicy`,
`PanicCount`, and the 5-entry `LEAN_PANIC_PREFIXES` table verified against Lean
4.37.1 (`6be762c4573d467cf3159beda61a8e74cc269a36`):

- **`PanicPolicy::Continue` (default).** Does not set `LEAN_ABORT_ON_PANIC`
  (sets `LEAN_BACKTRACE=0`). Lean prints panic diagnostics to stderr and
  continues returning the type's `Inhabited` default value. Exception:
  `Promise.result!` (`PANIC: Promise.result!: `, `src/runtime/io.cpp:1858-1868`)
  blocks indefinitely after printing its panic line under `Continue` until a
  budget or cancellation stops the process.
- **`PanicPolicy::Terminate`.** Sets `LEAN_ABORT_ON_PANIC=1`, causing Lean to
  call `abort()` (`SIGABRT`) on the first panic.

`LEAN_PANIC_PREFIXES` registers five raw-byte line prefixes on `stderr` through
`krino-job`'s domain-agnostic `BoundedStreamBuffer::set_line_prefixes`, which
scans both retained chunks and post-budget discarded bytes across arbitrary
chunk boundaries:

| Prefix | Lean 4.37.1 origin |
| --- | --- |
| `PANIC at ` | `src/Init/Util.lean:51,71` |
| `Error: index out of bounds` | `src/runtime/object.cpp:530,535` |
| ``Error: invalid `String.Pos` at `String.get!` `` | `src/runtime/object.cpp:2438` |
| `PANIC: Promise.result!: ` | `src/runtime/io.cpp:1863` |
| `` `Task.get` called from a `(sync := true)` task `` | `src/runtime/object.cpp:1055` |

`PanicCount { count, complete }` sets `complete = stderr_snapshot.eof_reached`
(EOF only — it does **not** require a normal exit status, so `SIGABRT` runs
whose stderr pipe drained to EOF report `complete == true`).

Four counting limitations apply by construction:

1. Direct calls to `panic "arbitrary text"` that bypass the `panic!` macro
   have no fixed line prefix and are not counted.
2. User programs that print any of the five prefixes at the start of a stderr
   line are over-counted.
3. A panic emitted after an earlier stderr write lacking a trailing newline
   does not start at line position 0 and is missed.
4. If a user program redirects stderr via `IO.setStderr`, non-fatal panics
   routed through `io_eprintln` bypass process fd 2 and are not counted even
   though `complete == true`.

## Mutually exclusive exit reasons and signal/core handling

`ExitReason` classifies every run into one of nine mutually exclusive variants:
`Exited(i32)`, `UncaughtException { message }`, `InternalPanic { message }`,
`StackOverflow`, `Signaled { signal }`, `BudgetExceeded(BudgetKind)`,
`Stopped(CancelReason)`, `LaunchRefused { reason }`, and
`WorkerLost { reason }`.

- **Precedence and stderr heuristics.** Pre-launch refusal produces
  `LaunchRefused` (with `teardown_scope: None`). `Cancelled` always maps to
  `Stopped`, `ResourceExhausted` always maps to `BudgetExceeded`, and
  `Completed(Succeeded)` (exit code 0) **always** maps to `Exited(0)`.
  `StackOverflow`, `InternalPanic`, and `UncaughtException` are **stderr
  heuristics** checked strictly on non-zero exit (`1`) or `WorkerCrash`; a
  program that writes `Stack overflow detected. Aborting.`,
  `INTERNAL PANIC: ...`, or `uncaught exception: ...` to stderr and exits `0`
  always classifies as `Exited(0)`. Because these three heuristics inspect the
  bounded/retained stderr text (`StreamSnapshot::render_with_marker`), if the
  marker line falls inside a middle segment dropped by head/tail stream
  clipping or post-budget discard, classification misses it and falls back to
  `Exited(1)` or `Signaled` (whereas `PanicCount` uses full-stream raw-byte
  prefix scanning and is unaffected by retention clipping).
- **Cgroup `128+N` signal folding and residual `126`/`127` exec errors.** As
  documented in [Job model](../jobs/job-model.md), the cgroup v2 shell wrapper
  decodes POSIX `sh` exit statuses in `129..=192` as signal `N = status - 128`
  (`termination_signal: Some(N)`, `core_dumped: None`), whereas direct fallback
  `waitpid` distinguishes normal `exit 128+N` (`Exited(128+N)`) from actual
  signal death (`Signaled { signal: Some(N) }`, `core_dumped: Some(bool)`).
  Although `prepare_run_command` pre-checks that `NativeCompiled` targets are
  executable regular files before launch, if a binary becomes missing,
  non-executable, or lacks a required dynamic loader after pre-check, the
  cgroup wrapper (`exec /usr/bin/env -i -- "$@"`) reports `Exited(126)` or
  `Exited(127)`, whereas fallback direct `Command::spawn` reports
  `WorkerLost { reason: FailureReason::InternalError }` with the OS `io::Error`
  recorded in `RunRecord::teardown_note`.
- **Core-dump suppression (`RLIMIT_CORE`) and piped `core_pattern` caveat.**
  `HostBackend` installs an async-signal-safe `pre_exec`
  `setrlimit(RLIMIT_CORE, ...)` hook on every spawned worker in both cgroup and
  fallback modes: per Linux `core(5)`, `RLIMIT_CORE = 0` is ignored when
  `/proc/sys/kernel/core_pattern` pipes core dumps to a program starting with
  `|`, whereas Linux kernel `fs/coredump.c` (the piped coredump `limit == 1`
  sentinel check) aborts core dumping when `RLIMIT_CORE == 1` to prevent
  recursive handler dumps. Accordingly, when `/proc/sys/kernel/core_pattern`
  starts with `|` and the parent hard `RLIMIT_CORE` is at least 1 byte, the
  limit is set to `1` byte; otherwise it is set to `0`. Under a piped
  `core_pattern` when the parent process already has hard `RLIMIT_CORE == 0`,
  the child cannot raise the limit to `1`, Linux still invokes the piped core
  handler, no-core-file is **not** guaranteed, core dumps may still be written
  by the handler, `SIGABRT` teardown may be slower, and
  `RunRecord::core_dump_caveat` surfaces that condition explicitly (and
  likewise surfaces a conservative caveat when `/proc/sys/kernel/core_pattern`
  cannot be read or uses an `@` socket target).

## Non-terminating programs and clocks

Managed runs execute through `krino_job::JobLayer` and accept any `JobClock`:

- Deterministic cancellation, grace-period escalation, and deadline-vs-abort
  races use `ManualClock` via `create_run_backend`, `prepare_run_command`,
  `submit_prepared_run`, and `finalize_run_record`. Callers driving `JobLayer`
  directly must poll until both `layer.terminal(job).is_some()` and
  `layer.backend().is_job_settled(job)` hold before calling
  `finalize_run_record`, which otherwise returns `BuildError::InvalidRequest`
  without mutating `pending` or removing its active scratch directory.
  `PreparedHostRun::spec` is private (exposed read-only via
  `PreparedHostRun::spec()`); host test wrappers that mutate a prepared
  command (invalidating pre-launch checks and digests) are explicitly separated
  from the normal API.
- Real-time execution uses `krino_job::HostMonotonicClock::new()`, whose
  real-clock time-budget expiration and `TeardownScope::ProcessTreeConfirmed`
  teardown on a compiled infinite-loop Lean program are verified by
  `compiled_infinite_loop_time_budget_exhausted_via_host_monotonic_clock` in
  [host_run_lean.rs](../../../crates/krino-build/tests/host_run_lean.rs).

## Running tests

Portable tests (5-row program/compile isolation table, banned check-phrase
assertions, compile-fail type isolation doctests, all 9 `ExitReason` variants
including exit-0 stderr counterexamples, `RunAdmissionPolicy` matrix,
environment whitelist, 5 panic prefixes, `PanicCount.complete` EOF semantics,
and deterministic `ControllableBackend` races):

```sh
cargo test --manifest-path crates/Cargo.toml --locked -p krino-build --test run_and_labels
```

Linux host runner tests that do not require a Lean toolchain (admission
refusal, absolute-path validation, execute-bit pre-check and post-prepare
unlink, early/double `finalize_run_record`, `submit_prepared_run` cleanup,
sideband report opt-out, pre-record failure settlement, and elaboration
artifact hardening):

```sh
cargo test --manifest-path crates/Cargo.toml --locked -p krino-build --test host_run_lean
```

Pinned-toolchain Linux integration tests (`KRINO_LEAN_TOOLCHAIN_DIR` set to an
unpacked pinned Lean 4.37.1 directory):

```sh
KRINO_LEAN_TOOLCHAIN_DIR=/path/to/lean-4.37.1 \
  cargo test --manifest-path crates/Cargo.toml --locked -p krino-build \
    --test host_run_lean -- --ignored --nocapture
```
