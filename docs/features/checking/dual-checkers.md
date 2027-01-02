# Dual Proof Checkers and Synthesis

krino validates exported Lean proofs with two independent, pinned checkers:
`con-ron` (Rust) and `leanchecker-paranoid` (the official Lean kernel in
`--from-export` mode, linked with a memory allocator that detects more errors).
The combined checker verdict is `Accepted` if and only if both checkers accept
the sealed proof-side export and post-check handoff reverification succeeds.
This verdict is not the final acceptance decision: proof-side axiom analysis
and statement-side comparison are separate stages implemented in `krino-check`
(see [Proof analysis and statement comparison](analysis-comparison.md)), and
acceptance policy resolution and the exhaustive verdict combination table are
implemented in `krino-check` (see
[Acceptance policy, check records, and staleness](policy-record-staleness.md)),
while check-record serialization, staleness evaluation, and the host trusted-base
declaration remain planned.

This document specifies the pinned binary contract, exact command-line
invocations, exit-code classification rules, the exhaustive 5x4 six-state
synthesis table, host runner and worker protocol, serial execution and budget
rules, and the host trust boundary.

## Implementation Status

- Implemented in `crates/krino-check/src/checker.rs`: pinned checker commit
  and SHA-256 constants (synchronized with `toolchain/lean.toml` by
  `xtask/src/pins.rs`), frozen CLI argument builders, pure exit-code
  classification (`classify_con_ron`, `classify_leanchecker_paranoid`),
  exhaustive 5x4 six-state synthesis (`synthesize`), and no-follow streaming
  binary verification and private staging (`verify_checker_binary`,
  `stage_verified_checker_binary`). `crates/krino-check` forbids `unsafe`
  code, spawns no processes, and does not depend on `krino-job`.
- Implemented in `crates/krino-check-runner` (including the
  `krino-check-worker` binary): `#![forbid(unsafe_code)]`, zero `libc` and
  zero new external dependencies, `WorkerRole::Check` host orchestration
  through `krino-job`, outside-cgroup staging plus pre-exec second digest
  verification, bounded EOF stream draining, atomic JSON worker result
  protocol with runner-side reclassification cross-checking, serial composite
  parent orchestration with post-check reverification and commit-gate
  verification, named default host budgets, and a single-checker API over
  `CheckedHandoff`.
- Implemented in `crates/krino-check-runner/tests/pinned_corpus_e2e.rs`:
  end-to-end frozen-sample runs against the real pinned `con-ron` and
  `leanchecker-paranoid` binaries, executed automatically by the `lean` step
  of `cargo xtask check` on 64-bit Arm Linux under
  `CgroupPolicy::RequireSystemdUserScope`. The suite covers 14 frozen cases:
  7 accepted core theorems, 3 declined cases (`native_decide`, custom axiom,
  and `sorry`), 2 rejected cases (a bad proof term and a tampered `Quot.mk`
  quotient post-check), and 2 cgroup v2 memory-OOM cases.
- Implemented in `crates/krino-check/src/analyze.rs`,
  `crates/krino-check/src/canon.rs`, `crates/krino-check/src/compare.rs`, and
  `crates/krino-check/src/render.rs`: proof-side axiom, `sorryAx`, `_native`,
  legacy-native, and standard-axiom canonical digest analysis, statement-side
  comparison, and minimal proposition and safe-name rendering; see
  [Proof analysis and statement comparison](analysis-comparison.md).
- Implemented in `crates/krino-check/src/policy.rs`,
  `crates/krino-check/src/facts.rs`, and `crates/krino-check/src/verdict.rs`:
  pure-data acceptance policies, three-layer meet resolution, cross-process
  analysis facts, and the exhaustive nine-level verdict combination table; see
  [Acceptance policy, check records, and staleness](policy-record-staleness.md).
- Planned: check-record serialization, staleness evaluation, host trusted-base
  declaration, and isolated analysis-worker execution.

## Pinned Binaries and Dynamic Libraries

The single source of truth for the pinned checker commit and binary digests is
[`toolchain/lean.toml`](../../../toolchain/lean.toml). `crates/krino-check/src/checker.rs`
holds matching compile-time constants (`CON_RON_COMMIT`, `CON_RON_SHA256`,
`LEANCHECKER_PARANOID_SHA256`), and the `pins` step of `cargo xtask check`
refuses any drift between `toolchain/lean.toml` and `checker.rs`.

| Checker | Upstream Revision | Size (bytes) | Pinned SHA-256 (`linux_aarch64`) |
| --- | --- | --- | --- |
| `con-ron` | `45af676e734c2abdf6d3178f86bdf945b701b963` | 3,605,744 | `69e114ab61e2085b65f09e7704d06bdcaf6c1ca05cde6d22923887c58ce323f4` |
| `leanchecker-paranoid` | `6be762c4573d467cf3159beda61a8e74cc269a36` | 15,763,216 | `267684d6121f86c178b2382e59c935c7c0f8112c930e2be68929ca9487b34fac` |

Dynamic library dependencies recorded on the hosted `ubuntu-24.04-arm` runner
(`ldd` and `readelf -d`):

- **`con-ron`**: `DT_NEEDED` lists `libgcc_s.so.1`, `libpthread.so.0`,
  `libm.so.6`, `libdl.so.2`, and `libc.so.6`; `ldd` additionally shows
  `linux-vdso.so.1` and `/lib/ld-linux-aarch64.so.1`. The ELF binary has
  `BIND_NOW`, `PIE`, and no `RUNPATH`/`RPATH`; `con-ron --help` reports
  `mimalloc` as its global allocator.
- **`leanchecker-paranoid`**: `DT_NEEDED` lists `libc.so.6`,
  `ld-linux-aarch64.so.1`, `libpthread.so.0`, `libdl.so.2`, `librt.so.1`, and
  `libm.so.6`; `ldd` additionally shows `linux-vdso.so.1`. It does not link
  `libleanshared.so`, but its ELF dynamic section carries `PIE` and
  `DT_RUNPATH: [$ORIGIN/../lib:$ORIGIN/../lib/lean]`.

### Host Binary Verification and TOCTOU Boundary

The verification and staging helpers live in
`crates/krino-check/src/checker.rs`, and pre-launch plus pre-exec orchestration
lives in `crates/krino-check-runner`.

Before launching a checker, krino verifies the target binary using
`O_NOFOLLOW | O_NONBLOCK` on Unix — which refuses a symlink on the **final
path component** (not intermediate parent directories) and avoids blocking on
a writerless FIFO — rejecting final-component symlinks, directories, FIFOs or
other non-regular files, missing files, empty files, oversized files
(`> 128 MiB`), and any SHA-256 mismatch (including swapped checker binaries).

To narrow time-of-check-to-time-of-use (TOCTOU) and prevent
`leanchecker-paranoid`'s `$ORIGIN/../lib` `RUNPATH` from searching the shared
toolchain package directory, `krino-check-runner` stages the binary outside
the checker's cgroup scope via `stage_verified_checker_binary` (streaming and
hashing in a single pass into a fresh private `0o700` directory `D` at
`D/bin/<program>`, confirming `D/lib` is absent, and setting mode `0o500` only
after the SHA-256 matches, while removing `D` on error and preserving any
cleanup failure). Staging outside the checker's cgroup prevents copying the
binary from inflating `memory.peak` or triggering low-memory OOM during
staging. Immediately before `Command::spawn`, `krino-check-worker` performs a
second digest check (`verify_binary_digest`) on the staged copy; any mismatch,
swap, symlink, or FIFO aborts with zero checker launches and records an
explicit pre-exec verification error.

On a mutable host filesystem, two-stage hashing and private staging reduce
risk but **cannot eliminate TOCTOU** (including symlink replacement of
intermediate parent directories or concurrent modification by another process
with the same host privileges), nor do they replace OS-level isolation;
immutable, signed read-only binary delivery belongs to the device build.

## Frozen Invocations and Sealed Input Boundary

Both dual-checker (`run_dual_check`) and single-checker (`run_single_checker`)
entry points accept `&CheckedHandoff` only (never raw proof paths) and run
strictly on `handoff.proof_path()` (never the statement-side export, which
contains `sorryAx`). Measurements on the pinned toolchain show that both
`con-ron` and `leanchecker-paranoid --from-export` exit `0` on empty files and
header-only exports, and `leanchecker-paranoid` additionally exits `0` on
missing-header, invalid-UTF-8, and lone-surrogate inputs while blocking
indefinitely on a writerless FIFO. Requiring `CheckedHandoff` blocks all of
these before either checker starts.

| Checker | Frozen Argument Vector | Prohibited Flags |
| --- | --- | --- |
| `con-ron` | `["--verified", "--jobs=<N>", "--", <abs_proof_path>]` (`N >= 1`, default `1`) | `--trusted`, `--olean`, `--compare`, `--help` |
| `leanchecker-paranoid` | `["--from-export", <abs_proof_path>]` (must be an absolute path, hence never starts with `-`) | Any unapproved option (upstream `args.partition` silently ignores unknown `-`-prefixed flags and does not support `--`) |

`con_ron_args` and `leanchecker_paranoid_args` in `crates/krino-check/src/checker.rs`
construct these vectors and reject `jobs == 0`, empty paths, NUL bytes, and
non-absolute paths (preventing working-directory changes from redirecting the
target file and preventing `-`-prefixed paths from being misparsed as flags by
`leanchecker-paranoid`).

## Exit-Code Classification

Per-checker verdicts are determined strictly from process exit codes and
enclosing job terminal states. Standard output and standard error are captured
as bounded diagnostics (`64 KiB` each) and are **never** used to accept a run.
Whole-run cancellation does not enter classification or synthesis.

### `con-ron` (`ConRonOutcome`)

| Termination / Exit Code | Classification | Notes |
| --- | --- | --- |
| Exit `0` (normal) | `Accepted` | Follows exit code regardless of stdout/stderr text (including benign stderr hoisting notes or diagnostic text), **except** the zero-declaration rejection defense below |
| Exit `0` with stdout line `con-ron: accepted 0 declarations...` | `Error` | Rejection-only defense-in-depth against empty exports; stdout is never required or used to accept |
| Exit `1` | `Rejected` | Invalid declaration, quotient mismatch, invalid UTF-8, or lone surrogate |
| Exit `2` | `Declined` | Upstream maps both `CheckError::NotImplemented` (custom axioms, `native_decide` `_native` axioms, `sorryAx`, `isUnsafe`, standard/trust axiom shape mismatch) and `CheckError::Native` (handle-table / width limits) to exit `2`. krino classifies exit `2` strictly as `Declined` without sub-classifying from diagnostic text and does not emit a relative-acceptance status here |
| Exit `3` or other non-zero exit code | `Error` | Bad usage, malformed input, internal failure, or resource-related startup failure (for example, thread creation `os error 11` under `RLIMIT_AS`); `Error` does not imply the cause is unrelated to resources |
| Terminated by signal (non-resource) | `Error` | Signal termination without a resource-exhausted job terminal state |
| Job `ResourceExhausted` | `ResourceExhausted` | Time limit or cgroup v2 OOM kill |
| Pre-launch refusal / worker or protocol error | `Error` | Binary verification failure, worker failure, or invalid/contradictory result file |

### `leanchecker-paranoid` (`ParanoidOutcome`)

`classify_leanchecker_paranoid` takes only `CheckerProcessStatus` and never
inspects stdout or stderr. In particular, when a tampered quotient export
passes kernel replay and fails the quotient post-check (`LeanChecker.lean`),
`leanchecker-paranoid` prints `Lean default kernel accepts the solution` on
stdout before printing `Quotient post-check rejects the solution: ...` and
exiting `1`; exit code `1` governs and produces `NotAccepted`.

| Termination / Exit Code | Classification | Notes |
| --- | --- | --- |
| Exit `0` | `Accepted` | Follows exit code regardless of stdout/stderr text |
| Exit `1` | `NotAccepted` | Upstream uses exit `1` for kernel rejection, quotient post-check failure, parse errors, missing files, and uncaught exceptions alike; krino therefore records `NotAccepted` rather than claiming a confirmed kernel rejection |
| Other non-zero exit code | `Error` | Unexpected exit code |
| Terminated by signal (non-resource) | `Error` | Signal termination without a resource-exhausted job terminal state |
| Job `ResourceExhausted` | `ResourceExhausted` | Time limit or cgroup v2 OOM kill |
| Pre-launch refusal / worker or protocol error | `Error` | Binary verification failure, worker failure, or invalid/contradictory result file |

## Exhaustive 5x4 Six-State Synthesis Table

`synthesize(con_ron, leanchecker_paranoid)` maps every `(ConRonOutcome, ParanoidOutcome)`
pair via an exhaustive 20-arm match (no wildcard branches) to one unique
`CombinedVerdict` plus `checker_disagreement` and
`retryable_with_larger_budget`.

Priority order (also reflected in `CombinedVerdict`'s derived `Ord`, where
higher-priority verdicts sort first — combine with `min`, never `max`):
`Rejected > NotAccepted > Error > ResourceExhausted > Declined > Accepted`.

| `con-ron` \ `leanchecker-paranoid` | `Accepted` (`0`) | `NotAccepted` (`1`) | `ResourceExhausted` | `Error` |
| --- | --- | --- | --- | --- |
| **`Accepted` (`0`)** | **`Accepted`** | **`NotAccepted`** (`disagreement`) | **`ResourceExhausted`** (`retryable`) | **`Error`** |
| **`Rejected` (`1`)** | **`Rejected`** (`disagreement`) | **`Rejected`** | **`Rejected`** | **`Rejected`** |
| **`Declined` (`2`)** | **`Declined`** | **`NotAccepted`** | **`ResourceExhausted`** (`retryable`) | **`Error`** |
| **`ResourceExhausted`** | **`ResourceExhausted`** (`retryable`) | **`NotAccepted`** | **`ResourceExhausted`** (`retryable`) | **`Error`** |
| **`Error`** | **`Error`** | **`NotAccepted`** | **`Error`** | **`Error`** |

Invariants enforced by `synthesize` and its hardcoded 20-cell unit test:

- **No single-checker acceptance.** `CombinedVerdict::Accepted` holds only for
  `(Accepted, Accepted)` (1 of 20 cells). Every other cell is not accepted.
- **Confirmed rejection vs. unaccepted official kernel.** The 4 cells where
  `con-ron` is `Rejected` yield `CombinedVerdict::Rejected`. The remaining 4
  cells where `leanchecker-paranoid` is `NotAccepted` yield
  `CombinedVerdict::NotAccepted` so an uncaught official-kernel exception is
  not overstated as a kernel proof rejection.
- **Checker disagreement (`checker_disagreement == true`).** Set on exactly 2
  cells: `(Accepted, NotAccepted)` and `(Rejected, Accepted)`. The
  `(Accepted, NotAccepted)` cell requires human inspection because
  `leanchecker-paranoid` exit `1` can also come from an internal error rather
  than a soundness bug. `(Declined, Accepted)` is expected behavior for
  non-standard axioms, `native_decide`, and `sorryAx` and is **not** flagged
  as a disagreement; both per-checker outcomes remain on `SynthesisResult`.
- **Retryable under larger budget (`retryable_with_larger_budget == true`).**
  Set if and only if the combined verdict is `CombinedVerdict::ResourceExhausted`
  (the 4 cells where budget exhaustion is not masked by a higher-priority
  verdict; callers can inspect `con_ron()` and `leanchecker_paranoid()` when a
  higher-priority verdict masks one checker's exhaustion). Retrying is strictly
  a caller-initiated full rerun of both checkers under a larger budget (no
  automatic retry and no reuse of a single checker's prior result). Because
  `con-ron` exit `3` can also result from resource exhaustion (such as thread
  spawn failure), `Error` does not preclude a caller from retrying a full run
  with a larger budget.

## Host Runner, Worker Protocol, and Operational Boundaries

`crates/krino-check-runner` orchestrates `con-ron` and `leanchecker-paranoid`
through `krino-job`'s `WorkerRole::Check` jobs using the dedicated
`krino-check-worker` binary:

- **Clean launch and shared process group.** Each check job launches in a
  fresh empty `0o700` working directory (no `.olean` entries, no symlinks)
  with `parse_sideband_report = true`, `forward_budget_args = false`, and
  `require_structured_report = true`. Inside `krino-check-worker`, the checker
  child is spawned with `env_clear()` (forwarding only `TMPDIR` when set and
  `LEAN_NUM_THREADS=1` exclusively for `leanchecker-paranoid`) and stays in
  the worker's process group and session (no `setsid` or `setpgid`), so
  fallback-mode process-group teardown and cgroup `cgroup.kill` terminate both
  worker and checker together. Transient `ETXTBSY` on `Command::spawn` is
  retried a bounded number of times (`MAX_ETXTBSY_RETRIES`) strictly inside
  `krino-check-worker`; exhausted retries fail cleanly as `Error`.
- **Bounded EOF draining and atomic worker result protocol.** Two reader
  threads capture up to `64 KiB` of stdout and `64 KiB` of stderr each and
  continue draining and discarding until EOF (setting truncation flags) so a
  verbose checker never deadlocks on a full pipe. The worker classifies the
  raw termination status exclusively via
  `krino_check::checker::{classify_con_ron, classify_leanchecker_paranoid}`,
  writes a bounded `krino.check-worker-result/0` JSON file (`<= 192 KiB`)
  atomically via `OpenOptions::create_new(true)` on `<result>.tmp` plus
  `sync_all()` and `rename`, and then writes
  `final check_accepted digest=<proof_sha256>` (exit `0`) only when classified
  as `Accepted`, or `final check_rejected digest=<proof_sha256>` (exit `1`)
  otherwise. If `con-ron` exits `0` with `stdout_truncated == true`, the
  truncated suffix could hide `con-ron: accepted 0 declarations`, so both the
  worker (emits `check_rejected`, exits `1`) and the runner's reclassifier
  treat that run fail-closed as `ConRonOutcome::Error`.
- **Job-layer status is not a checking verdict.** At the `krino-job` layer,
  `SemanticError::CheckerRejected` covers all non-accepted worker exits
  (`Rejected`, `NotAccepted`, `Declined`, `Error`, pre-exec refusal, and spawn
  failure), and a standalone fallback leaf's `Completed(Succeeded(Standard))`
  does not represent dual acceptance. The checking verdict comes solely from
  `krino-check-runner`'s result after reading the bounded regular result file,
  re-invoking `krino-check`'s classifiers, and cross-checking against the job
  terminal state and sideband report. Any missing, oversized, symlinked,
  malformed, mismatched, or contradictory result file degrades that side to
  `Error`; `TerminalState::ResourceExhausted` maps to `ResourceExhausted` even
  when the worker was OOM-killed before writing a result file (preserving
  diagnostics if a valid result file exists), and intentionally leaves
  `CheckerRunRecord.exit_code` and `CheckerRunRecord.signal` as `None` (inspect
  `host_record.termination_signal` for any host-observed worker signal);
  `TerminalState::Cancelled` ends the whole run as `CheckRunOutcome::Cancelled`
  without entering synthesis.
- **Serial composite-parent orchestration and post-check reverification.**
  `run_dual_check` submits a composite checking parent `P` (expecting 2
  children, no parent wall-time ceiling so per-checker budgets govern) and runs
  `con-ron` as child 1. If `con-ron` is validated as `Accepted`,
  `leanchecker-paranoid` runs as child 2 of `P`. If `con-ron` is not accepted
  — including when child 1 returned `Completed(Succeeded)` at the job layer
  with a missing, malformed, or contradictory result file, in which case `P` is
  cancelled with `CancelReason::SessionClosed` first — `leanchecker-paranoid`
  still runs serially as a standalone `WorkerRole::Check` leaf (unless
  whole-run cancellation was requested). After both checkers finish,
  `handoff.reverify_after_check()` runs before synthesis and before
  `commit_gate(P)`: tampering returns `CheckRunOutcome::Invalidated` with zero
  committed conclusions, and `commit_gate(P)` is called and verified
  (`EventOutcome::Applied`, committed terminal state, exact single entry in
  `committed_conclusions()`) strictly when `synthesis.is_accepted()` holds.
  If `commit_gate(P)` fails to apply, synthesis degrades fail-closed to
  `Error` (recording the gate-failure reason in `con_ron.diagnostic_notes`,
  even when `con_ron.exit_code` is `Some(0)`). Whenever the runner converges an
  uncommitted composite parent `P` (for example, pre-submission failure of
  child 1 or child 2, bad child 1 or child 2 result file, between-checker or
  post-child-2 cancellation, dispatch/submission error, post-check
  reverification failure, or commit-gate failure), it cancels `P` with
  `CancelReason::SessionClosed` as a fixed placeholder reason: that placeholder
  does **not** mean the caller's session was closed, and callers must read the
  actual cause from the `CheckRunOutcome` variant, `SynthesisResult`, and
  per-checker `diagnostic_notes`. Dedicating a fresh `SessionId` per checking
  run is the caller's responsibility (`run_dual_check` submits directly under
  `request.session`). In each `CheckerRunRecord`, `pinned_revision` records the
  compiled pinned upstream revision requested by the binary spec; whether the
  binary passed two-stage SHA-256 verification is reported solely by
  `verified_binary_sha256` (`Some` means both staging and pre-exec digest
  checks were confirmed; `None` means no confirmed verification result,
  including verification failure, `ResourceExhausted`, or missing/contradictory
  worker results). `CheckerRunRecord.checker_launched` is a diagnostic-only
  boolean derived from the untrusted worker's post-spawn `create_new(true)`
  launch marker (`checker.launched`); it never participates in exit-code
  classification, synthesis, or acceptance.
- **Non-cgroup fallback mode caveats.** Under non-cgroup process-group
  fallback mode, two host boundaries apply: (1) memory budgets are **not
  enforced** — `krino-job` records `MemoryEnforcement::UnenforcedNoCgroup`
  (whose formatted message includes `"host has no enforced memory budget"`),
  which callers observe on each run via
  `CheckerRunRecord.host_record.as_ref().map(|r| &r.memory_enforcement)`
  alongside `CheckerRunRecord.resource_usage.peak_memory_bytes == None`; and
  (2) concurrent subprocess activity or inherited pipe descriptors can
  occasionally cause teardown to be reported as `Unconfirmed`, turning a job
  whose checkers both accepted into `Failed(ProtocolError)` and degrading the
  run to `Error` (strictly fail-closed in the safe direction).
- **Staging parent validation (`staging_parent`).** `staging_parent` must be
  an absolute path to an existing directory whose final component (after
  normalizing trailing slashes) is a real directory; final-component symlinks
  and non-directories are rejected with `CheckRunnerError::InvalidConfig`
  before submitting any job. When `staging_parent` is `None`, the default
  fallback (`std::env::temp_dir()`) follows the same rule, so if `TMPDIR`
  resolves to a symlink the runner returns `InvalidConfig` prior to job
  submission.
- **Pinned binary specs vs. test doubles (`CheckerBinarySpec::with_digest`).**
  `CheckerBinarySpec::with_digest` is public for deterministic test doubles.
  When passed a non-pinned digest, `CheckerBinarySpec::with_digest` can still
  commit and yield `CombinedVerdict::Accepted` with `pinned_revision: None`
  and a non-pinned `verified_binary_sha256`. Production callers must construct
  binary specs via `CheckerBinarySpec::pinned` or
  `CheckerBinaries::from_toolchain_dir`, and downstream acceptance policy must
  verify that both `CheckerRunRecord` entries have `pinned_revision.is_some()`
  and `verified_binary_sha256 == Some(checker.expected_digest())`.
- **Single-checker API.** `run_single_checker` accepts `&CheckedHandoff` only,
  performs outside-cgroup staging, worker pre-exec double verification, and
  post-check `handoff.reverify_after_check()`, and returns
  `SingleCheckOutcome` carrying `SingleCheckerVerdict` without constructing
  `SynthesisResult`, committing a parent conclusion, or exposing an overall
  acceptance state.

## Serial Execution and Measured Default Budgets

`crates/krino-check-runner` runs checkers serially by default (`con-ron` first,
then `leanchecker-paranoid`), and regardless of the first checker's outcome,
the second checker still runs unless whole-run cancellation was requested.

Empirical measurements on the hosted `ubuntu-24.04-arm` runner (4 vCPU,
16 GiB RAM, Lean v4.37.1, core corpus 7 theorems and 2 multi-theorem files):

- **`con-ron` (`--jobs=1`)**: maximum wall time `0.26 s` (`259.52 ms` in a
  cgroup v2 scope), maximum cgroup `memory.peak` `69.3 MiB` (`72,712,192 B`),
  maximum `/usr/bin/time -v` RSS `73.4 MiB` (`75,208 KiB`). `--jobs=1,2,4`
  produced identical exit codes (`0`) and declaration counts across all 9
  exports (with `memory.peak` measured up to `93.8 MiB` at `--jobs=4` on the
  largest export, `file-quotient`, 4.15 MB). Under `RLIMIT_AS`,
  `con-ron --jobs=1` failed immediately with exit `3` (`os error 11`, thread
  creation failure) even at `2048 MiB`, whereas cgroup v2 `MemoryMax`
  (`MemorySwapMax=0`) succeeded cleanly without `LEAN_STACK_SIZE_KB` at `128`,
  `256`, and `512 MiB` on `file-quotient` (while the smaller merged export
  `file-numbers` was OOM-killed at `32 MiB` and passed at `64 MiB`, and
  `induction`/`total_append` was OOM-killed 3/3 at `16 MiB` and below).
- **`leanchecker-paranoid`**: maximum wall time `0.42 s` (`424.72 ms` in a
  cgroup v2 scope), maximum cgroup `memory.peak` `21.1 MiB` (`22,110,208 B`),
  maximum `/usr/bin/time -v` RSS `31.9 MiB` (`32,668 KiB`).

`peak_memory_bytes` is read from the worker's dedicated `krino-job-*.scope`
cgroup v2 `memory.peak` file when running under cgroup v2 (`None` in fallback
mode or outside a dedicated scope). When a cgroup OOM kills the entire scope,
`krino-check-worker` may be terminated before writing its result file, so
`peak_memory_bytes` may also be `None` on OOM-killed runs. Note two measurement
caveats: first, `memory.peak` covers the entire worker scope and therefore
**includes `krino-check-worker`'s own memory footprint** alongside the checker
process rather than the checker alone; second, Linux cgroup `memory.peak` may
exclude already-cached clean file pages that appear in process RSS (illustrated
by `21.1 MiB` cgroup peak vs. `31.9 MiB` RSS for `leanchecker-paranoid`), so it
must be interpreted as a cgroup-local diagnostic metric rather than a direct
standalone device RSS requirement.

Named default per-checker budgets enforced via `krino-job` cgroup v2
`MemoryMax` and injected `JobClock` deadlines in `crates/krino-check-runner`:

| Checker | Default Parallelism | Time Limit | Memory Soft / Hard | Stdout / Stderr Cap |
| --- | --- | --- | --- | --- |
| `con-ron` | `--jobs=1` (configurable `>= 1`) | `30 s` | `384 MiB` / `512 MiB` | `64 KiB` / `64 KiB` |
| `leanchecker-paranoid` | `LEAN_NUM_THREADS=1` | `30 s` | `192 MiB` / `256 MiB` | `64 KiB` / `64 KiB` |

## Verification

Run the non-toolchain test suite for `krino-check-runner` with:

```sh
cargo test --manifest-path crates/Cargo.toml -p krino-check-runner --locked
```

Run the ignored pinned-toolchain frozen-sample tests on 64-bit Arm Linux
after the release package has been unpacked under `target/lean/package` (the
`lean` step of `cargo xtask check` executes these automatically):

```sh
KRINO_LEAN_TOOLCHAIN_DIR="$PWD/target/lean/package" cargo test --manifest-path crates/Cargo.toml -p krino-check-runner --locked --lib --bins --tests -- --ignored
```
