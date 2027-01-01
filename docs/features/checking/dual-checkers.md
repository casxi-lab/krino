# Dual Proof Checkers and Synthesis

krino will validate exported Lean proofs with two independent, pinned checkers:
`con-ron` (Rust) and `leanchecker-paranoid` (the official Lean kernel in
`--from-export` mode, linked with a memory allocator that detects more errors).
The combined checker verdict is `Accepted` if and only if both checkers accept
the sealed proof-side export. This verdict is not the final acceptance decision:
statement-side comparison, axiom analysis, and the acceptance policy are
separate planned stages, and the host check runner (`crates/krino-check-runner`)
is planned.

This document specifies the pinned binary contract, exact command-line
invocations, exit-code classification rules, the exhaustive 5x4 six-state
synthesis table, serial execution and budget rules, and the host trust
boundary.

## Implementation Status

- Implemented in `crates/krino-check/src/checker.rs`: pinned checker commit
  and SHA-256 constants (synchronized with `toolchain/lean.toml` by
  `xtask/src/pins.rs`), frozen CLI argument builders, pure exit-code
  classification (`classify_con_ron`, `classify_leanchecker_paranoid`),
  exhaustive 5x4 six-state synthesis (`synthesize`), and no-follow streaming
  binary verification and private staging (`verify_checker_binary`,
  `stage_verified_checker_binary`). `crates/krino-check` forbids `unsafe`
  code, spawns no processes, and does not depend on `krino-job`.
- Planned in `crates/krino-check-runner`: check-role subprocess orchestration
  through `krino-job`, serial two-checker execution over `CheckedHandoff`,
  post-check reverification, worker result protocol, and end-to-end frozen
  sample execution in CI.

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

The verification and staging helpers below are implemented in
`crates/krino-check/src/checker.rs`; pre-launch orchestration in the host
check runner (`crates/krino-check-runner`) is planned.

Before launching a checker, krino will verify the target binary using
`O_NOFOLLOW | O_NONBLOCK` on Unix — which refuses a symlink on the **final
path component** (not intermediate parent directories) and avoids blocking on
a writerless FIFO — rejecting final-component symlinks, directories, FIFOs or
other non-regular files, missing files, empty files, oversized files
(`> 128 MiB`), and any SHA-256 mismatch (including swapped checker binaries).

To narrow time-of-check-to-time-of-use (TOCTOU) and prevent
`leanchecker-paranoid`'s `$ORIGIN/../lib` `RUNPATH` from searching the shared
toolchain package directory, `stage_verified_checker_binary` streams and
hashes the binary in a single pass into a fresh private `0o700` directory `D`
at `D/bin/<program>`, confirms `D/lib` does not exist, and sets mode `0o500`
only after the SHA-256 matches (removing `D` on any error and attaching any
cleanup failure to the returned error). In the planned host check runner,
staging will occur outside the checker's cgroup scope so that copying the
binary does not inflate `memory.peak` or trigger low-memory OOM during
staging.

On a mutable host filesystem, pre-launch hashing and private staging reduce
risk but **cannot eliminate TOCTOU** (including symlink replacement of
intermediate parent directories or concurrent modification by another process
with the same host privileges), nor do they replace OS-level isolation;
immutable, signed read-only binary delivery belongs to the device build.

## Frozen Invocations and Sealed Input Boundary

Both checkers will run strictly on the sealed proof-side export from
[`CheckedHandoff`](export-sealing.md) (never the statement-side export, which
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
enclosing job terminal states. Standard output and standard error will be
captured as bounded diagnostics (`64 KiB` each) and are **never** used to accept
a run. Whole-run cancellation does not enter classification or synthesis.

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

## Serial Execution and Measured Default Budgets

This section specifies the planned execution policy and default budgets for
the upcoming host check runner (`crates/krino-check-runner`), based on
empirical measurements against the pinned toolchain.

In the planned runner, checkers will run serially by default (`con-ron` first,
then `leanchecker-paranoid`), and regardless of the first checker's outcome,
the second checker will still run (unless the entire check is cancelled).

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

Because Linux cgroup `memory.peak` may exclude already-cached clean file pages
that appear in process RSS (illustrated by `21.1 MiB` cgroup peak vs.
`31.9 MiB` RSS for `leanchecker-paranoid`), cgroup `memory.peak` will be
recorded as a cgroup-local diagnostic lower bound rather than a direct
estimate of standalone device RSS requirements.

Planned named default per-checker budgets (to be enforced via `krino-job`
cgroup v2 `MemoryMax` and injected `JobClock` deadlines in
`crates/krino-check-runner`):

| Checker | Default Parallelism | Time Limit | Memory Soft / Hard | Stdout / Stderr Cap |
| --- | --- | --- | --- | --- |
| `con-ron` | `--jobs=1` (configurable `>= 1`) | `30 s` | `384 MiB` / `512 MiB` | `64 KiB` / `64 KiB` |
| `leanchecker-paranoid` | `LEAN_NUM_THREADS=1` | `30 s` | `192 MiB` / `256 MiB` | `64 KiB` / `64 KiB` |
