# Job model

`krino-job` provides the pure, deterministic job state machine that governs
single jobs, session-wide cancellation, version superseding, resource-budget
races, arbitrary-depth parent-child composition, and the atomic commit gate for
proof check conclusions.

The state machine in `crates/krino-job/src/` performs no operating system,
process, thread, clock, filesystem, or I/O calls. Deadlines, grace expirations,
forced kills, kernel out-of-memory kills, cancellations, and worker reports
enter as pure input events, and the machine returns pure `Effect` values for an
outer runner to execute.

## Terminal states

Every job terminates in exactly one of four mutually exclusive, absorbing
states (`TerminalState`):

| Terminal state | Payload | Meaning |
| --- | --- | --- |
| `Completed` | `Succeeded(Standard \| CheckCommitted)`, `SemanticError(ElaborationError \| CheckerRejected \| NonZeroExit(code))`, or `NeedsExecRight` | The job ran to a typed outcome. Elaboration errors, checker rejections, non-zero user program exits, and missing workspace execution rights are typed `Completed` outcomes and never become `Failed`. |
| `Failed` | `WorkerCrash`, `ProtocolError`, `InvalidRoleDeclaration`, or `InternalError` | Strictly an infrastructure, worker, protocol, or role-declaration fault. |
| `Cancelled` | `reason` (`UserStop`, `Superseded`, `ParentCancelled`, `SessionClosed`, `WorkerCancelled`), `forced`, and optional `budget_note` | The job was cancelled or superseded by a newer source, environment, or settings version (`WorkerCancelled` marks a worker that reported cancellation without a prior coordinator cancel request). Superseded jobs do not introduce a fifth terminal state. |
| `ResourceExhausted` | `kind` (`Time`, `Memory`, `Output`) and `forced` | The job exceeded a resource budget without a prior accepted cancellation. |

## Centralized transition table

All single-job and parent-child transition rules live in one module,
[transition.rs](../../../crates/krino-job/src/transition.rs), so that future
alignment with krepi's job service contract updates a single table.

Key single-job and race rules:

- **Queued cancellation or superseding.** Accepting `Cancel` or `Supersede`
  while `Queued` immediately transitions the job to `Terminal(Cancelled)`
  (`CancelAck::Cancelled`) and emits `Effect::StopWorker`. Any subsequent
  `Started` or `Finished` report returns `EventOutcome::Drop` and increments
  `late_dropped`.
- **Running cancellation or superseding.** Accepting `Cancel` or `Supersede`
  while `Running` moves the job to `Stopping(Cancel)` (`CancelAck::Requested`)
  and emits both `Effect::RequestCooperativeStop` and
  `Effect::StartGracePeriod { job, trigger: GraceTrigger::Cancel }`. A
  duplicate cancel returns `CancelAck::AlreadyRequested`. Any subsequent
  `Finished` report (`CompletedOk`, `SemanticError`, `NeedsExecRight`,
  `Cancelled`, `BudgetStop`, or `Failed`) yields `Terminal(Cancelled)` and
  discards worker output.
- **Budget exceeded and cancellation races.**
  - `Running` + `BudgetExceeded(kind)` enters `Stopping(Budget(kind))`, emits
    `Effect::RequestCooperativeStop` and
    `Effect::StartGracePeriod { job, trigger: GraceTrigger::Budget(kind) }`,
    and does not become `Cancelled`.
  - If `Cancel(UserStop)` or `Supersede` arrives while in `Stopping(Budget(kind))`,
    the stop cause upgrades to `Stopping(Cancel)` while retaining
    `budget_note: Some(kind)` and keeping the existing grace state (emitting
    `Effect::RequestCooperativeStop` without starting a duplicate grace timer).
    A subsequent `ForcedKill` yields
    `Cancelled { reason, forced: true, budget_note: Some(kind) }`.
  - If `Finished(CompletedOk)` arrives in `Stopping(Budget(kind))` without a
    prior cancellation, the over-budget output is discarded and the job ends in
    `ResourceExhausted { kind, forced: false }`.
  - If `GraceExpired` and `ForcedKill` arrive in `Stopping(Budget(kind))`
    without a prior cancellation, the job ends in
    `ResourceExhausted { kind, forced: true }`.
  - If `BudgetExceeded(kind)` arrives while already in `Stopping(Cancel)`, the
    job stays in `Stopping(Cancel)` without starting a duplicate grace timer
    and retains the first observed budget dimension
    (`budget_note.or(Some(kind))`).
- **Kernel out-of-memory kills.**
  - `Queued | Running` + `KernelOomKilled` yields
    `ResourceExhausted { kind: Memory, forced: true }` and never `Failed`.
  - `Stopping(Budget(kind))` + `KernelOomKilled` yields
    `ResourceExhausted { kind, forced: true }`, retaining the first-accepted
    budget dimension `kind`.
  - `Stopping(Cancel { reason, budget_note })` + `KernelOomKilled` yields
    `Cancelled { reason, forced: true, budget_note: budget_note.or(Some(BudgetKind::Memory)) }`,
    retaining the first observed budget dimension.
- **Multi-stage single-job protocol.** A single job submitted with `stages > 1`
  expects sequential 1-based `StageDone { stage, outcome }` events from `1`
  through `stages` before `Finished(CompletedOk)`. Any out-of-order, duplicate,
  or overflow `StageDone` immediately transitions the job to
  `Terminal(Failed(ProtocolError))` and emits `Effect::ForceKill(job)` directly
  from `JobMachine`; `JobLayer` keeps an idempotent guard so unauthorized
  `StageDone(NeedsExecRight)` also triggers a single `JobBackend::force_kill`
  without double-killing invalid `StageDone` transitions (and any subsequent
  `ForcedKill` event is dropped and counted in `late_dropped`). On
  `Finished(CompletedOk)`, missing stages yield
  `Terminal(Failed(ProtocolError))` before any non-succeeded stage outcome is
  surfaced; otherwise any prior non-succeeded stage outcome (`SemanticError` or
  `NeedsExecRight`) is preserved across `Finished(CompletedOk)`,
  `Finished(SemanticError)`, and `Finished(NeedsExecRight)`, while early
  `Finished(SemanticError)` or `Finished(NeedsExecRight)` does not require
  remaining stages.
- **Execution-right short-circuit.** Both pre-start static rejection (directly
  from `Queued`) and dynamic discovery (from `Running`) produce
  `Completed(NeedsExecRight)` unless cancellation or resource-budget exhaustion
  was accepted first.
- **Absorbing terminal state and single delivery.** Once in `Terminal`, every
  further event returns `EventOutcome::Drop` with no effects and increments
  `late_dropped`. A cancel request on a terminal job returns
  `CancelAck::AlreadyTerminal`. `take_terminal` returns the terminal payload at
  most once (`Option<TerminalState>`).
- **Session cancellation.** `cancel_session(session)` cancels only non-terminal
  jobs in that session (`Queued` and `AwaitingCommitGate` transition
  immediately to `Terminal(Cancelled(SessionClosed))` and are counted in
  `queued`; `Running`, `Stopping(Budget)`, and `Stopping(ChildHalted)` move to
  `Stopping(Cancel(SessionClosed))` and are counted in `requested`; jobs
  already in `Stopping(Cancel)` or `Terminal` and jobs in other sessions are
  unchanged).

### Phase × Event summary

`ForcedKill` is accepted in any single-job `Stopping` phase (outer runners normally
deliver it only after receiving `Effect::ForceKill`); unexpected external
termination of a `Running` worker enters as `Finished(Failed(WorkerCrash))` or
`KernelOomKilled`. `LateMessage` always returns `EventOutcome::Drop`
(incrementing `late_dropped` only in `Terminal`).

| Phase | `Started` | `StageDone` | `BudgetExceeded(k)` | `GraceExpired` | `ForcedKill` | `KernelOomKilled` | `Finished(r)` | `Cancel(reason)` | `CommitGate` |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Single `Queued` | `Running` | `Drop` | `Terminal(ResourceExhausted(k, false))` | `Drop` | `Drop` | `Terminal(ResourceExhausted(Memory, true))` | `Terminal(report)` | `Terminal(Cancelled)` (`Cancelled`) | `Drop` |
| Single `Running` | `Drop` | Sequential `1..=N` stays `Running`; violation -> `Failed(ProtocolError)` | `Stopping(Budget(k))` + `StartGracePeriod(Budget(k))` | `Drop` | `Drop` | `Terminal(ResourceExhausted(Memory, true))` | `Terminal(report)` | `Stopping(Cancel)` + `StartGracePeriod(Cancel)` (`Requested`) | `Drop` |
| Single `Stopping(Cancel)` | `Drop` | `Drop` | Keeps `Stopping(Cancel)`, `budget_note.or(Some(k))` | `grace_expired = true` + `ForceKill` (once) | `Terminal(Cancelled(forced=true))` | `Terminal(Cancelled(forced=true, note.or(Memory)))` | `Terminal(Cancelled(forced=false, note.or(k) if BudgetStop(k)))` | `AlreadyRequested` | `Drop` |
| Single `Stopping(Budget(k))` | `Drop` | `Drop` | `Drop` (preserves first `k`) | `grace_expired = true` + `ForceKill` (once) | `Terminal(ResourceExhausted(k, true))` | `Terminal(ResourceExhausted(k, true))` | `Terminal(ResourceExhausted(k, false))` | Upgrades to `Stopping(Cancel, Some(k))` (`Requested`) | `Drop` |
| Composite `Queued` / `Running` | `Queued -> Running`; else `Drop` | `Drop` | Empty children -> `ResourceExhausted(k)`; else `Stopping(Budget(k))` + `CancelChild` + `StartGracePeriod(Budget(k))` | `Drop` | `Drop` | `Drop` | `Drop` | Empty -> `Cancelled`; else `Stopping(Cancel)` + `CancelChild` + `StartGracePeriod(Cancel)` | `Drop` |
| Composite `Stopping(Budget \| Cancel \| ChildHalted)` | `Drop` | `Drop` | `Cancel`: updates `budget_note`; `ChildHalted` / `Budget`: `Drop` (preserves cause) | `grace_expired = true` + `ForceKillChild` (once) | `Drop` | `Drop` | `Drop` | `Cancel`: `AlreadyRequested`; `Budget` / `ChildHalted`: upgrades to `Stopping(Cancel)` | `Drop` |
| Composite `AwaitingCommitGate` | `Drop` | `Drop` | `Terminal(ResourceExhausted(k))` | `Drop` | `Drop` | `Drop` | `Drop` | `Terminal(Cancelled)` (`Cancelled`) | `Terminal(CheckCommitted)` + `SubmitCheckConclusion` |
| Any `Terminal` | `Drop` (`late_dropped += 1`) | `Drop` (`late_dropped += 1`) | `Drop` (`late_dropped += 1`) | `Drop` (`late_dropped += 1`) | `Drop` (`late_dropped += 1`) | `Drop` (`late_dropped += 1`) | `Drop` (`late_dropped += 1`) | `AlreadyTerminal` | `Drop` (`late_dropped += 1`) |

## Parent-child composition

Composite parents coordinate arbitrary-depth trees of child jobs (verified
exhaustively up to depth 2 and explicitly on depth-3 chains). Entering
`Stopping(ChildHalted)` emits `Effect::CancelChild` for every active sibling
(each cancelled sibling starts its own grace window) without starting a
parent-level grace timer, while the parent still escalates `ForceKillChild` if
a caller delivers `GraceExpired`. When a parent in `Stopping(Budget)`,
`Stopping(Cancel)`, or `Stopping(ChildHalted)` receives `GraceExpired`, it
emits `Effect::ForceKillChild` for every non-terminal child;
`dispatch_tree_effects` escalates those effects recursively down composite
subtrees to leaf `Effect::ForceKill` effects. A parent in
`Stopping(ChildHalted)` preserves its first halting child cause and drops
parent-level `BudgetExceeded`.

Every cell of the composition table specifies a unique parent terminal state:

| Parent state or trigger | Child outcomes (once every created child is terminal) | Parent terminal state | Check conclusion submitted |
| --- | --- | --- | --- |
| Parent accepted `Cancel(reason)` before becoming terminal (while `Queued`, `Running`, `Stopping(ChildHalted)`, `Stopping(Budget)`, or `AwaitingCommitGate`) | Any; parent emits `Effect::CancelChild` with `ParentCancelled` for every non-terminal child and waits until all created children terminate | `Cancelled { reason, forced, budget_note }` (`forced` is `true` if any child required forced termination) | No (`0`) |
| No parent cancel; parent accepted its own `BudgetExceeded(kind)` before becoming terminal (while `Queued`, `Running`, or `AwaitingCommitGate`) | Any; parent emits `Effect::CancelChild` and `StartGracePeriod(Budget(kind))` for active children (escalating via `GraceExpired -> ForceKillChild`) and waits until all created children terminate | `ResourceExhausted { kind, forced }` (`forced` is `true` if any child required forced termination) | No (`0`) |
| No parent cancel and no prior parent `BudgetExceeded`; checking parent (`has_commit_gate = true`) | Every expected child reached `Completed(Succeeded)` and `commit_gate` ran before any cancel or parent budget exhaustion | `Completed(Succeeded(CheckCommitted))` | Yes (`1`, atomically inside `commit_gate`) |
| No parent cancel and no prior parent `BudgetExceeded`; non-checking parent (`has_commit_gate = false`) | Every expected child reached `Completed(Succeeded)` | `Completed(Succeeded(Standard))` | No (`0`) |
| No parent cancel and no prior parent `BudgetExceeded` | First halting child outcome is `Completed(SemanticError(err))`; subsequent stages halt, active siblings are cancelled and drained, and later child terminals during drain do not overwrite the cause | `Completed(SemanticError(err))` | No (`0`) |
| No parent cancel and no prior parent `BudgetExceeded` | First halting child outcome is `Completed(NeedsExecRight)`; subsequent stages halt, active siblings are cancelled and drained, and later child terminals during drain do not overwrite the cause | `Completed(NeedsExecRight)` | No (`0`) |
| No parent cancel and no prior parent `BudgetExceeded` | First halting child outcome is `Failed(reason)`; subsequent stages halt, active siblings are cancelled and drained, and later child terminals during drain do not overwrite the cause | `Failed(reason)` | No (`0`) |
| No parent cancel and no prior parent `BudgetExceeded` | First halting child outcome is `ResourceExhausted(detail)`; subsequent stages halt, active siblings are cancelled and drained, and later child terminals during drain do not overwrite the cause (including `BudgetKind`) | `ResourceExhausted(detail)` | No (`0`) |
| No parent cancel and no prior parent `BudgetExceeded` | First halting child outcome is `Cancelled(detail)`; subsequent stages halt, active siblings are cancelled and drained, and later child terminals during drain do not overwrite the cause | `Cancelled(detail)` | No (`0`) |

### Atomic check-conclusion commit gate

A checking parent coordinates three sequential stages (`Elaborate`, `Export`,
`Check`) via `CheckPipeline` (enforcing that each stage spawns only after the
prior stage terminated with `Completed(Succeeded)`) and enters
`AwaitingCommitGate` only when all three stages reach `Completed(Succeeded)`
without cancellation, parent budget exhaustion, or halt. Calling `commit_gate`
while in `AwaitingCommitGate` atomically transitions the parent to
`Terminal(Completed(Succeeded(CheckCommitted)))` and emits
`Effect::SubmitCheckConclusion` once. If `Cancel` or parent `BudgetExceeded` is
accepted between the last stage completing and `commit_gate`, the parent
immediately terminates as `Cancelled` or `ResourceExhausted`, and the
subsequent `commit_gate` call returns `EventOutcome::Drop` with zero check
submissions.

## Invariants

Every transition and bounded exhaustive test enforces five invariants:

1. **Single terminal state.** Each job reaches at most one terminal state, and
   `take_terminal` yields it at most once.
2. **Absorbing terminal state.** Once a job is terminal, every further event
   returns `EventOutcome::Drop` with zero effects and increments
   `late_dropped`.
3. **No completion after cancellation.** Once a job accepts cancellation, it
   never terminates in `Completed`.
4. **At-most-once gated check submission.** `Effect::SubmitCheckConclusion` is
   emitted at most once per job and only on the atomic `commit_gate` transition
   to `Completed(Succeeded(CheckCommitted))`.
5. **Strict child-before-parent termination.** A parent job publishes its
   terminal state strictly after every created child has reached a terminal
   state (`terminal_seq(child) < terminal_seq(parent)`), transitively across
   arbitrary tree depths.

## Ports, roles, and execution rights

`krino-job` isolates its core job lifecycle from host operating-system details
through backend-independent ports ([port.rs](../../../crates/krino-job/src/port.rs)),
typed worker roles ([role.rs](../../../crates/krino-job/src/role.rs)),
deterministic test doubles ([controllable.rs](../../../crates/krino-job/src/controllable.rs)),
and the `JobLayer` coordinator ([layer.rs](../../../crates/krino-job/src/layer.rs)).

- **Backend-independent ports.** `JobBackend`, `JobClock`, and `SessionPort`
  carry only pure domain values (`JobId`, `SessionId`, `Versions`,
  `WorkerRoleConfig`, `JobBudget`, `SnapshotDigest`, `stages`, and
  `BackendEvent`) with no host filesystem paths, OS processes, threads,
  signals, or wall-clock types. `JobBudget::time_limit_ns` is measured as
  elapsed time from job submission (including queued time), and
  `JobBackend::wait_next_event(deadline_ns)` receives the earliest pending
  deadline from `JobLayer::next_deadline_ns()` so blocking backends wake in
  time for `JobLayer::tick_clock()`. `ControllableBackend` and `ManualClock`
  implement these ports deterministically for shared backend contract tests.
- **Host execution mode and unforgeable manifests.** Every job record stores a
  `RoleManifest` whose fields are private with read-only accessors and can only
  be constructed from a validated `WorkerRoleConfig` (`RoleManifest::from_config`)
  or composite `WorkerRole` (`RoleManifest::for_composite`, which enables
  `may_submit_conclusion()` only when both `WorkerRole::Check` and
  `has_commit_gate` hold), making invalid role, execution-right, or
  conclusion-permission combinations unrepresentable in both configuration and
  manifest (checked by `compile_fail` doctests with expected error code `E0451`
  on `RoleManifest`; stable rustdoc verifies compilation failure).
  `execution_mode()` is populated from `JobBackend::execution_mode()`; on host,
  backends report `ExecutionMode::HostSimulated`.
- **Compile two-tier execution rights and `NeedsExecRight`.** Compile workers
  use a two-tier `ExecRight`:
  - `ExecRight::None` is the default for document proof units
    (`CompileRoleConfig::document_default()`).
  - `ExecRight::Workspace` is granted for Lake workspace projects
    (`CompileRoleConfig::lake_workspace()`).
  - Both static pre-start and dynamic `NeedsExecRight` paths apply strictly to
    leaf compile workers running with `ExecRight::None`. Composite parents
    accept only `WorkerRole` (`JobLayer::submit_composite`) and receive
    `NeedsExecRight` exclusively through child propagation.
  - Both entry points for missing execution rights map to
    `TerminalState::Completed(CompletedOutcome::NeedsExecRight)` unless a
    cancellation or resource-budget exhaustion was accepted first:
    1. *Static pre-start short-circuit:* when
       `needs_exec_right_before_start()` is `true`, `JobLayer::submit_single`
       does not invoke `JobBackend::submit` and transitions the job directly
       from `Queued` to `Completed(NeedsExecRight)` (also short-circuiting any
       checking parent with zero check-conclusion submissions).
    2. *Dynamic runtime discovery:* a running compile worker with
       `ExecRight::None` that discovers a workspace execution requirement
       reports `FinishReport::NeedsExecRight`, or reports an intermediate
       `StageDone` with `CompletedOutcome::NeedsExecRight` (which is retained
       and surfaces as `Completed(NeedsExecRight)` on final completion unless
       superseded by prior cancellation, budget exhaustion, or failure).
  - Any `NeedsExecRight` report (`FinishReport::NeedsExecRight` or a running
    `StageDone` with `CompletedOutcome::NeedsExecRight`) emitted by a `Check`,
    `Run`, or already-granted `Compile(ExecRight::Workspace)` worker is mapped
    to `TerminalState::Failed(FailureReason::ProtocolError)` (preserving prior
    cancellation or resource-budget precedence if the job is already stopping),
    with immediate `JobBackend::force_kill` when a `StageDone` protocol error
    terminates a running worker.
- **Check workers never receive execution rights.** Only `WorkerRole::Check`
  has `may_submit_conclusion() == true` (and for composite parents only when
  `has_commit_gate` is also `true`). `CheckRoleConfig` keeps its clean-env flag
  private (always `true`) and omits any execution-right field or setter so
  granting execution rights to a check worker is unrepresentable in the Rust
  type system (checked by `compile_fail` doctests with expected error codes
  `E0609` and `E0599`; stable rustdoc verifies compilation failure). External
  textual or DTO role declarations requesting or requiring execution rights for
  `check` are rejected by `parse_role_declaration`, `validate_role_declaration`,
  and `JobLayer::submit_declared` with
  `RoleDeclarationError::CheckExecRightForbidden` before creating any job or
  calling `JobBackend::submit`.
- **Checking-parent leaf-check requirement.** `JobLayer` requires every
  checking parent (`has_commit_gate == true`) to include at least one direct
  leaf `WorkerRole::Check` child (enforced before filling the final child slot
  with `LayerSubmitError::MissingCheckChild` and re-verified as defense in
  depth when `commit_gate` runs in `AwaitingCommitGate`), and direct `Check`
  children must match their checking parent's `Versions`
  (`LayerSubmitError::VersionMismatch`). `JobLayer` itself does not enforce
  child stage ordering (and `CheckPipeline` requires `&mut JobMachine`, which
  `JobLayer` does not expose); full three-stage `Elaborate -> Export -> Check`
  ordering is enforced by `CheckingCoordinator` in
  [coordinator.rs](../../../crates/krino-job/src/coordinator.rs) (see
  [Verification](#verification)).
- **Host honesty boundary.** On host, execution-right and role checks only
  declare, validate, and report typed errors. They do not block host execution,
  do not claim OS or hardware isolation, and never certify an independently
  verified proof outcome.

## Bounded output, diagnostics, and control channel

`krino-job` enforces dual-cap output retention, structured diagnostic/goal/progress
bounds, and non-blocking flood isolation in
[output.rs](../../../crates/krino-job/src/output.rs) and
[channel.rs](../../../crates/krino-job/src/channel.rs) without wall-clock calls
or unbounded buffering:

- **Dual caps: per-stream retention vs job-level output byte budget.**
  - Each text stream (`StreamKind::Stdout`, `StreamKind::Stderr`,
    `StreamKind::CheckerLog`) uses a `StreamLimit` (`max_bytes`, `head_bytes <=
    max_bytes`, `tail_bytes = max_bytes - head_bytes`, and optional
    `max_line_bytes`). Both `max_bytes` and `max_line_bytes` bound decoded
    UTF-8 bytes (each invalid UTF-8 sequence decodes to the 3-byte `U+FFFD`
    replacement character). While retained bytes stay within `max_bytes` (and no
    line exceeds `max_line_bytes`), content is preserved verbatim with zero
    marker; exceeding `max_bytes` freezes `head` on a UTF-8 codepoint boundary,
    retains the tail in a fixed-capacity ring buffer (`O(max_bytes)` memory),
    tracks `stream_dropped_bytes`, `dropped_lines`, `line_dropped_bytes`,
    `truncated_lines`, `discarded_raw_bytes`, and `discarded_lines`, and renders
    distinct markers: a head/tail marker between `head` and `tail`, a
    stream-wide line-limit summary footer (without pinpointing inline columns),
    and a post-budget discard footer strictly after `tail`. Exceeding per-stream
    retention limits never terminates a job.
  - `JobBudget::max_output_bytes` is the authoritative job-level raw output
    ceiling, unconditionally adopted into `OutputLimits::max_total_output_bytes`
    via `OutputLimits::with_job_budget` or `OutputPipeline::for_budget`
    (including clearing any prior `Some(...)` when `budget.max_output_bytes` is
    `None`; `OutputPipeline::new` is for standalone or unbudgeted callers).
    Total raw input bytes (`total_bytes` and `total_raw_bytes`) are counted
    across streams, diagnostics, and goals. Crossing the ceiling returns a
    `#[must_use]` one-shot `OutputBudgetCrossing::NewlyExceeded` so an outer
    runner emits `BackendEvent::BudgetExceeded { job, kind: BudgetKind::Output }`
    once, driving cooperative stop and injected-clock grace escalation to
    `TerminalState::ResourceExhausted` (or preserving a prior user cancel with
    `budget_note: Some(BudgetKind::Output)`).
- **UTF-8, invalid-UTF-8 byte units, exact conservation, and line-prefix counting.**
  `BoundedStreamBuffer` handles multi-byte UTF-8 codepoints split across
  arbitrary chunk boundaries (holding at most 3 incomplete trailing bytes until
  the next chunk or `finish()`) and replaces invalid byte sequences with
  `U+FFFD` without panicking, keeping both `head` and `tail` strictly valid
  UTF-8 on codepoint boundaries. Once `discard_raw_bytes` latches post-budget
  discard mode, subsequent `push_bytes` calls automatically route into
  count-only discard so retained buffers can never exceed `max_bytes`.
  `StreamSnapshot` tracks raw `total_bytes`, post-decoding `decoded_bytes`,
  post-budget count-only `discarded_raw_bytes`, and
  `dropped_bytes = stream_dropped_bytes + line_dropped_bytes + discarded_raw_bytes`,
  maintaining the exact conservation identity
  `head.len() + tail.len() + dropped_bytes == decoded_bytes + discarded_raw_bytes`
  across valid UTF-8, invalid UTF-8, and post-budget raw discards. Callers can
  also attach domain-agnostic raw-byte line prefixes via
  `BoundedStreamBuffer::set_line_prefixes` / `OutputPipeline::set_stream_line_prefixes`
  (or `HostCommandSpec::with_stdout_line_prefixes` /
  `with_stderr_line_prefixes`, rejecting empty prefixes or prefixes containing
  `\n` with `OutputLimitError::InvalidLinePrefix`), keeping `StreamLimit` and
  `OutputLimits` `Copy`. The streaming matcher runs across both `push_bytes`
  and `discard_raw_bytes` without double-scanning, across arbitrary chunk
  splits, invalid UTF-8 elsewhere on a line, CRLF endings, and final lines
  without a trailing newline. Explicit stream EOF is tracked separately via
  `mark_eof` / `mark_stream_eof` (called by `drain_reader_bounded` and
  `drain_reader_to_channel` strictly on `DrainStopReason::Eof`, and never by
  `finish()`) and exposed in `LinePrefixSummary { counts, total_lines, complete }`
  and `StreamSnapshot::{eof_reached, line_prefix_counts, line_prefix_total}`.
- **Diagnostics, goals, and logical-clock progress coalescing.**
  - `DiagnosticLog` always maintains exact `SeverityCounts` (`error`, `warning`,
    `info`) across every diagnostic, truncates oversized messages at UTF-8
    codepoint boundaries, and retains at most `max_diagnostics` earliest
    source-ordered entries in `O(max_diagnostics)` memory.
  - `GoalSnapshotLog` truncates goal text at UTF-8 codepoint boundaries, retains
    at most `max_goals` snapshots in `O(max_goals)` memory, and tracks exact
    `total_goals`, `dropped_goals`, and `dropped_bytes`.
  - `ProgressTracker` coalesces updates arriving within
    `progress_min_interval_ns` using injected logical nanosecond timestamps
    (zero wall clock), truncating `ProgressUpdate::phase` at UTF-8 codepoint
    boundaries to `max_progress_phase_bytes` (default `256`, excluded from raw
    output byte budgets) and retaining a single update in
    `O(max_progress_phase_bytes)` memory. A monotonic high-water timestamp
    survives `take_latest()` so older out-of-order updates cannot regress
    `latest`, and `has_unemitted_latest()` distinguishes coalesced updates from
    already-emitted ones.
- **Checker log independence from structured verdicts.** Captured stream text is
  explicitly marked non-terminal (`non_terminal_output == true`), preserving raw
  bytes such as ANSI escape sequences verbatim without interpreting them as
  control signals. Structured proof-checker conclusions (`CheckerVerdict`) map
  independently to `FinishReport::CompletedOk` or
  `FinishReport::SemanticError(SemanticError::CheckerRejected)`, unaffected by
  `checker_log` truncation.
- **Reserved control channel and yielding bounded stream draining.**
  `OutputChannel` isolates a dual-bounded data queue (`max_pending_data_chunks`
  and `max_pending_data_bytes`; zero in either bound rejects all data chunks
  non-blockingly, accepted chunks shrink excess `Vec` capacity, and callers
  should keep `chunk_size <= max_pending_data_bytes`; consumers purge stale
  data chunks on terminal control messages via `discard_pending_data_for_job`
  — which does not increment `dropped_data_*` — and per-job channel drop counts
  from `take_job_drop_counts(job)` can ride inside `ControlMessage::Summary`
  via `OutputSummary::with_channel_drops`) from a reserved control lane
  (`send_control` never drops `BackendEvent` or final `OutputSummary` messages,
  and `recv_next` always prioritizes control ahead of data). Under backend
  protocol compliance — where repeated `LateMessage` notifications are
  coalesced/counted rather than forwarded individually onto the reserved control
  lane — each leaf job produces a strictly bounded finite number of control
  messages (`Started` <= 1, `StageDone` <= `stages`, `BudgetExceeded` <= 3,
  `GraceExpired` <= 1, terminal <= 1, and `Summary` <= 1 — `O(stages + 7)`
  messages per job, independent of raw output volume). `drain_reader_bounded`
  and `drain_reader_to_channel` hold `&mut OutputPipeline` (and
  `&mut OutputChannel`) for the call duration; sharing one pipeline across
  sibling streams (`stdout` and `stderr`) therefore requires **both**
  non-blocking descriptors (`DrainStopReason::WouldBlock`, preventing
  silent-stream stalls) **and** a finite `DrainOptions::max_chunks_per_call`
  (`DrainStopReason::Yielded`, preventing continuous-flood starvation). Under
  `DrainPolicy::DiscardAfterBudgetUntilEof`, the first budget crossing enqueues
  `BudgetExceeded(Output)` and immediately yields (`DrainStopReason::Yielded`,
  `budget_newly_exceeded: true`) so the coordinator receives the event even on a
  continuous flood; callers handling continuous floods must set a finite
  `max_chunks_per_call` and keep invoking bounded drains in `O(1)` count-only
  discard mode without data-lane enqueues so cooperatively stopping workers
  never deadlock on a full OS pipe. `stop_flag` is a hard read abort intended
  only after worker exit or forced kill (`StopRequested` does not guarantee
  EOF, so drop counts exclude unread bytes). Waking a silent blocking
  `std::io::Read` (via OS `poll`, non-blocking descriptors, or closing the
  write end on teardown) is handled by `HostBackend` on Linux.

## Host process backend and budget enforcement

`krino-job` includes a portable host budget/timeline model
([budget.rs](../../../crates/krino-job/src/host/budget.rs)), a Linux host
process runner ([host/mod.rs](../../../crates/krino-job/src/host/mod.rs),
[host/linux.rs](../../../crates/krino-job/src/host/linux.rs),
[cgroup.rs](../../../crates/krino-job/src/host/cgroup.rs),
[report.rs](../../../crates/krino-job/src/host/report.rs),
[scratch.rs](../../../crates/krino-job/src/host/scratch.rs), and
[sys.rs](../../../crates/krino-job/src/host/sys.rs)), and the path-free
three-worker checking coordinator
([coordinator.rs](../../../crates/krino-job/src/coordinator.rs)). `HostBackend`
supports single- and multi-stage structured workers alongside three-stage
(`CheckStage`) checking pipelines coordinated by `CheckingCoordinator`.

- **Host honesty boundary (`ExecutionMode::HostSimulated`).** `HostBackend`
  always reports `ExecutionMode::HostSimulated` on every job manifest and
  `HostJobRecord`, even when Linux cgroup v2 limits are active. Host runs are
  for development and testing only: they make no OS or hardware isolation claims
  and never replace on-device isolation or independent proof checking.
- **Unprivileged Linux cgroup v2 scope mode.** Under
  `CgroupPolicy::RequireSystemdUserScope` (or `CgroupPolicy::AutoWithFallback`
  when delegated memory control is available), `HostBackend` probes
  unprivileged `systemd-run --user --scope` for delegated `memory` controller
  and writable `cgroup.kill` without elevated privileges. Each job launches
  inside a dedicated `krino-job-<pid>-<job>-<seq>.scope` unit with
  `Delegate=yes` and, when a hard memory ceiling is configured,
  `MemoryMax=<hard>` and `MemorySwapMax=0` (without relying on virtual
  address-space rlimits).
  - Before any cgroup control file is touched, `verify_scope_path` checks that
    the reported unified cgroup path starts with `/`, contains no `..`, ends
    with `/<unit_name>`, differs from the coordinator's own cgroup, is a
    directory owned by `geteuid()`, contains regular `cgroup.procs` and
    `cgroup.kill` files, lists `memory` in `cgroup.controllers` when memory
    limits are configured, and confirms `memory.max` (within 64 KiB page
    alignment of the requested hard limit, never `"max"`) and
    `memory.swap.max == "0"` when a hard memory ceiling is requested. The scope
    wrapper is passed as `/bin/sh -c` argv (so `systemd-run --scope` does not
    perform systemd `$` value expansion on wrapper commands under current
    default systemd behavior, though future systemd versions could change that
    default; `--unit` and `-p` values are numeric or sanitized) and executes the
    worker through `/usr/bin/env -i --` so no inherited host or systemd bus
    variables leak into any worker role (`Compile`, `Run`, or `Check`). Only
    after `verify_scope_path`
    succeeds does `HostBackend` open a `pidfd` for the reported worker PID and
    confirm `scope.contains_pid(worker_pid)` (opening `pidfd` strictly before
    checking membership to prevent PID reuse). If `.start` is missing or fails
    verification, `HostBackend` attempts `/proc/<launcher_pid>/cgroup`
    attachment and applies `verify_scope_path` before sweeping with
    `cgroup.kill`; if `/proc` attachment succeeds on a ceiling-verification
    failure, `memory_enforcement` is downgraded to `UnenforcedNoCgroup`, while
    unattached scopes kill only the direct launcher child via its verified
    `pidfd` without touching `cgroup.kill`, leave `last_worker_stopped_ns`
    unset with `TeardownScope::Unconfirmed` and an explicit `teardown_note`,
    and report `FailureReason::InternalError`.
  - When `memory_soft_bytes < memory_hard_bytes`, `HostBackend` polls
    `memory.current` and emits `BackendEvent::BudgetExceeded { job, kind: BudgetKind::Memory }`
    upon crossing the soft threshold, driving cooperative `SIGTERM` and
    injected-clock grace escalation to `cgroup.kill`. Soft-only budgets pass
    `MemoryAccounting=yes` so `memory.current` stays populated.
  - On sudden memory spikes hitting `memory.max` (`MemorySwapMax=0`), the scope
    wrapper raises `oom_score_adj` on the worker process so the kernel
    terminates the worker first and reads `memory.events` (`oom_kill`) before
    the scope exits; if a child process is OOM-killed while its parent survives,
    `HostBackend` detects `oom_kill > 0` during polling and immediately fires
    `cgroup.kill`. Any `oom_kill >= 1` is reported as
    `BackendEvent::KernelOomKilled`, mapping to
    `TerminalState::ResourceExhausted` (`Memory`, `forced = true`) or
    `TerminalState::Cancelled` (`forced = true`, `budget_note = Some(Memory)`)
    when cancellation was accepted first, never `WorkerCrash`.
  - Exit-code versus signal classification in the scope wrapper inspects
    POSIX `sh` status codes in `129..=192` via `kill -l` so signal termination
    maps to `WorkerCrash` and populates `HostJobRecord::termination_signal`
    via `DoneInfo::signal_number` (`exit_code - 128`, with
    `core_dumped: None` because the shell wrapper cannot observe `WCOREDUMP`),
    while user exit codes outside `129..=192` (for example `exit 200`) map
    consistently to `SemanticError::NonZeroExit` with `termination_signal: None`
    in both cgroup v2 and fallback modes. Because POSIX `sh` encodes signal `N`
    as `128 + N`, a worker that explicitly exits with a status in `129..=192`
    (for example `exit 134` or `exit 137`) maps to `WorkerCrash` with
    `termination_signal: Some(N)` under the cgroup shell wrapper versus
    `SemanticError::NonZeroExit(128 + N)` with `termination_signal: None` under
    direct fallback `waitpid` (`WIFEXITED` / `WIFSIGNALED`, which also reports
    `core_dumped: Some(WCOREDUMP(status))`). Similarly, if a target executable
    is missing, non-executable, or lacks its dynamic loader when invoked, the
    cgroup wrapper (`exec /usr/bin/env -i -- "$@"`) exits with POSIX status
    `126` or `127` (`SemanticError::NonZeroExit(126 | 127)`), whereas fallback
    direct `Command::spawn` fails with `FailureReason::InternalError` and
    records the OS `io::Error` in `HostJobRecord::teardown_note`. Missing
    `.done` metadata or `ECHILD` on a known launcher PID always maps to
    `FailureReason::InternalError`, never `CompletedOk`.
  - **Bounded initial stdin, core-dump suppression (`RLIMIT_CORE`) and piped
    `core_pattern` caveat, and `HostMonotonicClock`.**
    `HostCommandSpec::with_initial_stdin` optionally delivers up to
    `MAX_INITIAL_STDIN_BYTES` (`1_048_576` B / 1 MiB) of initial standard input
    through a private `0o600` regular file (`create_new`, `O_NOFOLLOW`,
    reopened read-only and cleaned up on any error, spawn failure, or exit);
    oversized payloads are rejected before creating scratch or spawning. Inside
    the cgroup scope wrapper, `exec 3<&0` preserves stdin across the background
    subshell (`(...) <&3 3<&- &`) before closing fd 3 in the parent shell, and
    default `initial_stdin: None` (`Stdio::null()`) still yields immediate EOF
    in both cgroup and fallback modes. For every spawned worker in both modes,
    `HostBackend` installs a `pre_exec` `setrlimit(RLIMIT_CORE, ...)` hook
    (never shell `ulimit -c`) computed once in `HostBackend::new`: per Linux
    `core(5)`, `RLIMIT_CORE = 0` is ignored when `/proc/sys/kernel/core_pattern`
    pipes core dumps to a program starting with `|`, whereas Linux kernel
    `fs/coredump.c` (the piped coredump `limit == 1` sentinel check) aborts
    core dumping when `RLIMIT_CORE == 1` to prevent recursive handler dumps.
    Accordingly, when `/proc/sys/kernel/core_pattern` starts with `|` and the
    parent hard `RLIMIT_CORE` is at least 1 byte, the limit is set to `1` byte;
    otherwise it is set to `0`. Under a piped `core_pattern`, if the parent
    hard limit is already `0`, the child cannot raise `RLIMIT_CORE` to `1`,
    Linux still invokes the piped core handler, no-core-file is **not**
    guaranteed, core dumps may still be written by the handler, `SIGABRT`
    teardown may be slower, and `HostBackend::core_dump_suppression_caveat()` /
    `HostJobRecord::core_dump_caveat` surfaces that condition explicitly (and
    likewise surfaces a conservative caveat when `/proc/sys/kernel/core_pattern`
    cannot be read or uses an `@` socket target). Outside the pure core, `HostMonotonicClock` in
    [budget.rs](../../../crates/krino-job/src/host/budget.rs) implements
    `JobClock` over `std::time::Instant` with a shared origin across `fork()`
    for real-time host runners.
  - Forced termination writes `1` to `cgroup.kill` (retrying transient errors
    and falling back to the direct worker/launcher `pidfd`s with `teardown_note`
    if retries are exhausted), atomically killing the wrapper, worker, and any
    descendants that escaped via `setsid`, and waits until both `cgroup.procs`
    is empty and `cgroup.events` reports `populated 0` (or the scope directory
    is reaped with `ENOENT`) before recording `last_worker_stopped_ns`.
    On normal or cooperative exit, once `.done` is captured and pipes are
    drained, any lingering background descendants still inside the scope are
    swept via `cgroup.kill` before completing without marking the job `killed`.
  - Per-backend metadata files live in a private `0o700` runtime directory
    created with 64 random bits from `/dev/urandom` (failing if already
    present).
- **Process-group fallback mode and `setsid` limits.** Under
  `CgroupPolicy::ForceFallbackNoCgroup` (or `AutoWithFallback` when user cgroup
  delegation is unavailable), `HostBackend` spawns workers in a fresh owned
  process group (`CommandExt::process_group(0)`), enables
  `PR_SET_CHILD_SUBREAPER` (only in fallback mode), and tracks workers via
  `pidfd_open` / `pidfd_send_signal`. Every fallback job record explicitly
  stores `MemoryEnforcement::UnenforcedNoCgroup`, whose `Display` always
  includes `"host has no enforced memory budget"`. `HostBackend` never calls
  `waitpid(-1)`: it peeks leader exit with `waitid(..., WNOWAIT)` while the
  leader keeps the PGID pinned, sweeps `owned_pgid` with `killpg(..., SIGKILL)`
  (never signaling a PGID after its leader is reaped, and rejecting `pgid <= 1`,
  self PID, and `getpgrp()`), reaps the leader and owned-PGID members
  (`waitpid(-pgid, ...)`), and probes emptiness via `killpg(pgid, 0) == ESRCH`.
  When the fallback process group is already empty (`killpg(pgid, 0) == ESRCH`)
  while inherited pipes have not yet reached `EOF`, `HostBackend` latches the
  empty process-group confirmation (so it never re-probes or re-reaps a reaped
  PGID) and continues polling the pipes up to a single shared bounded grace
  window (`150 ms`) before classifying still-open pipes as
  `TeardownScope::Unconfirmed`, without relaxing the process-group emptiness
  check; a stop request arriving during that grace window still applies to the
  final state (user cancellation records `Cancelled`, budget exhaustion records
  `ResourceExhausted`, and synchronous `shutdown` records `Cancelled` with
  `forced = true`). If
  inherited pipes remain open after bounded draining (for example, an
  escaped `setsid` descendant holding `stdout`/`stderr`), pipe draining aborts
  cleanly via `stop_flag`, while `last_worker_stopped_ns` and `reusable_ns`
  remain `None` with `TeardownScope::Unconfirmed` and an explicit
  `teardown_note`.
- **Stop timeline, `TeardownScope`, and no reuse after kill.** Every
  `HostJobRecord` records a four-point monotonic `StopTimeline`
  (`acked_ns <= publishing_stopped_ns <= last_worker_stopped_ns <= reusable_ns`)
  using the injected `JobClock`, a machine-readable `TeardownScope`
  (`ProcessTreeConfirmed`, `ProcessGroupOnly`, or `Unconfirmed`), and `killed`
  / `worker_reused` flags enforcing that any killed worker is never reused
  (`killed => !worker_reused`). Once a job finalizes, `StopTimeline` becomes
  immutable so late stop calls on buffered terminal events cannot violate
  monotonicity. `publishing_stopped_ns`, `last_worker_stopped_ns`, and
  `reusable_ns` are stamped at teardown completion from the injected clock (so
  they may share a timestamp under a manual clock while preserving
  monotonicity). In cgroup v2 mode, `last_worker_stopped_ns` and `reusable_ns`
  are stamped (`TeardownScope::ProcessTreeConfirmed`) only once `cgroup.procs`
  is empty and `cgroup.events` reports `populated 0` (or `ENOENT`), covering
  `setsid`, nested sub-cgroup, and closed-stdio descendants. In fallback mode,
  they are stamped (`TeardownScope::ProcessGroupOnly`) only when both the
  worker process group is empty (`killpg(pgid, 0) == ESRCH`) and inherited
  pipes have reached `EOF`, and `teardown_note` explicitly records that
  `setsid` descendants with closed stdio cannot be observed or proven stopped
  without cgroup v2.
- **Worker budget propagation and clean host environment.**
  `WorkerBudgetEnv::from_budget` validates `JobBudget` without reading host CPU
  counts, injects `LEAN_NUM_THREADS` from `budget.parallelism` (`>= 1`),
  prepends `-j <parallelism>` in `WorkerBudgetEnv::cli_args()`, derives
  `--memory <MiB>` from `memory_hard_bytes.or(memory_soft_bytes)` (clamped to
  at least `1` MiB), and forwards `-DmaxHeartbeats=<N>` verbatim from
  `budget.max_heartbeats`. `HostBackend` appends `WorkerBudgetEnv::cli_args()`
  at the tail of `HostCommandSpec::args` whenever `forward_budget_args` is
  `true` (default); callers targeting executables that require flags before
  positional arguments or `--` should set `forward_budget_args = false` and
  position the arguments explicitly. For all three roles (`Compile`, `Run`, and
  `Check`), `HostBackend` unconditionally strips the inherited host environment
  (`env_clear()` in fallback mode, and `env_clear()` on `systemd-run` plus
  `/usr/bin/env -i --` in the cgroup v2 scope wrapper) and populates only
  explicit `HostCommandSpec::extra_env` entries followed by fixed
  `PATH=/usr/bin:/bin`, `TMPDIR=<scratch_dir>`, `KRINO_REPORT_FILE`, and
  `LEAN_NUM_THREADS` (so `extra_env` cannot override those four protected
  variables). Before launching any process, `HostBackend` rejects empty
  `program` paths, `program` paths containing `=` or `\0`, and `extra_env`
  entries with empty, `-`-prefixed, `=`-containing, or `\0`-containing keys or
  `\0`-containing values (`FailureReason::InternalError` with an explanatory
  `teardown_note`). `Check` workers additionally enforce pre-launch
  `validate_clean_check_launch` (`FailureReason::InvalidRoleDeclaration`) and
  default `working_dir` to `scratch_dir`.
- **Bounded pipe draining, retained snapshots, and per-job drop cleanup.**
  `HostBackend` constructs every job's `OutputPipeline` strictly through
  `OutputPipeline::for_budget`, marks both `stdout` and `stderr` descriptors
  `O_NONBLOCK` (tearing down and reporting `InternalError` if `O_NONBLOCK`
  fails), drains in finite `DrainOptions::max_chunks_per_call` slices under
  `DrainPolicy::DiscardAfterBudgetUntilEof`, performs one final bounded
  non-blocking drain (using fixed 4 KiB chunks covering at least the 64 KiB
  pipe buffer) before setting `stop_flag` on teardown, preserves bounded
  `stdout_snapshot` and `stderr_snapshot` (`StreamSnapshot`) on
  `HostJobRecord`, attaches `OutputChannel::take_job_drop_counts` to
  `OutputSummary::with_channel_drops`, purges unread data chunks with
  `discard_pending_data_for_job`, and blocks further data routing for finished
  jobs so per-job drop counters never regrow.
- **Narrow `unsafe` boundary.** Only the crate-private
  [sys.rs](../../../crates/krino-job/src/host/sys.rs) (`#[cfg(target_os = "linux")]`)
  contains `unsafe` blocks, scoped statement-by-statement with explicit
  `SAFETY` invariants and `BorrowedFd` descriptor boundaries; `budget.rs`,
  `cgroup.rs`, `linux.rs`, and all tests enforce `#![forbid(unsafe_code)]`,
  while `host/mod.rs` enforces `#![deny(unsafe_code)]` with zero `unsafe`
  blocks.

## Verification

Verification level: **A1** for the pure job state machine (`crates/krino-job/`).

- **Invariant and race suite** (`crates/krino-job/tests/invariants.rs`): tests
  all five invariants individually (including premature `commit_gate` calls in
  `Queued`, `Running`, `Stopping(Cancel)`, and `Stopping(Budget)`), single-job
  cancel grace escalation, `BudgetExceeded -> Cancel -> ForcedKill` and
  `BudgetExceeded -> Finished(CompletedOk)` races across all three budget
  kinds, `KernelOomKilled` and `budget_note` preservation, unrequested worker
  cancellation (`WorkerCancelled`), multi-stage protocol and non-succeeded
  stage adjudication, dropped and direct-kill phase-event table cells,
  `StartWorker`/`StopWorker`/`ForceKillChild` effect dispatch and
  `Stopping(ChildHalted, grace_expired=true)` cancellation, `CheckPipeline`
  sequential stage enforcement, composite parent budget/grace escalation and
  `AwaitingCommitGate` races, static and dynamic `NeedsExecRight` with
  checking-parent short-circuiting, multi-child first-cause tie-breaking,
  depth-3 transitive parent-child chains, version superseding across all three
  components, and session cancellation.
- **Canonical reference sequences**
  (`crates/krino-job/tests/reference_sequences.rs`): 22 standalone tests
  replaying all 22 canonical single-job, multi-stage, budget, kernel OOM,
  supersede, session-cancel, and commit-gate event sequences and verifying
  exact terminal states, effect lists, and submission counts.
- **Bounded exhaustive interleaving**
  (`crates/krino-job/tests/bounded_exhaustive.rs`): wraps `JobMachine` in an
  independent per-transition five-invariant verifier (`TrackedMachine`) that
  also probes premature `commit_gate` at every non-`AwaitingCommitGate`
  composite state, checks exact phases and terminal states against independent
  test oracles, verifies leaf absorption and single `take_terminal` on every
  job, and asserts exact deterministic counts under the named bounds:
  - `SINGLE_RACE_JOBS = 2`, `SINGLE_MAX_CANCELS_PER_JOB = 1`,
    `SINGLE_MAX_VERSION_CHANGES = 1`: full non-sampled 9-event interleaving DAG
    over `Started`, `Finished(CompletedOk | SemanticError | WorkerCrash)`,
    `Cancel(UserStop)`, `Supersede`, `BudgetExceeded(Time | Memory | Output)`,
    `GraceExpired`, `ForcedKill`, `KernelOomKilled`, and `LateMessage`
    (including `Finished` and `KernelOomKilled` racing after `GraceExpired`)
    explored via state-deduplicated memoized dynamic programming (executing and
    checking every distinct state and outgoing transition directly on
    `JobMachine`):
    - 1-job DAG: 792 unique reachable states, 75 unique leaves, 2,836 checked
      transitions, and **22,622** exact DP-counted orders (all four terminal
      buckets non-zero).
    - 2-job DAG: 287,744 unique reachable states, 4,275 unique leaves,
      1,958,336 checked transitions, and **112,478,641,092** exact DP-counted
      orders (all four terminal buckets non-zero).
  - `COMPOSITE_MAX_DEPTH = 2`, `COMPOSITE_MAX_CHILDREN = 3` (plus an explicit
    depth-3 chain): explicit DFS exploration covering `ChildStarted`,
    `ChildTerminal(CompletedOk | SemanticError | NeedsExecRight | Failed | Cancelled | ResourceExhausted)`,
    `ParentCancel(UserStop | Superseded)`, parent `BudgetExceeded` +
    `GraceExpired` -> `ForceKillChild` escalation, and `CommitGate` (**9,063**
    explicitly enumerated composite orders: 125 checking-pipeline commit-gate
    orders, 2,478 two-child and 4,718 three-child first-cause tie-breaking
    orders, 1,470 composite parent budget/grace/cancel orders, 228 depth-2 tree
    orders, and 44 depth-3 chain orders).

- **Backend contract and role-policy suite**
  (`crates/krino-job/tests/backend_contract.rs` plus `CheckRoleConfig` and
  `RoleManifest` doctests): verifies all four reusable backend contract helpers
  on `ControllableBackend` and `ManualClock` (completion and
  `ExecutionMode::HostSimulated`, queued/running cancel with injected
  grace-period escalation, time-budget expiry, and `SessionPort` isolation),
  compile two-tier execution rights (`ExecRight::None` vs
  `ExecRight::Workspace`, static pre-start zero-launch short-circuit, dynamic
  discovery, prior-cancel precedence, checking-parent short-circuit, and
  `ProtocolError` enforcement when `Check`, `Run`, or `Compile(Workspace)`
  workers report `NeedsExecRight`), composite parent budget/grace escalation
  and `shutdown()` teardown, misbehaving-backend resilience, budget validation,
  external role-declaration rejection with zero job creation and zero backend
  launches, checking-parent leaf-check enforcement (`MissingCheckChild`),
  post-`shutdown()` rejection (`LayerShutdown`), deadline-aware
  `wait_next_event`, unknown/composite backend-event safety, and compile-time
  unrepresentability of invalid check-role configs and forged manifests
  (expected error codes `E0609`, `E0599`, and `E0451` in `compile_fail`
  doctests; stable rustdoc verifies compilation failure).
- **Bounded output, diagnostics, and control-channel suite**
  (`crates/krino-job/tests/bounded_output.rs`): verifies `StreamLimit` and
  `OutputLimits` validation, exact-at-limit and `+1` behavior across `Stdout`,
  `Stderr`, `CheckerLog`, `max_line_bytes`, `max_diagnostic_bytes`, and
  `max_goal_bytes`, head+tail retention and distinct stream-drop, line-limit,
  and post-budget discard markers (including zero, head-only, tail-only,
  combined stream+line, and head+tail-then-discard rendering without extra
  blank lines), discard-mode latching against later `push_bytes` calls, UTF-8
  multi-byte boundary and cross-chunk split safety (including splits across the
  budget-crossing boundary into discard mode) plus invalid-UTF-8 exact/+1 and
  exact conservation invariants, 5,000-diagnostic floods with exact
  `SeverityCounts` and deterministic source-position retention, goal snapshot
  count/byte limits, monotonic `ManualClock` progress coalescing (bounded
  `phase` UTF-8 truncation, `has_unemitted_latest`, and stale timestamps after
  `take_latest()`), checker free-text/ANSI independence from structured
  `CheckerVerdict` and `CheckCommitted`/`CheckerRejected` outcomes, end-to-end
  `JobLayer` dual-limit retention vs `BudgetKind::Output` escalation wired
  through `OutputPipeline::for_budget` (overriding both `Some` and `None`) +
  `drain_reader_to_channel` + `OutputChannel` (forced, cooperative, prior-cancel
  races, and continuous `io::repeat` infinite floods yielding immediately on
  budget crossing and bounded `max_chunks_per_call`), dual-bounded (chunk + byte)
  `OutputChannel` flood drops (including `(4, 0)` empty-chunk rejection,
  `shrink_to_fit` capacity bounding, FIFO payload verification,
  `discard_pending_data_for_job`, and `OutputSummary::with_channel_drops`), and
  `drain_reader_bounded` / `drain_reader_to_channel` across `stdout`, `stderr`,
  and `checker_log` covering `StopOnBudget`, `DiscardAfterBudgetUntilEof`,
  `Yielded`, `WouldBlock`, mid-discard `StopRequested`, `Interrupted` retry,
  and I/O error handling.

- **Host backend and budget-enforcement suite**
  (`crates/krino-job/tests/host_budget_portable.rs`,
  `crates/krino-job/tests/host_backend_linux.rs`, `host::linux::tests` unit
  tests, and fixture binary `crates/krino-job/tests/fixtures/host_fixture.rs`):
  verifies portable `WorkerBudgetEnv`, `StopTimeline`, `MemoryEnforcement`,
  `TeardownScope`, and `HostJobRecord` invariants on all hosts; on Linux,
  runs the `host_backend_linux` integration suite covering shared
  backend contract tests (completion, queued/buffered-start `stop_queued`,
  cooperative and injected-clock forced cancel, deadline-aware
  `wait_next_event` time budgets, `SessionPort` isolation, and `shutdown()`
  convergence) against both `ControllableBackend` and `HostBackend`, all five
  mandatory unprivileged `systemd-run --user --scope` cgroup v2 enforcement
  fixtures (infinite loop, cooperative stop, output flood with non-blocking
  sibling `stdout`/`stderr` draining and drop-count cleanup, slow
  soft-threshold memory growth, and sudden OOM classification including
  prior-cancel + OOM races and child OOM while parent survives), `setsid`
  escape and `setsid` closed-stdio cleanup in cgroup v2 vs honest fallback
  reporting (`"host has no enforced memory budget"` and `TeardownScope`),
  background closed-stdio sweeping on normal exit, wrapper crash without
  `.done`, post-finalization `StopTimeline` immutability under late cancel and
  output-budget exit races, verbatim and truncated `StreamSnapshot` retention
  on `HostJobRecord`, live-worker `stop_queued` termination before `shutdown`,
  30-second poll-slice deadline wakeup, `self-sigkill` `WorkerCrash` and
  `exit 137` / `exit 200` cross-mode classification, real worker propagation
  of `LEAN_NUM_THREADS`, `--memory`, and `-DmaxHeartbeats`, verified scope
  `CgroupV2` recording while live, finalized-only `HostBackend::take_record`
  release, `HostBackend::is_job_settled`, bounded initial stdin (`None` EOF and
  `Some` delivery/bounds), cgroup `128+N` vs fallback `waitpid` signal folding,
  `RLIMIT_CORE` no-core-dump checks, `parse_sideband_report = false` rejection
  on `Check`/`require_structured_report`/`handoff_root`, `HostMonotonicClock`
  portability (in `host_budget_portable.rs`), and rejection of unverified
  cgroup scope paths — plus the Linux unit
  tests in `host::linux::tests` covering externally reaped `ECHILD`, forged
  `.start` unverified-scope teardown and reason differentiation (start-file
  parse, path, and ceiling failures), `/proc`-attached unverified sweep and
  downgrade, forced-kill timeout cleanup, synchronous stop scope attachment,
  failed launcher `pidfd` cleanup, `PROBE_CHECK_SCRIPT` `memory.swap.max`
  validation, and persistent `cgroup.kill` write-failure retry and
  direct-`pidfd` fallback.

- **Three-worker coordinator, sideband reporting, clean check environment, and
  per-job scratch** (`crates/krino-job/src/coordinator.rs`,
  `crates/krino-job/src/host/report.rs`,
  `crates/krino-job/src/host/scratch.rs`,
  `crates/krino-job/tests/coordinator_three_workers.rs`, and fixture binaries
  `krino-worker-compile`, `krino-worker-run`, `krino-worker-check`):
  - `CheckingCoordinator` wraps `JobLayer` with zero `std::path` or `std::fs`
    imports and without exposing `&mut JobMachine`. It enforces the strict
    `Elaborate -> Export -> Check -> Commit` stage order (rejecting
    out-of-order stages, wrong roles, version mismatches, or incomplete
    predecessors with zero child jobs, zero launches, and zero commits),
    commits via `try_commit(parent)` using the check child's recorded digest
    metadata (already bound and verified by the backend), and never parses
    exported proof bytes.
  - `PresentationKind` keeps compile (`"compile completed (host simulated)"`,
    `"compile finished with errors (host simulated)"`), run
    (`"run completed (host simulated)"`, `"run exited non-zero (host simulated)"`),
    check (`"check completed (host simulated)"`,
    `"check rejected (host simulated)"`), and infrastructure failures
    (`"job failed (host simulated)"`) strictly distinct; host simulated
    executions never render `"Proof passed"` or `"policy satisfied"`.
  - Sideband structured reports are passed via per-job `KRINO_REPORT_FILE`
    (never parsed from truncatable stdout/stderr), read safely with
    `read_regular_file_bounded` (`symlink_metadata` + `O_NOFOLLOW | O_NONBLOCK`,
    `16 KiB` ceiling, never blocking on FIFOs or symlinks). Structured
    reporting is unconditionally mandatory for `WorkerRole::Check`. Callers
    running untrusted user code or plain compilers that do not speak the
    sideband protocol may set `HostCommandSpec::with_parse_sideband_report(false)`
    so `HostBackend` skips both stage polling and final report parsing while
    still cleaning up the report path; `parse_sideband_report = false` is
    rejected before spawning for `WorkerRole::Check` (`InvalidRoleDeclaration`)
    and whenever `require_structured_report` or `handoff_root` is set
    (`InternalError`). Callers driving `JobLayer` directly can check
    `HostBackend::is_job_settled(id)` (`!active.contains_key(&id)`) before
    finalizing or removing external scratch. Strict
    per-role whitelists apply to both `stage` and `final` lines (`Compile`:
    `stage` allows `ok`/`needs_exec_right`/`semantic_error elaboration` and
    `final` allows `ok`/`elaboration_error`/`needs_exec_right`; `Run`: `stage`
    allows `ok`/`semantic_error non_zero_exit:N` where `N != 0` records a
    non-zero sub-step exit code and `final` allows `ok`;
    `Check`: `stage` allows only `ok` and `final` allows
    `check_accepted`/`check_rejected`). Incremental `\n`-terminated `stage`
    lines emit `BackendEvent::StageDone` while verifying previously emitted
    stage lines are never truncated, rewritten, or deleted (a report file that
    disappears after emitting stage lines is treated as shrink and mapped to
    `ProtocolError` in both `poll_stage_reports` and `resolve_final_report`,
    even when `require_structured` is `false` or the worker exited by signal);
    after teardown confirmation or timeout and before `BackendEvent::Finished`,
    the final bounded read maps `final` lines into `FinishReport` (mapping
    `final check_rejected` to `CheckerRejected` even on exit status `0`,
    enforcing deterministic precedence where observed protocol violations —
    forbidden or malformed complete lines, shrink/rewrite/disappearance after
    emitted stages, or oversized/non-regular files — always yield
    `ProtocolError` while a worker signaled before writing a `final` line with
    only valid `stage` lines or an unterminated trailing fragment is classified
    as `WorkerCrash`, rejecting `check_accepted` and exported artifacts as
    `ProtocolError` whenever teardown is unconfirmed, and enforcing
    `ProtocolError` on missing, malformed, oversized, unterminated, non-regular,
    non-printable/control, role-forbidden, digest-mismatched,
    exit-contradicting, or invalid-export reports). Digests in sideband reports
    and export fixture first-line markers (`test-digest=<64hex>`) are test-only
    fingerprints for equality binding; `krino-job` does not compute
    cryptographic hashes over exported proof bytes.
  - Check workers have a two-line clean-environment defense: pre-launch
    `validate_clean_check_launch` rejects `--plugin`, `--load-dynlib`,
    `.olean` arguments or working-directory entries, symlinks or directories
    exceeding bounded scan limits, any `LD_*` environment key, and any `LEAN_*`
    key other than exact `LEAN_NUM_THREADS` with `InvalidRoleDeclaration` and
    zero process spawns; at launch time `HostBackend` defaults `working_dir` to
    the job's private `scratch_dir` (never inheriting the coordinator's working
    directory) alongside the unconditional host environment stripping shared by
    all three worker roles (`env_clear()` in fallback mode and `env_clear()`
    plus `/usr/bin/env -i --` in cgroup v2 mode) so neither poisoned loader
    variables nor systemd bus variables (`XDG_RUNTIME_DIR`,
    `DBUS_SESSION_BUS_ADDRESS`, `HOME`) leak into the worker, and
    `krino-worker-check` enforces a matching second-line self-check before
    reading the export file.
  - Each job receives a private `0o700` scratch directory exported via
    `TMPDIR`, independent of the coordinator's `HandoffDir`. Scratch cleanup
    runs only after confirmed teardown (`ScratchCleanup::Cleaned`);
    unconfirmed teardowns retain scratch for inspection only until
    `HostBackend::shutdown()` or `Drop` removes the backend `runtime_dir`
    (`ScratchCleanup::RetainedUnconfirmedTeardown`), and removal failures (such
    as read-only subdirectories) are never silenced and are reported via
    `ScratchCleanup::CleanupFailed` and `HostJobRecord::teardown_note`. If
    removing `runtime_dir` itself fails during `shutdown()` (for example due to
    non-writable worker-created subdirectories), the failure is recorded in
    `HostBackend::runtime_dir_cleanup_error()` rather than silently ignored,
    while `Drop` performs best-effort cleanup.

- **Parallel live-job quota and interactive elaboration sessions**
  ([quota.rs](../../../crates/krino-job/src/quota.rs),
  [session.rs](../../../crates/krino-job/src/session.rs),
  [session_io.rs](../../../crates/krino-job/src/host/session_io.rs),
  `crates/krino-job/tests/quota_and_session.rs`, and the test-only mock fixture
  binary `krino-worker-elab-session`):
  - `QuotaBackend<B: JobBackend>` is a pure-core decorator configured via
    `QuotaConfig::new(max_live >= 1)` (`QuotaError::ZeroQuota` on `0`). It
    caps simultaneously live inner jobs at `max_live`, keeping overflow
    submissions queued with real `JobId`s inside `JobLayer` so queued jobs
    honor cancellation, version superseding, and submission-based
    `JobBudget::time_limit_ns` deadlines with zero inner process spawns.
    Dispatch follows strict FIFO ordering (`submit` dispatches immediately only
    when `live_count() < max_live()` and the queue is empty, never jumping ahead
    of waiting queued jobs). Backfilling happens strictly inside
    `try_next_event` and `wait_next_event` (never inside `stop_queued`), so
    batch cancellations such as `JobLayer::shutdown` and
    `JobLayer::advance_versions` never start queued jobs only to stop them
    immediately. Under `QuotaBackend`, an interactive elaboration session
    worker is a real leaf job and occupies one live quota slot: with
    `max_live == 1`, other jobs wait in `Queued` until the interactive session
    closes (only jobs carrying a `time_limit_ns` have a bounded wait), and a
    restarted session worker queues at the back of the FIFO queue. When a host
    backend reports a terminal event with unconfirmed teardown
    (`TeardownScope::Unconfirmed`), the quota slot is still released on the
    terminal event, so live OS processes may transiently exceed `max_live`; the
    host backend does not claim to prevent OS over-subscription after
    unconfirmed teardown. Similarly, when `stop_queued` targets an
    already-dispatched job, the host backend emits no separate terminal event,
    so the logical quota slot is released immediately inside `stop_queued` even
    if host teardown was not confirmed.
  - `InteractiveElabSession<T: ElabTransport>` is a path-free pure-core
    controller over `JobLayer` that owns one long-lived compile worker job on a
    dedicated internal `SessionId` separate from `user_session`.
    `submit_request` validates payloads up front (rejecting `\n`, `\r`, `\0`,
    and sizes above `MAX_ELAB_REQUEST_PAYLOAD_BYTES = 64 KiB` with
    `ElabSessionError::InvalidRequest`) and bounds concurrent in-flight
    requests at `MAX_ELAB_IN_FLIGHT_REQUESTS = 64` (returning non-fatal
    `ElabSessionError::InFlightLimitReached` when full, paired with
    `MAX_ELAB_RESPONSES_PER_POLL = 64` and `MAX_ELAB_SCAN_ENTRIES = 256` so
    compliant sessions never exceed host directory scan or response bounds);
    neither caller rejection harms the active session. Cancelling and
    superseded requests remain counted against the 64 in-flight slots until
    they settle, so rapid edits while the worker is `Queued` return
    `InFlightLimitReached` once 64 requests are unresolved until the worker
    starts and answers cancellations (callers should coalesce edits while
    queued). `submit_request`, `cancel_request`, and `advance_versions` first
    observe any already-terminal active worker (draining ready responses before
    consuming the terminal state) so an unexpectedly exited worker closes
    instead of restarting on `advance_versions`. `advance_versions` computes
    component-wise merged monotonic versions, passes those merged versions to
    `layer.advance_versions` (including while `Restarting`, so the replacement
    worker spawns with the latest versions; if `advance_versions` returns
    `Err(ElabSessionError::Closed(_))`, `user_session` versions were not
    advanced on `layer` and callers may call `layer.advance_versions` directly,
    whereas on `Err(ElabSessionError::Transport(_))` `user_session` versions
    were already advanced), keeps the interactive worker alive
    on source-only changes while cancelling stale in-flight requests and
    dropping late stale responses (`StaleResponseDropped`), and recycles the
    worker incarnation on `env` or `settings` changes after consuming its exact
    single terminal state (`ElabSessionNotice::IncrementalStateLost`). Across
    restarts, user close, protocol errors, shutdown, and fatal worker exits,
    already-cancelling or already-superseded requests consistently retain their
    `Cancelled` or `Superseded` outcomes rather than being overwritten.
    Per-request cancellation grace (`request_cancel_grace_ns`) arms only once
    the worker job is `Running` (not while `Queued`); the worker must answer
    cancellation within `request_cancel_grace_ns`, including for requests it
    has not started processing yet, and failing to do so triggers
    `RestartReason::HungRequest`, aborts all other concurrently in-flight
    requests as `LostToRestart`, and restarts up to the cumulative,
    non-resetting session-wide `max_restarts` cap
    (`SessionCloseReason::RestartLimitExceeded` when exhausted). Under
    `RestartReason::HungRequest`, if the worker exits cooperatively on stop
    signal no forced kill occurred; forced vs cooperative termination is
    recorded on `TerminalState::is_forced()` in `terminated_workers()`.
    `worker_budget.time_limit_ns` and `max_output_bytes` apply to the entire
    lifetime of each worker incarnation. `SessionCloseReason` distinguishes
    `UserStopped`, `FatalWorkerExit(TerminalState)` (unexpected worker exit
    while active), `ProtocolError` (transport I/O or protocol framing error,
    including mismatched source versions, unsolicited cancellations on
    in-flight requests, or a vanished active incarnation directory),
    `LaunchFailed` (which also emits `IncrementalStateLost { new_job: None }`
    without incrementing `hang_restart_count`), `RestartLimitExceeded`, and
    `Shutdown`; none of these restart.
  - `HostElabTransport` implements `ElabTransport` over a private `0o700`
    session root with per-incarnation `inc-<job_id>/` directories,
    `create_new(true)` atomic `.tmp`-to-final writes (never following
    pre-planted symlinks or blocking on FIFOs), bounded directory scans
    (`MAX_ELAB_SCAN_ENTRIES = 256`, `MAX_ELAB_RESPONSES_PER_POLL = 64`),
    non-blocking regular-file reads via `read_regular_file_bounded`
    (`MAX_ELAB_RESPONSE_BYTES = 64 KiB`, requiring trailing `\n` and matching
    filename/body request IDs), strict error reporting when removing consumed
    `resp-*.txt` files fails, per-request `req-`/`cancel-` cleanup on request
    settlement, and recorded `incarnation_cleanup_errors()` when removing
    finished incarnation directories fails. The accompanying
    `krino-worker-elab-session` binary is a test-only mock interactive
    elaboration worker (not `lean --server`).
  - `crates/krino-job/tests/quota_and_session.rs` verifies `QuotaBackend`
    (quota-2 lower and upper concurrency bounds on both `ControllableBackend`
    and Linux `HostBackend` with simultaneously alive OS PIDs checked across
    all known PIDs and 6 distinct `0o700` cleaned `TMPDIR`s, queued
    cancel/supersede/time-limit/shutdown with zero spawns including batch
    `stop_queued` non-backfill, post-`stop_queued` FIFO ordering, direct
    `QuotaBackend` contract covering `wait_next_event`, `force_kill`,
    `shutdown`, and post-shutdown `submit`, and `max_live == 1` vs
    `max_live == 2` interactive session quota policy) and
    `InteractiveElabSession` + `HostElabTransport` (multi-request PID reuse,
    per-request cancel, queued-worker grace deferral, in-flight cap and
    64-response bursts, source-only vs env/settings/merged/restarting version
    policy, late stale-response dropping, settlement consistency across
    restarts/close/crash/shutdown, `JobLayer::shutdown` coverage including
    interrupted `max_restarts = 0` restarts, pre-poll terminal observation
    preserving ready responses, hung-request forced kill and fresh-PID restart
    up to `max_restarts`, user close, fatal crash, invalid caller payloads,
    `create_new(true)` symlink/FIFO write hardening, framing and scan/count
    bounds, `chmod 000`/`0500` and deleted-directory I/O failure teardown,
    request file cleanup on cancel-vs-response races, and incarnation cleanup
    error recording).

Run the full test suite for `crates/` with:

```sh
cargo test --workspace --locked --manifest-path crates/Cargo.toml
```

## Limits and planned work

- `krino-job` currently provides the pure job state machine,
  backend-independent ports, deterministic controllable backend, typed
  worker-role/execution-right model, bounded output/diagnostics/control-channel
  pipeline, Linux host process backend with unprivileged cgroup v2 scope
  enforcement and honest fallback, per-job sideband structured reporting
  (including multi-stage `StageDone`), per-job private scratch lifecycle and
  explicit finalized record release (`HostBackend::take_record`), the path-free
  three-worker `CheckingCoordinator`, the `QuotaBackend` parallel live-job
  decorator, and `InteractiveElabSession` with `HostElabTransport` (tested
  against the mock `krino-worker-elab-session` fixture, not `lean --server`).
- Digests carried in sideband host reports are self-reported test fingerprints
  checked for equality only; cryptographic hashing and proof-format parsing
  belong to `krino-check` rather than `krino-job`.
- Device-side execution, hardware isolation, and integration with krepi's job
  and document services are planned; see [Scope](../../scope.md) and
  [Repository layout](../../layout.md).
- Host runs are for development only: they never claim process or memory
  isolation, never replace the local on-device checking chain, and never
  upgrade host execution into an accepted proof verdict.
