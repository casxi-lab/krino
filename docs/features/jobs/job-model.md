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
| `Cancelled` | `reason` (`UserStop`, `Superseded`, `ParentCancelled`, `SessionClosed`), `forced`, and optional `budget_note` | The job was cancelled or superseded by a newer source, environment, or settings version. Superseded jobs do not introduce a fifth terminal state. |
| `ResourceExhausted` | `kind` (`Time`, `Memory`, `Output`) and `forced` | The job exceeded a resource budget without a prior accepted cancellation. |

## Centralized transition table

All single-job and parent-child transition rules live in one module,
[transition.rs](../../../crates/krino-job/src/transition.rs), so that future
alignment with krepi's job service contract updates a single table.

Key single-job and race rules:

- **Queued cancellation or superseding.** Accepting `Cancel` or `Supersede`
  while `Queued` immediately transitions the job to `Terminal(Cancelled)`
  (`CancelAck::Cancelled`). Any subsequent `Started` or `Finished` report
  returns `EventOutcome::Drop` and increments `late_dropped`.
- **Running cancellation or superseding.** Accepting `Cancel` or `Supersede`
  while `Running` moves the job to `Stopping(Cancel)` (`CancelAck::Requested`)
  and emits `Effect::RequestCooperativeStop`. A duplicate cancel returns
  `CancelAck::AlreadyRequested`. Any subsequent `Finished` report
  (`CompletedOk`, `SemanticError`, `NeedsExecRight`, `Cancelled`, `BudgetStop`,
  or `Failed`) yields `Terminal(Cancelled)` and discards worker output.
- **Budget exceeded and cancellation races.**
  - `Running` + `BudgetExceeded(kind)` enters `Stopping(Budget(kind))`, emits
    cooperative stop and grace-period effects, and does not become `Cancelled`.
  - If `Cancel(UserStop)` or `Supersede` arrives before the job reaches a
    terminal state, the stop cause upgrades to `Stopping(Cancel)` while
    retaining `budget_note: Some(kind)`. A subsequent `ForcedKill` yields
    `Cancelled { reason, forced: true, budget_note: Some(kind) }`.
  - If `Finished(CompletedOk)` arrives in `Stopping(Budget(kind))` without a
    prior cancellation, the over-budget output is discarded and the job ends in
    `ResourceExhausted { kind, forced: false }`.
  - If `GraceExpired` and `ForcedKill` arrive in `Stopping(Budget(kind))`
    without a prior cancellation, the job ends in
    `ResourceExhausted { kind, forced: true }`.
  - If `BudgetExceeded(kind)` arrives while already in `Stopping(Cancel)`, the
    job remains in `Stopping(Cancel)` with `budget_note: Some(kind)` and yields
    `Cancelled { reason, forced: true, budget_note: Some(kind) }` after
    `GraceExpired` and `ForcedKill`.
- **Kernel out-of-memory kills.** `KernelOomKilled` on a non-cancelled job
  yields `ResourceExhausted { kind: Memory, forced: true }` and never `Failed`.
  If cancellation was already accepted (`Stopping(Cancel)`), `KernelOomKilled`
  yields `Cancelled { reason, forced: true, budget_note: Some(Memory) }`.
- **Execution-right short-circuit.** Both pre-start static rejection (directly
  from `Queued`) and dynamic discovery (from `Running`) produce
  `Completed(NeedsExecRight)` unless cancellation was accepted first.
- **Absorbing terminal state and single delivery.** Once in `Terminal`, every
  further event returns `EventOutcome::Drop` with no effects and increments
  `late_dropped`. A cancel request on a terminal job returns
  `CancelAck::AlreadyTerminal`. `take_terminal` returns the terminal payload at
  most once (`Option<TerminalState>`).
- **Session cancellation.** `cancel_session(session)` cancels only non-terminal
  jobs in that session (`Queued` transitions immediately to
  `Terminal(Cancelled(SessionClosed))`; `Running` and `Stopping(Budget)` move
  to `Stopping(Cancel(SessionClosed))`; jobs already in `Stopping(Cancel)` or
  `Terminal` and jobs in other sessions are unchanged).

## Parent-child composition

Composite parents coordinate arbitrary-depth trees of child jobs (verified
exhaustively up to depth 2 and explicitly on depth-3 chains). Every cell of the
composition table specifies a unique parent terminal state:

| Parent state or trigger | Child outcomes (once every created child is terminal) | Parent terminal state | Check conclusion submitted |
| --- | --- | --- | --- |
| Parent accepted `Cancel(reason)` before becoming terminal (while `Queued`, `Running`, `Stopping(ChildHalted)`, `Stopping(Budget)`, or `AwaitingCommitGate`) | Any; parent emits `Effect::CancelChild` with `ParentCancelled` for every non-terminal child and waits until all created children terminate | `Cancelled { reason, forced, budget_note }` (`forced` is `true` if any child required forced termination) | No (`0`) |
| No parent cancel; checking parent (`has_commit_gate = true`) | Every expected child reached `Completed(Succeeded)` and `commit_gate` ran before any cancel | `Completed(Succeeded(CheckCommitted))` | Yes (`1`, atomically inside `commit_gate`) |
| No parent cancel; non-checking parent (`has_commit_gate = false`) | Every expected child reached `Completed(Succeeded)` | `Completed(Succeeded(Standard))` | No (`0`) |
| No parent cancel | First halting child outcome is `Completed(SemanticError(err))`; subsequent stages halt, active siblings are cancelled and drained, and later child terminals during drain do not overwrite the cause | `Completed(SemanticError(err))` | No (`0`) |
| No parent cancel | First halting child outcome is `Completed(NeedsExecRight)`; subsequent stages halt, active siblings are cancelled and drained, and later child terminals during drain do not overwrite the cause | `Completed(NeedsExecRight)` | No (`0`) |
| No parent cancel | First halting child outcome is `Failed(reason)`; subsequent stages halt, active siblings are cancelled and drained, and sibling teardown `Cancelled` or later non-`Completed` terminals during drain do not overwrite the cause | `Failed(reason)` | No (`0`) |
| No parent cancel | First halting child outcome is `ResourceExhausted(detail)`; subsequent stages halt, active siblings are cancelled and drained, and sibling teardown `Cancelled` or later non-`Completed` terminals during drain do not overwrite the cause (including `BudgetKind`) | `ResourceExhausted(detail)` | No (`0`) |
| No parent cancel | First halting child outcome is `Cancelled(detail)`; subsequent stages halt, active siblings are cancelled and drained, and later child terminals during drain do not overwrite the cause | `Cancelled(detail)` | No (`0`) |

### Atomic check-conclusion commit gate

A checking parent coordinates three sequential stages (`Elaborate`, `Export`,
`Check`) via `CheckPipeline` and enters `AwaitingCommitGate` only when all
three stages reach `Completed(Succeeded)` without cancellation or halt. Calling
`commit_gate` while in `AwaitingCommitGate` atomically transitions the parent
to `Terminal(Completed(Succeeded(CheckCommitted)))` and emits
`Effect::SubmitCheckConclusion` once. If `Cancel` is accepted between the last
stage completing and `commit_gate`, the parent immediately terminates as
`Cancelled`, and the subsequent `commit_gate` call returns `EventOutcome::Drop`
with zero check submissions.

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

## Verification

Verification level: **A1** for the pure job state machine (`crates/krino-job/`).

- **Invariant and race suite** (`crates/krino-job/tests/invariants.rs`): tests
  all five invariants individually, `BudgetExceeded -> Cancel -> ForcedKill`
  and `BudgetExceeded -> Finished(CompletedOk)` races across all three budget
  kinds, static and dynamic `NeedsExecRight` with checking-parent
  short-circuiting, multi-child first-cause tie-breaking, depth-3 transitive
  parent-child chains, and session cancellation.
- **Canonical reference sequences**
  (`crates/krino-job/tests/reference_sequences.rs`): replays all 22 canonical
  single-job, budget, kernel OOM, supersede, session-cancel, and commit-gate
  event sequences and checks exact terminal states and submission counts.
- **Bounded exhaustive interleaving**
  (`crates/krino-job/tests/bounded_exhaustive.rs`): exhaustively explores event
  orders under the following named bounds and asserts exact deterministic
  explored order counts:
  - `SINGLE_RACE_JOBS = 2`, `SINGLE_MAX_CANCELS_PER_JOB = 1`,
    `SINGLE_MAX_VERSION_CHANGES = 1`: covers `Started`,
    `Finished(CompletedOk | SemanticError | WorkerCrash)`, `Cancel(UserStop)`,
    `Supersede`, `BudgetExceeded(Time | Memory | Output)`, `GraceExpired`,
    `ForcedKill`, `KernelOomKilled`, and `LateMessage` (11,292 single/two-job
    cancel and supersede orders plus 305 single-job budget, grace, forced-kill,
    and kernel OOM orders).
  - `COMPOSITE_MAX_DEPTH = 2`, `COMPOSITE_MAX_CHILDREN = 3` (plus an explicit
    depth-3 chain): covers `ChildStarted`,
    `ChildTerminal(CompletedOk | SemanticError | NeedsExecRight | Failed | Cancelled | ResourceExhausted)`,
    `ParentCancel(UserStop | Superseded)`, and `CommitGate` (125 checking
    pipeline commit-gate orders, 2,478 two-child and 4,718 three-child
    first-cause tie-breaking orders, 228 depth-2 tree orders, and 44 depth-3
    chain orders).

Run the full test suite for `crates/` with:

```sh
cargo test --workspace --locked --manifest-path crates/Cargo.toml
```

## Limits and planned work

- Only the pure job state machine is implemented. The host process runner,
  budget enforcement adapter, bounded output pipeline, and worker-role
  separation are planned in `crates/krino-job/`.
- Device-side execution, hardware isolation, and integration with krepi's job
  and document services are planned; see [Scope](../../scope.md) and
  [Repository layout](../../layout.md).
- Host runs are for development only: they never claim process or memory
  isolation, never display `"Proof passed"`, and never replace the local
  on-device checking chain.
