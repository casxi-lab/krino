# Interactive Lean Elaboration Sessions

`krino-source` runs long-lived interactive `lean --server` sessions through
`krino-source-worker` under `krino-job`'s `InteractiveElabSession`,
`QuotaBackend`, and Linux `HostBackend`. For the on-disk `problem.toml` format,
virtual-module assembly, diagnostic attribution, and JSON/LSP framing caps, see
[problem-format.md](problem-format.md). For version-stamp filtering, per-unit
elaboration progress, and problem-wide staleness evaluation, see
[version-progress-staleness.md](version-progress-staleness.md).

## Worker architecture and security boundaries

- **Managed process lifecycle and quota scope**: `HostSourceElabSession` (and
  `SourceElabSession` over a shared caller-owned `JobLayer`) launches
  `krino-source-worker` as a `Compile` (`ExecRight::None`) worker with mandatory
  `CgroupPolicy::RequireSystemdUserScope` (`cgroup v2` delegated user scope).
  Host runs execute in `ExecutionMode::HostSimulated` and never emit
  proof-checking verdicts. `HostSourceElabSession` owns a private `QuotaBackend`
  scoped only to its own session; enforcing a cross-session concurrency limit
  across multiple interactive sessions requires sharing a single caller-owned
  `JobLayer<QuotaBackend<HostBackend>, C>` with `SourceElabSession`. On `close`,
  `HostElabTransport::send_graceful_shutdown` writes `shutdown.txt` and then
  `HostBackend` immediately signals `SIGTERM` and tears down the scope via
  `cgroup.kill`, so the worker's LSP `shutdown`/`exit` handshake is best-effort
  while full process-tree reclamation is guaranteed by `cgroup.kill`.
- **Worker threads, tick cap, and conditional memory bounds**:
  `krino-source-worker` reads `lean --server` stdout on a dedicated LSP reader
  thread and drains stderr continuously on a second dedicated thread capped at
  `64 KiB` (`MAX_SERVER_STDERR_BYTES`) so inbound LSP reads do not stall the
  main loop (on error exit, the worker waits at most `500 ms` for the stderr
  thread to finish so a lingering descendant holding stderr open cannot stall
  worker exit, then attaches an escaped, truncated snippet; clean shutdown
  returns without waiting). Each main-loop tick processes at most `128` inbound
  frames before re-checking shutdown, host requests, cancellations, and child
  liveness. Writes to `lean --server` stdin can still block if the child stops
  reading its pipe; once a request is cancelled or superseded, that stall is
  bounded by `request_cancel_grace_ns` (`HungRequest` teardown), and otherwise
  only by an explicit wall-time budget if configured. The `mpsc::channel` from
  the reader thread to the main loop has no message-count cap; `HostBackend`
  applies a cgroup `MemoryMax` limit **only** when
  `JobBudget::memory_hard_bytes` is `Some(...)`. Because `JobBudget::new`
  defaults `memory_hard_bytes` to `None`, neither the reader-to-main channel nor
  background elaboration threads have a cgroup memory cap by default; callers
  handling untrusted inputs should configure an explicit `memory_hard_bytes`
  limit and wall-time budget.
- **JSON-RPC message classification**: Only frames carrying `"id"` without
  `"method"` are treated as JSON-RPC responses matching `initialize` or
  in-flight `waitForDiagnostics` requests, and matched responses must carry
  exactly one of `"result"` or an object `"error"`. Null-`id` JSON-RPC errors
  and known notifications missing `"params"` exit the worker non-zero.
  Server-to-client requests (carrying both `"id"` and `"method"`) receive
  JSON-RPC `-32601` (`method not supported`) and never resolve pending client
  waits. An `initialize` response carrying a non-null `"error"` exits the worker
  non-zero.
- **Blocking `lake setup-file`**: `textDocument/didOpen` sets
  `dependencyBuildMode = "never"`. By default, `krino-source-worker` requires
  `--lake-blocked-path`, verifies before spawning `lean --server` on every
  incarnation that the sentinel path does not exist, and exports `LAKE` to that
  path so `lean --server` skips `lake setup-file` and does not evaluate a
  workspace `lakefile.lean`. Setting `HostSourceSessionConfig::block_lake =
  false` passes the explicit test-only `--allow-lake-for-tests` flag for
  positive-control tests (missing both flags or supplying both exits non-zero).
- **Thread and progress settings**: `HostBackend` exports `LEAN_NUM_THREADS`
  from `JobBudget::parallelism`; `-Dserver.reportDelayMs=0` disables the
  server's 200 ms progress debounce so `$/lean/fileProgress` arrives promptly.
- **Per-incarnation blob directory (`blobs-inc-<job_id>/`)**:
  `SourceElabTransport` creates a private `0o700` sibling directory alongside
  `HostElabTransport`'s `inc-<job_id>/` in `begin_incarnation` (rejecting any
  pre-existing directory, file, or symlink at `blobs-inc-<job_id>/` so the blob
  directory never adopts pre-populated contents; `inc-<job_id>/` creation is
  managed by `krino-job`'s `HostElabTransport`, which currently accepts an
  existing directory) and cleans it on `finish_incarnation`, restart, close, and
  `Drop`. Cleanup errors from `blobs-inc-<job_id>/`, `inc-<job_id>/`, and root
  directory removal are recorded and returned from
  `SourceElabSession::cleanup_transport` and `HostSourceElabSession::close` (via
  `HostCloseReport { job_records, cleanup_errors }`) rather than silenced. Every
  blob is read via `krino_job::read_regular_file_bounded` without following
  symlinks and verified against its byte length and SHA-256 digest before use.
  Untrusted values echoed in descriptor/notification protocol errors or
  `Overflowed.method` are debug-escaped and truncated to `64` bytes; transport
  response/poll errors returned from `HostElabTransport` are debug-escaped and
  truncated to `256` bytes to prevent terminal control-sequence injection while
  keeping normal filenames and error kinds readable (an adversarial overlong
  filename can still cause the trailing error detail to be truncated). Assembled
  source text is stored as a separate raw UTF-8 file (`src-blob-<seq>.txt`, up
  to `MAX_ASSEMBLED_TEXT_BYTES = 4.25 MiB`) referenced by descriptor from
  `req-blob-<seq>.json` so multi-megabyte problems never hit the `1 MiB` JSON
  string parser limit. Settled per-request blobs are removed immediately, and
  response blobs are accepted only for in-flight request IDs with exact filename
  `resp-blob-<id>.json`. Verified response bodies are retained across
  `finish_incarnation` until `SourceElabSession::poll` drains `tracked_requests`
  so a `Completed` outcome always carries its verified JSON body even when the
  worker exits immediately after answering.
  - Frozen limits: `MAX_BLOB_FILES = 128`, `MAX_BLOB_TOTAL_BYTES = 16 MiB`,
    `MAX_NOTIFICATION_FILE_BYTES = 256 KiB`. `MAX_BLOB_FILES` and
    `MAX_BLOB_TOTAL_BYTES` are enforced on host-side writes (source and request
    blobs); worker-side notifications are bounded separately by the 64-file
    queue cap (plus up to 2 flushed deferred files and the fixed overflow
    sentinel) and `MAX_NOTIFICATION_FILE_BYTES`. Before writing any file,
    `apply_source_edit` checks `close_reason()` (returning
    `SourceSessionError::Session(ElabSessionError::Closed(_))` on a closed
    session) and checks the JSON-escaped `didOpen`/`didChange` frame size
    against `MAX_LSP_FRAME_BYTES` (`16 MiB`) so inputs dense with control
    characters (`\u00XX`, 6x expansion) return
    `SourceSessionError::BlobLimitExceeded` without affecting the session.
    Because `MAX_BLOB_TOTAL_BYTES` is `16 MiB`, submitting several near-`4 MiB`
    edits back-to-back while earlier requests have not yet settled also returns
    `SourceSessionError::BlobLimitExceeded` without closing the session; callers
    can retry once earlier requests settle and their blobs are cleaned up. When
    sizing host/worker memory budgets, account for worst-case untrusted JSON
    parse amplification (`~155.9 MiB` at `MAX_JSON_NODES = 262_144`, see
    [problem-format.md](problem-format.md)) plus worst-case whole-file
    diagnostic attribution (`~42 MiB` for 256 max-length unit IDs across
    `1,024` whole-file diagnostics).
  - **Coalescing, overflow, and error-latching guarantees**: Notification
    writes, overflow sentinels, and response writes in `krino-source-worker`
    never ignore I/O errors; any write failure exits the worker non-zero. Both
    `textDocument/publishDiagnostics` and `$/lean/fileProgress` are full-state
    snapshots (incremental diagnostics are not enabled); when pending
    notification files reach the 64-file cap, the worker coalesces newer
    notifications in memory (retaining the latest diagnostics and latest
    progress in arrival order), flushes deferred notifications as slots open,
    and flushes any remaining deferred notifications (at most 2 extra files,
    ignoring the 64-file cap) before writing any response so dense legitimate
    elaboration never drops final state or emits a queue overflow. Individual
    notifications exceeding `256 KiB` and cleanly framed inbound messages
    (`<= 16 MiB`) exceeding content limits (`MAX_JSON_DEPTH`,
    `MAX_JSON_STRING_BYTES`, or `MAX_JSON_NODES`; fixed sentinel
    `notif-overflow-frame.json`, `method: "lsp_frame_limit"`) emit
    `ServerNotification::Overflowed` while keeping the worker alive so a
    subsequent shorter edit recovers without reopening the session. Receiving
    **any** `ServerNotification::Overflowed` means diagnostics or progress for
    the active version may be incomplete, so callers must never mark that
    version `Elaborated`. On the host side, decoded notifications are queued as
    each file is read; if any notification file fails protocol or limit checks
    (including during `finish_incarnation`), the error is latched. Subsequent
    `poll` calls continue driving the underlying `JobLayer` (so budgets, cancel
    deadlines, and pending settlements still progress), returning a
    session-layer error first if `InteractiveElabSession::poll` fails and
    otherwise returning the latched notification error—while `apply_source_edit`
    and `cancel_request` also return the latched error—until `close`.
  - **Fatal worker exit vs. `lean --worker` crash**: Framing corruption
    (malformed header, frame length `> 16 MiB`, truncated EOF, invalid JSON
    syntax, malformed JSON-RPC response, null-`id` error, or missing `params`),
    `initialize` error, or worker file-write failure exits `krino-source-worker`
    non-zero. When an active worker terminates, `InteractiveElabSession` closes
    immediately with `SessionCloseReason::FatalWorkerExit(_)` (no automatic
    restart); the caller must explicitly open a new session. By contrast, if the
    child `lean --worker` crashes (for example due to a stack overflow) while
    the `lean --server` watchdog stays alive, Lean replies to the in-flight
    `waitForDiagnostics` request with a JSON-RPC error (`workerCrashed` or
    `workerExited`) and silently restarts `lean --worker` on the next
    `didChange` without emitting `IncrementalStateLost`. On the host,
    `SettledSourceResponse::outcome` is still `Completed` while `body["error"]`
    is non-null (`server_rpc_error()` is `Some(_)` and `is_completed_ok()` is
    `false`); callers must therefore inspect `server_rpc_error()` or
    `is_completed_ok()` rather than treating `Completed` as clean elaboration or
    intact incremental state.
- **Untrusted elaboration output and restricted-mode boundary**:
  - Both `inc-<job_id>/` and `blobs-inc-<job_id>/` are writable by the worker
    job user, so arbitrary Lean metaprograms running during elaboration can
    forge diagnostic, progress, and response blobs together with matching
    SHA-256 descriptors. Length and SHA-256 checks verify integrity against
    corruption or truncation only, **not** authenticity; every diagnostic,
    progress update, and response body returned by an interactive session is
    **untrusted elaboration output** and is never a proof-checking verdict.
  - Interactive `lean --server` sessions run arbitrary metaprograms during
    editing and do **not** run `krino-build`'s pre-elaboration syntax check (see
    [restricted-mode.md](../build/restricted-mode.md)). Opening an interactive
    session directly in restricted mode would therefore bypass that syntax
    check; restricted-mode interactive admission and isolation are not yet
    implemented.

## Incremental lookback isolation and cross-unit boundaries

As described in [problem-format.md](problem-format.md), `assemble_problem`
inserts `section _krino_hdr\nend _krino_hdr\n` after the header and
`section _krino_sep\nend _krino_sep\n` between units:

- Body edits, first-token edits, and leading-whitespace edits to unit `k` do not
  re-elaborate unit `k - 1` (`delta = 0`) while preserving `open`, `variable`,
  and `namespace` declarations across units.
- For body and first-token edits, `$/lean/fileProgress` starts at or after unit
  `k`'s virtual start byte. For leading-whitespace edits, Lean attaches leading
  whitespace to the immediately preceding `end _krino_sep` line (or
  `end _krino_hdr` for unit 1), strictly after unit `k - 1`'s end.
- Editing a middle unit in a 3-unit problem preserves unit 1 while downstream
  units re-elaborate as expected.
- Cross-unit edge cases settle cleanly and keep the session reusable on
  subsequent edits:
  - **Missing trailing newline** and **trailing `--` line comment without
    newline**: the assembler inserts a synthetic `\n` before
    `section _krino_sep`, so both units elaborate cleanly with zero non-silent
    diagnostics (because `initialize` declares `silentDiagnosticSupport`, Lean
    emits a silent severity-3 `"Goals accomplished!"` diagnostic for each proved
    theorem; silent diagnostics count toward the `256 KiB` per-notification
    limit at `~258 B` each, so a module exceeding `~1,015` proved theorems
    triggers `ServerNotification::Overflowed`).
  - **Unclosed block comment (`/-`)**: swallows the separator and following
    units; without a closing `-/` later in the file, Lean emits
    `unterminated comment` at EOF (attributed to the final unit) and following
    units are never elaborated. If a later unit contains `-/`, the comment
    closes there and swallows intervening declarations without error.
  - **Unclosed string literal (`"`)**: if no later `"` appears in subsequent
    units, Lean emits `unterminated string literal` at the opening quote
    (attributed to the offending unit) without consuming past the command, so
    column-0 recovery lands on `section _krino_sep` and subsequent units still
    elaborate. If a later unit contains `"`, the string closes there and
    swallows the separator and intervening declarations with zero non-silent
    diagnostics. Known incremental difference: if `u1` previously failed with
    `unterminated string literal` and only a later unit is edited to add `"`,
    Lean's two-command lookahead reuse rule keeps `u1`'s prior error snapshot
    while re-parsing from the opening quote and swallowing the later unit
    (editing `u1` or starting a fresh session matches from-scratch elaboration).
    Therefore, for both unclosed comments and unclosed strings (as well as
    `#exit`), absence of errors does **not** prove a unit was elaborated.
  - **Unclosed `section` / `namespace`**: Lean permits open scopes at
    end-of-input, and `section _krino_sep` / `end _krino_sep` closes only
    itself, so open `section` variables and `namespace` prefixes propagate into
    following units with zero non-silent diagnostics (matching single-file Lean
    semantics without guessing Lean syntax in Rust).
  - **`#exit`**: emits a severity-2 warning attributed to the unit containing
    `#exit` and halts elaboration as a terminal command, leaving subsequent
    units unelaborated.

## Three-tier cancellation semantics and defaults

`SourceElabSession` does not expose a bare version-advance method.
`apply_source_edit` checks `close_reason()` and pre-checks the JSON-escaped LSP
frame size, writes `src-blob-<seq>.txt` and `req-blob-<seq>.json` first,
atomically writes `blobs-inc-<job_id>/latest-source-version.txt`, and calls
`InteractiveElabSession::advance_versions` and `submit_request`. Failures before
`advance_versions` succeeds roll back written files and the version marker; if
`submit_request` fails after `advance_versions` succeeded, only the written
blobs are removed while the advanced version remains aligned with the session.
On the worker side, `krino-source-worker` polls host requests and cancellations
during both the `initialize` handshake loop and the main loop. Each poll lists
`cancel-*.txt` **before** reading `latest-source-version.txt` and **before**
listing `req-*.txt`, loads all listed requests, and only then applies the listed
cancellations:

- Because the host always updates `latest-source-version.txt` before
  `advance_versions` emits any superseding `cancel-*.txt`, reading the version
  marker after listing `cancel-*.txt` guarantees any superseding cancel observes
  the newer version.
- Because the host always writes `req-<id>.txt` before `cancel-<id>.txt`,
  listing `cancel-*.txt` before `req-*.txt` and applying cancellations after
  loading requests guarantees every listed `cancel-<id>.txt` finds its target in
  the pending queue or in-flight map (or the target already settled), preventing
  dropped cancellations during both handshake and steady-state polling.

1. **User cancel (queued or finishing within grace)**: if the request has not
   yet been forwarded to `lean --server` (including while the initial
   `initialize` handshake is still in progress), the worker immediately replies
   `status=cancelled`. Once `textDocument/waitForDiagnostics` has been forwarded
   to `lean --server`, the worker sends `$/cancelRequest` and waits for a real
   reply from Lean (never fabricating `cancelled` while elaboration is running).
   In Lean 4.37.1, `$/cancelRequest` on `waitForDiagnostics` does **not**
   interrupt in-progress elaboration (`handleWaitForDiagnostics` waits for
   remaining commands to finish before returning `requestCancelled`). Tier 1
   therefore preserves the worker process and incremental snapshots **only**
   when the request is still queued or when remaining elaboration finishes
   within `request_cancel_grace_ns`.
2. **Superseded by newer source edit (`apply_source_edit`)**: once the newer
   version's `textDocument/didChange` is sent to `lean --server`, the worker
   forwards `$/cancelRequest` (if not already sent) for every older in-flight
   wait (whether marked `superseded` or already `user_cancelled`) and
   immediately writes `status=cancelled` (meaning the worker is no longer
   waiting on the old request, not claiming that old elaboration stopped). If a
   superseding cancel is observed before the newer request file arrives—or if
   the superseding edit is itself cancelled while still queued—any remaining
   in-flight `superseded` wait is settled immediately with `$/cancelRequest` and
   `status=cancelled` when the pending queue is empty so it cannot trip
   `HungRequest`. Unchanged prefix commands reuse snapshots without triggering
   `HungRequest`; any lingering background elaboration thread remains bounded
   only by configured cgroup memory (when `memory_hard_bytes` is `Some(_)`) and
   worker lifetime budgets.
3. **Cancel grace exceeded (`HungRequest` teardown)**: because tier 1 never
   fabricates `cancelled`, any forwarded user cancel whose remaining elaboration
   exceeds `request_cancel_grace_ns`—whether due to uncooperative `IO` or normal
   slow elaboration—triggers `RestartReason::HungRequest`, tearing down the full
   process tree (`krino-source-worker`, `lean --server` watchdog, and `setsid`
   `lean --worker`) via `cgroup.kill` (`TeardownScope::ProcessTreeConfirmed`),
   settling cancelling requests as `Cancelled`/`Superseded` and any remaining
   active in-flight requests as `ElabRequestOutcome::LostToRestart`, emitting
   `ElabSessionNotice::IncrementalStateLost`, and starting a fresh incarnation
   up to `max_restarts`. Because the replacement worker starts with no open
   document, callers must re-submit the current problem via `apply_source_edit`
   after observing `IncrementalStateLost`.

Production defaults:

- `DEFAULT_REQUEST_CANCEL_GRACE_NS = 2_000_000_000` (`2 s`).
- `DEFAULT_MAX_RESTARTS = 3` (cumulative per session, never resets). Each tier 3
  `HungRequest` teardown consumes one restart; on the 4th cumulative restart,
  `InteractiveElabSession` permanently closes with
  `SessionCloseReason::RestartLimitExceeded`, and callers should report the
  loss of incremental state to the user and explicitly open a new session if
  desired.
