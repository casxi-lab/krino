# Interactive Lean Elaboration Sessions

`krino-source` runs long-lived interactive `lean --server` sessions through
`krino-source-worker` under `krino-job`'s `InteractiveElabSession`,
`QuotaBackend`, and Linux `HostBackend`. For the on-disk `problem.toml` format,
virtual-module assembly, diagnostic attribution, and JSON/LSP framing caps, see
[problem-format.md](problem-format.md).

## Worker architecture and security boundaries

- **Managed process lifecycle**: `HostSourceElabSession` (and `SourceElabSession`
  over a shared caller-owned `JobLayer`) launches `krino-source-worker` as a
  `Compile` (`ExecRight::None`) worker with mandatory
  `CgroupPolicy::RequireSystemdUserScope` (`cgroup v2` delegated user scope).
  Host runs execute in `ExecutionMode::HostSimulated` and never emit
  proof-checking verdicts.
- **Worker threads and I/O bounds**: `krino-source-worker` reads `lean --server`
  stdout on a dedicated LSP reader thread and drains stderr continuously on a
  second dedicated thread capped at `64 KiB` (`MAX_SERVER_STDERR_BYTES`) so
  inbound LSP reads do not stall the main loop (on error exit, the worker waits
  at most `500 ms` for the stderr thread to finish so a lingering descendant
  holding stderr open cannot stall worker exit, then attaches an escaped,
  truncated snippet; clean shutdown returns without waiting). Writes to
  `lean --server` stdin can still block if the child stops reading its pipe,
  bounded by `request_cancel_grace_ns` (`HungRequest` teardown). The
  `mpsc::channel` from the reader thread to the main loop has no message-count
  cap; its memory growth is bounded by the worker's cgroup memory budget.
- **JSON-RPC message classification**: Only frames carrying `"id"` without
  `"method"` are treated as JSON-RPC responses matching `initialize` or
  in-flight `waitForDiagnostics` requests. Server-to-client requests (carrying
  both `"id"` and `"method"`) receive JSON-RPC `-32601` (`method not
  supported`) and never resolve pending client waits. An `initialize` response
  carrying a non-null `"error"` exits the worker non-zero.
- **Blocking `lake setup-file`**: `textDocument/didOpen` sets
  `dependencyBuildMode = "never"`, and `krino-source-worker` sets `LAKE` to a
  nonexistent path inside the private session root so `lean --server` never
  spawns `lake` or evaluates a workspace `lakefile.lean`.
- **Thread and progress settings**: `HostBackend` exports `LEAN_NUM_THREADS`
  from `JobBudget::parallelism`; `-Dserver.reportDelayMs=0` disables the
  server's 200 ms progress debounce so `$/lean/fileProgress` arrives promptly.
- **Per-incarnation blob directory (`blobs-inc-<job_id>/`)**:
  `SourceElabTransport` creates a private `0o700` sibling directory alongside
  `HostElabTransport`'s `inc-<job_id>/` in `begin_incarnation` and cleans it on
  `finish_incarnation`, restart, close, and `Drop` (recording cleanup errors
  rather than silencing them). Every blob is read via
  `krino_job::read_regular_file_bounded` without following symlinks and verified
  against its byte length and SHA-256 digest before use. Assembled source text
  is stored as a separate raw UTF-8 file (`src-blob-<seq>.txt`, up to
  `MAX_ASSEMBLED_TEXT_BYTES = 4.25 MiB`) referenced by descriptor from
  `req-blob-<seq>.json` so multi-megabyte problems never hit the `1 MiB` JSON
  string parser limit. Settled per-request blobs are removed immediately, and
  response blobs are accepted only for in-flight request IDs with exact filename
  `resp-blob-<id>.json`. Verified response bodies are retained across
  `finish_incarnation` until `SourceElabSession::poll` drains `tracked_requests`
  so a `Completed` outcome always carries its verified JSON body even when the
  worker exits immediately after answering.
  - Frozen limits: `MAX_BLOB_FILES = 128`, `MAX_BLOB_TOTAL_BYTES = 16 MiB`,
    `MAX_NOTIFICATION_FILE_BYTES = 256 KiB`. Before writing any file,
    `apply_source_edit` checks the JSON-escaped `didOpen`/`didChange` frame size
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
    (including during `finish_incarnation`), the error is latched and every
    subsequent `poll`, `apply_source_edit`, and `cancel_request` returns the
    same error until `close`.
  - **Fatal worker exit (no auto-restart)**: Framing corruption (malformed
    header, frame length `> 16 MiB`, truncated EOF, invalid JSON syntax),
    `initialize` error, or worker file-write failure exits `krino-source-worker`
    non-zero. When an active worker terminates, `InteractiveElabSession` closes
    immediately with `SessionCloseReason::FatalWorkerExit(_)` (no automatic
    restart); the caller must explicitly open a new session.
- **Restricted-mode note**: interactive `lean --server` elaboration runs
  arbitrary metaprograms during editing and is not a checking verdict. Admission
  and isolation policy for restricted-mode interactive editing is handled
  separately in the subsequent restricted-mode task.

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
`apply_source_edit` pre-checks the JSON-escaped LSP frame size, writes
`src-blob-<seq>.txt` and `req-blob-<seq>.json` first, atomically writes
`blobs-inc-<job_id>/latest-source-version.txt`, and calls
`InteractiveElabSession::advance_versions` and `submit_request`. Failures before
`advance_versions` succeeds roll back written files and the version marker; if
`submit_request` fails after `advance_versions` succeeded, only the written
blobs are removed while the advanced version remains aligned with the session.
On the worker side, `krino-source-worker` lists `cancel-*.txt` **before**
reading `latest-source-version.txt`: because the host always updates the version
marker before `advance_versions` emits any superseding `cancel-*.txt`, any
superseding cancel observed by the worker is guaranteed to read the newer
version, cleanly separating explicit user cancellation from version superseding
without races:

1. **User cancel (queued or responsive)**: if the request has not been forwarded
   to `lean --server`, the worker immediately replies `status=cancelled`. Once
   forwarded, the worker sends `$/cancelRequest` and waits for a real reply from
   Lean (never fabricating `cancelled` while elaboration is blocked). The worker
   process stays alive and preserves incremental snapshots.
2. **Superseded by newer source edit (`apply_source_edit`)**: once the newer
   version's `textDocument/didChange` is sent to `lean --server`, the worker
   forwards `$/cancelRequest` for the older wait and immediately writes
   `status=cancelled` for the superseded request (meaning the worker is no
   longer waiting on the old request, not claiming that uncooperative old
   elaboration stopped). Unchanged prefix commands reuse snapshots without
   triggering `HungRequest`; any uncooperative background elaboration thread
   (e.g., `IO.sleep`) remains bounded by the worker's cgroup memory and lifetime
   budgets.
3. **Hung user cancel (uncooperative elaboration)**: because tier 1 never
   fabricates `cancelled`, exceeding `request_cancel_grace_ns` triggers
   `RestartReason::HungRequest`, tearing down the full process tree
   (`krino-source-worker`, `lean --server` watchdog, and `setsid`
   `lean --worker`) via `cgroup.kill` (`TeardownScope::ProcessTreeConfirmed`),
   emitting `ElabSessionNotice::IncrementalStateLost`, and starting a fresh
   incarnation up to `max_restarts`. Because the replacement worker starts with
   no open document, callers must re-submit the current problem via
   `apply_source_edit` after observing `IncrementalStateLost`.

Production defaults:

- `DEFAULT_REQUEST_CANCEL_GRACE_NS = 2_000_000_000` (`2 s`).
- `DEFAULT_MAX_RESTARTS = 3` (cumulative per session, never resets).
  Force-stopping an uncooperative elaboration via tier 3 consumes one restart;
  once exhausted, `InteractiveElabSession` permanently closes with
  `SessionCloseReason::RestartLimitExceeded`, and callers should report the
  loss of incremental state to the user and explicitly open a new session if
  desired.
