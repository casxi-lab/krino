//! Lean runtime panic policies, full-stream panic-prefix table, and
//! [`PanicCount`] derived from [`krino_job::StreamSnapshot`].

#![forbid(unsafe_code)]

use std::fmt;

use krino_job::StreamSnapshot;

/// Policy governing how a managed Lean program run handles runtime panics.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum PanicPolicy {
    /// Default Lean behavior: print the panic message to stderr and continue
    /// returning the type's `Inhabited` default value (`LEAN_ABORT_ON_PANIC`
    /// is not set). Note that `Promise.result!` (`src/runtime/io.cpp:1858-1868`)
    /// blocks indefinitely after printing its panic line under `Continue` until
    /// a budget or cancellation stops the process.
    #[default]
    Continue,
    /// Set `LEAN_ABORT_ON_PANIC=1` so the first panic aborts the process with
    /// `SIGABRT`.
    Terminate,
}

impl PanicPolicy {
    /// Returns the canonical lowercase string label for this policy.
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Continue => "continue",
            Self::Terminate => "terminate",
        }
    }
}

impl fmt::Display for PanicPolicy {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// Full-stream panic count observed on a program's standard error.
///
/// `complete` depends strictly on whether stderr reached explicit EOF
/// (`StreamSnapshot::eof_reached`), independent of whether the process exited
/// normally or terminated by signal (such as `SIGABRT` under
/// [`PanicPolicy::Terminate`]).
///
/// Counting limitations: direct `panic "text"` calls without a fixed prefix are
/// not counted; user stderr lines starting with a matching prefix are
/// over-counted; a panic emitted without a preceding newline is missed; and if
/// a user program redirects stderr via `IO.setStderr`, non-fatal `io_eprintln`
/// panics bypass process fd 2 and are not counted even when `complete == true`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct PanicCount {
    /// Total raw stderr lines starting with any prefix in [`LEAN_PANIC_PREFIXES`].
    pub count: u64,
    /// `true` iff stderr drained to explicit EOF (`eof_reached`).
    pub complete: bool,
}

impl PanicCount {
    /// Derives a [`PanicCount`] from a stderr [`StreamSnapshot`] configured
    /// with [`lean_panic_prefix_vecs`].
    pub const fn from_stderr_snapshot(snapshot: &StreamSnapshot) -> Self {
        Self {
            count: snapshot.line_prefix_total,
            complete: snapshot.eof_reached,
        }
    }
}

/// Exact raw-byte stderr line prefixes emitted by Lean 4.37.1
/// (`6be762c4573d467cf3159beda61a8e74cc269a36`) across `src/Init/Util.lean`
/// and `src/runtime/` (`lean_panic` / `lean_panic_fn` call sites).
///
/// Re-verify against `src/Init/Util.lean` and `src/runtime/` whenever the
/// pinned Lean toolchain version changes.
pub const LEAN_PANIC_PREFIXES: &[&[u8]] = &[
    // src/Init/Util.lean:51,71 (`mkPanicMessage`, `mkPanicMessageWithDecl`)
    b"PANIC at ",
    // src/runtime/object.cpp:530,535 (`lean_array_get_panic`, `lean_array_set_panic`)
    b"Error: index out of bounds",
    // src/runtime/object.cpp:2438 (`lean_string_utf8_get_panic`)
    b"Error: invalid `String.Pos` at `String.get!`",
    // src/runtime/io.cpp:1863 (`lean_option_get_or_block`)
    b"PANIC: Promise.result!: ",
    // src/runtime/object.cpp:1055 (`Task.get` from `(sync := true)` task)
    b"`Task.get` called from a `(sync := true)` task",
];

/// Returns [`LEAN_PANIC_PREFIXES`] as owned byte vectors suitable for
/// [`krino_job::OutputPipeline::set_stream_line_prefixes`].
pub fn lean_panic_prefix_vecs() -> Vec<Vec<u8>> {
    LEAN_PANIC_PREFIXES.iter().map(|p| p.to_vec()).collect()
}
