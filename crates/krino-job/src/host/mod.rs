//! Host process backend, budget derivation, sideband reporting, private scratch
//! handling, and Linux cgroup v2 enforcement.

#![deny(unsafe_code)]

pub mod budget;
#[cfg(target_os = "linux")]
pub mod cgroup;
#[cfg(target_os = "linux")]
mod linux;
pub mod report;
pub mod scratch;
pub mod session_io;
#[cfg(target_os = "linux")]
pub(crate) mod sys;

pub use budget::{
    HostJobRecord, HostMonotonicClock, MAX_INITIAL_STDIN_BYTES, MemoryEnforcement, ScratchCleanup,
    StopTimeline, TeardownScope, WorkerBudgetEnv,
};
#[cfg(target_os = "linux")]
pub use cgroup::{CgroupPolicy, HostError};
#[cfg(target_os = "linux")]
pub use linux::{HostBackend, HostBackendConfig, HostCommandSpec};
pub use report::{
    DEFAULT_MAX_EXPORT_BYTES, FinalReportKind, HandoffReport, MAX_REPORT_BYTES, REPORT_FILE_ENV,
    format_digest_hex, parse_digest_hex,
};
pub use scratch::{BoundedReadError, HandoffDir, read_regular_file_bounded};
pub use session_io::{
    HostElabTransport, MAX_ELAB_RESPONSE_BYTES, MAX_ELAB_RESPONSES_PER_POLL, MAX_ELAB_SCAN_ENTRIES,
};
#[cfg(target_os = "linux")]
#[doc(hidden)]
pub use sys::reap_adopted_child_if_owned;
