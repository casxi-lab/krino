//! Host process backend, budget derivation, and Linux cgroup v2 enforcement.

#![deny(unsafe_code)]

pub mod budget;
#[cfg(target_os = "linux")]
pub mod cgroup;
#[cfg(target_os = "linux")]
mod linux;
#[cfg(target_os = "linux")]
pub(crate) mod sys;

pub use budget::{HostJobRecord, MemoryEnforcement, StopTimeline, TeardownScope, WorkerBudgetEnv};
#[cfg(target_os = "linux")]
pub use cgroup::{CgroupPolicy, HostError};
#[cfg(target_os = "linux")]
pub use linux::{HostBackend, HostBackendConfig, HostCommandSpec};
#[cfg(target_os = "linux")]
#[doc(hidden)]
pub use sys::reap_adopted_child_if_owned;
