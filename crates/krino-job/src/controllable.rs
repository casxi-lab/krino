//! Deterministic in-memory clock and controllable backend for contract testing.

#![forbid(unsafe_code)]

use std::collections::{BTreeSet, VecDeque};
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};

use crate::port::{BackendEvent, BackendJobRequest, JobBackend, JobClock};
use crate::role::ExecutionMode;
use crate::types::JobId;

/// Monotonic injected clock backed by a shared atomic nanosecond counter.
#[derive(Clone, Debug)]
pub struct ManualClock {
    now: Arc<AtomicU64>,
}

impl Default for ManualClock {
    fn default() -> Self {
        Self::new(0)
    }
}

impl ManualClock {
    /// Creates a manual clock starting at `initial_ns`.
    pub fn new(initial_ns: u64) -> Self {
        Self {
            now: Arc::new(AtomicU64::new(initial_ns)),
        }
    }

    /// Advances the clock monotonically by `delta_ns` and returns the new value.
    pub fn advance_ns(&self, delta_ns: u64) -> u64 {
        self.now
            .try_update(Ordering::SeqCst, Ordering::SeqCst, |cur| {
                Some(cur.saturating_add(delta_ns))
            })
            .map_or_else(|v| v, |prev| prev.saturating_add(delta_ns))
    }

    /// Reads the current timestamp without advancing it.
    pub fn current_ns(&self) -> u64 {
        self.now.load(Ordering::SeqCst)
    }
}

impl JobClock for ManualClock {
    fn now_ns(&mut self) -> u64 {
        self.current_ns()
    }

    fn fork(&self) -> Box<dyn JobClock> {
        Box::new(self.clone())
    }
}

/// Deterministic, scriptable [`JobBackend`] recording coordinator commands and
/// delivering injected [`BackendEvent`] values.
#[derive(Debug, Default)]
pub struct ControllableBackend {
    submitted: Vec<BackendJobRequest>,
    cooperative_stops: Vec<JobId>,
    force_kills: Vec<JobId>,
    stopped_queued: Vec<JobId>,
    active_jobs: BTreeSet<JobId>,
    last_wait_deadline: Option<Option<u64>>,
    shutdown_called: bool,
    events: VecDeque<BackendEvent>,
}

impl ControllableBackend {
    /// Creates an empty controllable backend.
    pub fn new() -> Self {
        Self::default()
    }

    /// Enqueues a backend event to be delivered on the next poll or wait.
    pub fn push_event(&mut self, event: BackendEvent) {
        match event {
            BackendEvent::Finished { job, .. }
            | BackendEvent::ForcedKill(job)
            | BackendEvent::KernelOomKilled(job) => {
                self.active_jobs.remove(&job);
            }
            BackendEvent::Started(_)
            | BackendEvent::StageDone { .. }
            | BackendEvent::BudgetExceeded { .. }
            | BackendEvent::GraceExpired(_)
            | BackendEvent::LateMessage(_) => {}
        }
        self.events.push_back(event);
    }

    /// Returns all job requests submitted to this backend in order.
    pub fn submitted(&self) -> &[BackendJobRequest] {
        &self.submitted
    }

    /// Returns all job identifiers that received a cooperative stop request.
    pub fn cooperative_stops(&self) -> &[JobId] {
        &self.cooperative_stops
    }

    /// Returns all job identifiers that received a forced kill request.
    pub fn force_kills(&self) -> &[JobId] {
        &self.force_kills
    }

    /// Returns all queued job identifiers stopped before starting.
    pub fn stopped_queued(&self) -> &[JobId] {
        &self.stopped_queued
    }

    /// Returns the deadline passed to the most recent
    /// [`JobBackend::wait_next_event`] call, if any.
    pub const fn last_wait_deadline(&self) -> Option<Option<u64>> {
        self.last_wait_deadline
    }

    /// Returns `true` if [`JobBackend::shutdown`] has been called.
    pub const fn is_shutdown(&self) -> bool {
        self.shutdown_called
    }
}

impl JobBackend for ControllableBackend {
    fn execution_mode(&self) -> ExecutionMode {
        ExecutionMode::HostSimulated
    }

    fn submit(&mut self, request: BackendJobRequest) {
        self.active_jobs.insert(request.id);
        self.submitted.push(request);
    }

    fn request_cooperative_stop(&mut self, id: JobId) {
        self.cooperative_stops.push(id);
    }

    fn force_kill(&mut self, id: JobId) {
        self.force_kills.push(id);
    }

    fn stop_queued(&mut self, id: JobId) {
        self.active_jobs.remove(&id);
        self.stopped_queued.push(id);
    }

    fn try_next_event(&mut self) -> Option<BackendEvent> {
        self.events.pop_front()
    }

    fn wait_next_event(&mut self, deadline_ns: Option<u64>) -> Option<BackendEvent> {
        self.last_wait_deadline = Some(deadline_ns);
        self.events.pop_front()
    }

    fn shutdown(&mut self) {
        self.shutdown_called = true;
        let remaining = std::mem::take(&mut self.active_jobs);
        for id in remaining {
            self.events.push_back(BackendEvent::ForcedKill(id));
        }
    }
}
