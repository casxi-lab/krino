//! Pure-core parallel live-job quota decorator wrapping any [`JobBackend`].

#![forbid(unsafe_code)]

use std::collections::{BTreeSet, VecDeque};
use std::error::Error;
use std::fmt;

use crate::port::{BackendEvent, BackendJobRequest, JobBackend};
use crate::role::ExecutionMode;
use crate::types::JobId;

/// Validation error returned when constructing [`QuotaConfig`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum QuotaError {
    /// Configured maximum live-job quota was zero.
    ZeroQuota,
}

impl fmt::Display for QuotaError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::ZeroQuota => f.write_str("parallel job quota must be at least 1"),
        }
    }
}

impl Error for QuotaError {}

/// Validated parallel live-job quota configuration (`max_live >= 1`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct QuotaConfig {
    max_live: usize,
}

impl QuotaConfig {
    /// Creates a quota configuration allowing up to `max_live` simultaneously
    /// live backend jobs (`max_live >= 1`).
    pub const fn new(max_live: usize) -> Result<Self, QuotaError> {
        if max_live == 0 {
            return Err(QuotaError::ZeroQuota);
        }
        Ok(Self { max_live })
    }

    /// Returns the configured maximum number of simultaneously live jobs.
    pub const fn max_live(self) -> usize {
        self.max_live
    }
}

/// [`JobBackend`] decorator enforcing an upper bound on simultaneously live
/// leaf jobs while preserving full [`crate::JobLayer`] lifecycle semantics for
/// queued jobs.
///
/// Jobs submitted when `live_count() == max_live()` remain queued inside
/// `QuotaBackend` with real [`JobId`]s in [`crate::JobLayer`]. Queued jobs
/// honor cancellation, version superseding, and submission-based
/// [`crate::JobBudget::time_limit_ns`] deadlines with zero inner backend
/// spawns.
///
/// # Interactive elaboration session quota policy
///
/// An interactive elaboration session worker
/// ([`crate::InteractiveElabSession`]) is a real leaf job and occupies one live
/// quota slot whenever it runs under `QuotaBackend`. Therefore, when
/// `max_live == 1`, other jobs submitted while an interactive session is active
/// wait in `Queued` until the interactive session closes (only jobs carrying a
/// [`crate::JobBudget::time_limit_ns`] have a bounded wait), while still
/// honoring cancellation, version superseding, and submission-based time
/// limits. If an interactive session restarts its worker, the replacement
/// worker queues at the back of the FIFO queue.
///
/// # Unconfirmed host teardown
///
/// When a host backend reports a terminal event with unconfirmed teardown
/// (`TeardownScope::Unconfirmed`), `QuotaBackend` still releases the logical
/// quota slot upon observing the terminal event. Live OS processes may
/// therefore transiently exceed `max_live`; the host backend does not claim to
/// prevent OS over-subscription after unconfirmed teardown. Similarly, when
/// `stop_queued` targets an already-dispatched job, the host backend emits no
/// separate terminal event, so the logical quota slot is released immediately
/// inside `stop_queued` even if host teardown was not confirmed.
#[derive(Debug)]
pub struct QuotaBackend<B: JobBackend> {
    inner: B,
    max_live: usize,
    live: BTreeSet<JobId>,
    queued: VecDeque<BackendJobRequest>,
    pending_events: VecDeque<BackendEvent>,
    max_observed_live: usize,
    shut_down: bool,
}

impl<B: JobBackend> QuotaBackend<B> {
    /// Wraps `inner` with the parallel live-job ceiling from `config`.
    pub fn new(inner: B, config: QuotaConfig) -> Self {
        Self {
            inner,
            max_live: config.max_live(),
            live: BTreeSet::new(),
            queued: VecDeque::new(),
            pending_events: VecDeque::new(),
            max_observed_live: 0,
            shut_down: false,
        }
    }

    /// Returns a shared reference to the wrapped backend.
    pub const fn inner(&self) -> &B {
        &self.inner
    }

    /// Returns a mutable reference to the wrapped backend.
    pub fn inner_mut(&mut self) -> &mut B {
        &mut self.inner
    }

    /// Returns the configured maximum number of simultaneously live jobs.
    pub const fn max_live(&self) -> usize {
        self.max_live
    }

    /// Returns the current number of live jobs dispatched to the inner backend.
    pub fn live_count(&self) -> usize {
        self.live.len()
    }

    /// Returns the current number of jobs waiting in the quota queue.
    pub fn queued_count(&self) -> usize {
        self.queued.len()
    }

    /// Returns the peak number of simultaneously live jobs observed so far.
    pub const fn max_observed_live(&self) -> usize {
        self.max_observed_live
    }

    /// Returns `true` if `id` is currently waiting in the quota queue.
    pub fn is_queued(&self, id: JobId) -> bool {
        self.queued.iter().any(|req| req.id == id)
    }

    /// Returns `true` if `id` is currently occupying a live quota slot.
    pub fn is_live(&self, id: JobId) -> bool {
        self.live.contains(&id)
    }

    fn dispatch_waiting(&mut self) {
        if self.shut_down {
            return;
        }
        while self.live.len() < self.max_live {
            let Some(req) = self.queued.pop_front() else {
                break;
            };
            self.live.insert(req.id);
            if self.live.len() > self.max_observed_live {
                self.max_observed_live = self.live.len();
            }
            self.inner.submit(req);
        }
    }

    const fn is_terminal_event(event: &BackendEvent) -> bool {
        matches!(
            event,
            BackendEvent::Finished { .. }
                | BackendEvent::ForcedKill(_)
                | BackendEvent::KernelOomKilled(_)
        )
    }

    fn observe_inner_event(&mut self, event: BackendEvent) -> BackendEvent {
        if Self::is_terminal_event(&event) && self.live.remove(&event.job_id()) {
            self.dispatch_waiting();
        }
        event
    }

    fn remove_queued(&mut self, id: JobId) -> bool {
        if let Some(pos) = self.queued.iter().position(|req| req.id == id) {
            self.queued.remove(pos);
            true
        } else {
            false
        }
    }
}

impl<B: JobBackend> JobBackend for QuotaBackend<B> {
    fn execution_mode(&self) -> ExecutionMode {
        self.inner.execution_mode()
    }

    fn submit(&mut self, request: BackendJobRequest) {
        if self.shut_down {
            self.pending_events
                .push_back(BackendEvent::ForcedKill(request.id));
            return;
        }
        if self.live.len() < self.max_live && self.queued.is_empty() {
            self.live.insert(request.id);
            if self.live.len() > self.max_observed_live {
                self.max_observed_live = self.live.len();
            }
            self.inner.submit(request);
        } else {
            self.queued.push_back(request);
        }
    }

    fn request_cooperative_stop(&mut self, id: JobId) {
        self.inner.request_cooperative_stop(id);
    }

    fn force_kill(&mut self, id: JobId) {
        if self.remove_queued(id) {
            self.pending_events.push_back(BackendEvent::ForcedKill(id));
        } else {
            self.inner.force_kill(id);
        }
    }

    fn stop_queued(&mut self, id: JobId) {
        if self.remove_queued(id) {
            return;
        }
        self.live.remove(&id);
        self.inner.stop_queued(id);
    }

    fn try_next_event(&mut self) -> Option<BackendEvent> {
        if let Some(event) = self.pending_events.pop_front() {
            return Some(event);
        }
        self.dispatch_waiting();
        self.inner
            .try_next_event()
            .map(|event| self.observe_inner_event(event))
    }

    fn wait_next_event(&mut self, deadline_ns: Option<u64>) -> Option<BackendEvent> {
        if let Some(event) = self.pending_events.pop_front() {
            return Some(event);
        }
        self.dispatch_waiting();
        self.inner
            .wait_next_event(deadline_ns)
            .map(|event| self.observe_inner_event(event))
    }

    fn shutdown(&mut self) {
        self.shut_down = true;
        while let Some(req) = self.queued.pop_front() {
            self.pending_events
                .push_back(BackendEvent::ForcedKill(req.id));
        }
        self.live.clear();
        self.inner.shutdown();
    }
}
