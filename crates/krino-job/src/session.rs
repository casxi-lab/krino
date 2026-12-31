//! Path-free interactive elaboration session controller over [`JobLayer`].
//!
//! Manages one long-lived compile worker incarnation on a dedicated internal
//! [`SessionId`] separate from the caller's user session:
//!
//! - Source-only version advances supersede normal jobs on the user session
//!   while keeping the interactive worker incarnation alive, cancelling only
//!   stale in-flight requests and dropping late stale responses.
//! - Environment or settings version changes recycle the worker incarnation
//!   after observing its single terminal state and emit
//!   [`ElabSessionNotice::IncrementalStateLost`].
//! - Per-request cancellations use the injected [`JobClock`] and arm only once
//!   the worker job is `Running`. The worker must answer cancellation within
//!   `request_cancel_grace_ns` (including for requests it has not started
//!   processing yet); failing to do so counts as a hung request
//!   ([`RestartReason::HungRequest`]), aborts all other concurrently in-flight
//!   requests as [`ElabRequestOutcome::LostToRestart`], and triggers worker
//!   teardown with bounded automatic restart up to the cumulative,
//!   non-resetting session-wide [`ElabSessionConfig::max_restarts`] cap.
//! - [`ElabSessionConfig::worker_budget`] limits (`time_limit_ns` and
//!   `max_output_bytes`) apply to the entire lifetime of each worker
//!   incarnation. Whether a hung-request teardown exited cooperatively or
//!   required forced kill is recorded on [`TerminalState::is_forced`] in
//!   [`InteractiveElabSession::terminated_workers`].

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, VecDeque};
use std::error::Error;
use std::fmt;
use std::num::NonZeroU64;

use crate::layer::{JobLayer, LayerSubmitError};
use crate::port::{JobBackend, JobBudget, JobClock, SessionPort, SnapshotDigest};
use crate::role::{CompileRoleConfig, WorkerRoleConfig};
use crate::types::{
    CancelCount, CancelReason, JobId, JobPhase, JobSpec, SessionId, SubmitError, TerminalState,
    Versions,
};

/// Maximum size in bytes allowed for a single interactive elaboration request payload.
pub const MAX_ELAB_REQUEST_PAYLOAD_BYTES: usize = 64 * 1024;

/// Maximum number of concurrently in-flight interactive elaboration requests.
///
/// Bounded so that host filesystem transports (`HostElabTransport`) stay
/// strictly within `MAX_ELAB_RESPONSES_PER_POLL` (64) and
/// `MAX_ELAB_SCAN_ENTRIES` (256): at most 64 `req-*.txt`, 64 `cancel-*.txt`,
/// and 64 `resp-*.txt` files (192 final files) plus `shutdown.txt` and
/// transient `.tmp` staging files.
///
/// Cancelling and superseded requests remain counted against this cap until
/// they settle. When the worker job is `Queued`, rapid edits that reach 64
/// unresolved requests cause further submissions to return
/// [`ElabSessionError::InFlightLimitReached`] until the worker starts and
/// settles cancellations (or the incarnation restarts/closes); callers should
/// coalesce edits while queued.
pub const MAX_ELAB_IN_FLIGHT_REQUESTS: usize = 64;

/// Monotonic per-session identifier for an interactive elaboration request.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ElabRequestId(NonZeroU64);

impl ElabRequestId {
    /// Creates a request identifier from a non-zero numeric value.
    pub const fn new(value: u64) -> Option<Self> {
        match NonZeroU64::new(value) {
            Some(nz) => Some(Self(nz)),
            None => None,
        }
    }

    /// Returns the underlying non-zero numeric value.
    pub const fn get(self) -> u64 {
        self.0.get()
    }
}

impl fmt::Display for ElabRequestId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "elab-req-{}", self.0)
    }
}

/// Request delivered to the active interactive elaboration worker incarnation.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct ElabRequest {
    /// Unique per-session request identifier.
    pub id: ElabRequestId,
    /// Source version bound to the request at submission time.
    pub source_version: u64,
    /// Request payload carried across the transport.
    pub payload: String,
}

/// Typed payload of a worker response frame.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum ElabResponseKind {
    /// Worker completed elaboration for the request.
    Ok {
        /// Result payload produced by the worker.
        payload: String,
        /// Optional worker OS process identifier.
        worker_pid: Option<u32>,
        /// Monotonic per-incarnation incremental counter maintained by the worker.
        incremental_seq: u64,
    },
    /// Worker acknowledged per-request cancellation without exiting.
    Cancelled,
    /// Transport or worker emitted a malformed or unsafe protocol frame.
    ProtocolError(String),
}

/// Response frame received from an [`ElabTransport`].
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct ElabResponse {
    /// Target request identifier.
    pub id: ElabRequestId,
    /// Source version echoed by the worker for stale-response filtering.
    pub source_version: u64,
    /// Typed response payload or protocol error.
    pub kind: ElabResponseKind,
}

/// Final outcome recorded for an interactive elaboration request.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum ElabRequestOutcome {
    /// Request completed against the current source version.
    Completed {
        /// Source version against which the result was computed.
        source_version: u64,
        /// Result payload produced by the worker.
        payload: String,
        /// Optional worker OS process identifier.
        worker_pid: Option<u32>,
        /// Monotonic per-incarnation incremental counter maintained by the worker.
        incremental_seq: u64,
    },
    /// Request was cancelled by the caller or session close.
    Cancelled,
    /// Request was superseded by a newer source version.
    Superseded,
    /// Request failed due to fatal worker exit or protocol/transport error.
    Failed(String),
    /// Request was aborted because the worker incarnation restarted.
    LostToRestart,
}

/// Reason an interactive elaboration worker incarnation was replaced.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum RestartReason {
    /// Environment or settings version changed.
    EnvOrSettingsChanged,
    /// A cancelling request exceeded `request_cancel_grace_ns` and triggered
    /// worker teardown. If the worker exited cooperatively on stop signal, no
    /// forced kill occurred; forced vs cooperative termination is recorded on
    /// [`TerminalState::is_forced`] in
    /// [`InteractiveElabSession::terminated_workers`].
    HungRequest,
}

/// Reason an [`InteractiveElabSession`] permanently closed.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum SessionCloseReason {
    /// Explicit close requested by the user.
    UserStopped,
    /// Unexpected worker terminal state observed while active.
    FatalWorkerExit(TerminalState),
    /// Transport I/O or protocol framing error forced session teardown (the
    /// worker's actual terminal state is recorded in
    /// [`InteractiveElabSession::terminated_workers`]).
    ProtocolError,
    /// Submitting or preparing a replacement worker incarnation failed.
    LaunchFailed,
    /// Cumulative hung-request restarts reached [`ElabSessionConfig::max_restarts`].
    RestartLimitExceeded,
    /// Underlying [`JobLayer`] was shut down.
    Shutdown,
}

/// Lifecycle notice emitted by [`InteractiveElabSession`].
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum ElabSessionNotice {
    /// Worker incarnation restarted (or could not be replaced because the
    /// restart cap was reached or launching the replacement failed), resetting
    /// in-worker state.
    IncrementalStateLost {
        /// Terminated worker job identifier.
        old_job: JobId,
        /// Replacement worker job identifier, or `None` when the restart limit
        /// was reached ([`SessionCloseReason::RestartLimitExceeded`]) or
        /// launching/preparing the replacement failed
        /// ([`SessionCloseReason::LaunchFailed`]).
        new_job: Option<JobId>,
        /// Cause of the incarnation loss.
        reason: RestartReason,
        /// Cumulative count of hung-request restarts performed across the session.
        restart_count: u32,
    },
    /// A stale or post-cancel response was dropped before delivery.
    StaleResponseDropped {
        /// Request identifier from the dropped response.
        request: ElabRequestId,
        /// Source version carried by the dropped response.
        response_source_version: u64,
        /// Session's current source version when the response arrived.
        current_source_version: u64,
    },
    /// Session permanently closed.
    SessionClosed {
        /// Reason the session closed.
        reason: SessionCloseReason,
    },
}

/// Configuration for [`InteractiveElabSession`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ElabSessionConfig {
    /// Resource budget applied to the entire lifetime of each worker incarnation
    /// (`time_limit_ns` and `max_output_bytes` span the full incarnation).
    pub worker_budget: JobBudget,
    /// Logical-clock grace window in nanoseconds (armed once the worker is
    /// `Running`) within which the worker must answer per-request cancellation,
    /// including for requests it has not started processing yet.
    pub request_cancel_grace_ns: u64,
    /// Cumulative session-wide limit on automatic hung-request restarts (never
    /// resets).
    pub max_restarts: u32,
    /// Immutable input snapshot digest bound to each worker incarnation.
    pub snapshot_digest: SnapshotDigest,
}

impl ElabSessionConfig {
    /// Constructs an interactive elaboration session configuration.
    pub const fn new(
        worker_budget: JobBudget,
        request_cancel_grace_ns: u64,
        max_restarts: u32,
        snapshot_digest: SnapshotDigest,
    ) -> Self {
        Self {
            worker_budget,
            request_cancel_grace_ns,
            max_restarts,
            snapshot_digest,
        }
    }
}

/// Error returned by [`InteractiveElabSession`] operations.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ElabSessionError {
    /// Session is already closing or permanently closed.
    Closed(SessionCloseReason),
    /// Session is waiting for a replacement worker incarnation to start.
    Restarting,
    /// Caller supplied an invalid request payload; the session remains active.
    InvalidRequest(String),
    /// Active in-flight request count (including cancelling and superseded
    /// requests not yet settled) reached [`MAX_ELAB_IN_FLIGHT_REQUESTS`]; the
    /// session remains active and callers may retry once requests settle (or
    /// coalesce edits while the worker is `Queued`).
    InFlightLimitReached {
        /// Maximum allowed concurrently in-flight requests.
        limit: usize,
    },
    /// Submitting a worker job or opening the internal worker session failed.
    Submit(LayerSubmitError),
    /// Underlying [`ElabTransport`] reported a fatal I/O error.
    Transport(String),
    /// Target request identifier is not currently active.
    UnknownRequest(ElabRequestId),
}

impl fmt::Display for ElabSessionError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Closed(reason) => write!(f, "interactive elaboration session closed: {reason:?}"),
            Self::Restarting => f.write_str("interactive elaboration session is restarting"),
            Self::InvalidRequest(msg) => write!(f, "invalid elaboration request: {msg}"),
            Self::InFlightLimitReached { limit } => {
                write!(
                    f,
                    "interactive elaboration in-flight request limit ({limit}) reached"
                )
            }
            Self::Submit(err) => write!(f, "worker submission failed: {err}"),
            Self::Transport(msg) => write!(f, "elaboration transport error: {msg}"),
            Self::UnknownRequest(id) => write!(f, "unknown active elaboration request {id}"),
        }
    }
}

impl Error for ElabSessionError {
    fn source(&self) -> Option<&(dyn Error + 'static)> {
        match self {
            Self::Submit(err) => Some(err),
            Self::Closed(_)
            | Self::Restarting
            | Self::InvalidRequest(_)
            | Self::InFlightLimitReached { .. }
            | Self::Transport(_)
            | Self::UnknownRequest(_) => None,
        }
    }
}

impl From<LayerSubmitError> for ElabSessionError {
    fn from(err: LayerSubmitError) -> Self {
        Self::Submit(err)
    }
}

impl From<SubmitError> for ElabSessionError {
    fn from(err: SubmitError) -> Self {
        Self::Submit(LayerSubmitError::Machine(err))
    }
}

/// Backend-independent transport connecting [`InteractiveElabSession`] to its
/// active worker incarnation without exposing filesystem paths in core code.
pub trait ElabTransport {
    /// Prepares transport state for newly spawned worker incarnation `job`.
    fn begin_incarnation(&mut self, job: JobId) -> Result<(), String>;
    /// Releases transport state after worker incarnation `job` reaches terminal.
    fn finish_incarnation(&mut self, job: JobId);
    /// Sends an elaboration request to the active worker incarnation.
    fn send_request(&mut self, req: &ElabRequest) -> Result<(), String>;
    /// Sends a per-request cancellation notice to the active worker incarnation.
    fn send_cancel(&mut self, id: ElabRequestId) -> Result<(), String>;
    /// Requests cooperative shutdown of the active worker incarnation.
    fn send_graceful_shutdown(&mut self) -> Result<(), String>;
    /// Polls all ready responses from the active worker incarnation without blocking.
    fn poll_responses(&mut self) -> Result<Vec<ElabResponse>, String>;
    /// Best-effort cleanup of per-request transport files once a request settles.
    fn cleanup_request_files(&mut self, _id: ElabRequestId) {}
}

/// Deterministic in-memory [`ElabTransport`] for pure-core tests on
/// [`crate::ControllableBackend`].
#[derive(Debug, Default)]
pub struct InMemoryElabTransport {
    begun_incarnations: Vec<JobId>,
    finished_incarnations: Vec<JobId>,
    sent_requests: Vec<ElabRequest>,
    sent_cancels: Vec<ElabRequestId>,
    graceful_shutdowns: usize,
    incoming: VecDeque<ElabResponse>,
}

impl InMemoryElabTransport {
    /// Creates an empty in-memory transport.
    pub fn new() -> Self {
        Self::default()
    }

    /// Enqueues a worker response to be returned by [`ElabTransport::poll_responses`].
    pub fn push_response(&mut self, response: ElabResponse) {
        self.incoming.push_back(response);
    }

    /// Returns all worker job identifiers passed to `begin_incarnation`.
    pub fn begun_incarnations(&self) -> &[JobId] {
        &self.begun_incarnations
    }

    /// Returns all worker job identifiers passed to `finish_incarnation`.
    pub fn finished_incarnations(&self) -> &[JobId] {
        &self.finished_incarnations
    }

    /// Returns all requests sent through this transport in order.
    pub fn sent_requests(&self) -> &[ElabRequest] {
        &self.sent_requests
    }

    /// Returns all per-request cancel identifiers sent through this transport.
    pub fn sent_cancels(&self) -> &[ElabRequestId] {
        &self.sent_cancels
    }

    /// Returns how many times `send_graceful_shutdown` was invoked.
    pub const fn graceful_shutdowns(&self) -> usize {
        self.graceful_shutdowns
    }
}

impl ElabTransport for InMemoryElabTransport {
    fn begin_incarnation(&mut self, job: JobId) -> Result<(), String> {
        self.begun_incarnations.push(job);
        Ok(())
    }

    fn finish_incarnation(&mut self, job: JobId) {
        self.finished_incarnations.push(job);
    }

    fn send_request(&mut self, req: &ElabRequest) -> Result<(), String> {
        self.sent_requests.push(req.clone());
        Ok(())
    }

    fn send_cancel(&mut self, id: ElabRequestId) -> Result<(), String> {
        self.sent_cancels.push(id);
        Ok(())
    }

    fn send_graceful_shutdown(&mut self) -> Result<(), String> {
        self.graceful_shutdowns += 1;
        Ok(())
    }

    fn poll_responses(&mut self) -> Result<Vec<ElabResponse>, String> {
        Ok(self.incoming.drain(..).collect())
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum SessionPhase {
    Active {
        worker_job: JobId,
    },
    Restarting {
        old_job: JobId,
        reason: RestartReason,
    },
    Closing {
        worker_job: JobId,
        reason: SessionCloseReason,
    },
    Closed(SessionCloseReason),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum InFlightState {
    InFlight,
    CancellingUser { deadline_ns: Option<u64> },
    CancellingSuperseded { deadline_ns: Option<u64> },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct ActiveRequest {
    source_version: u64,
    state: InFlightState,
}

/// Interactive elaboration session managing one long-lived compile worker job
/// on an internal [`SessionId`] isolated from user-session version superseding.
#[derive(Debug)]
pub struct InteractiveElabSession<T: ElabTransport> {
    user_session: SessionId,
    worker_session: SessionId,
    versions: Versions,
    config: ElabSessionConfig,
    transport: T,
    phase: SessionPhase,
    next_request_id: u64,
    in_flight: BTreeMap<ElabRequestId, ActiveRequest>,
    outcomes: BTreeMap<ElabRequestId, ElabRequestOutcome>,
    notices: Vec<ElabSessionNotice>,
    terminated_workers: Vec<(JobId, TerminalState)>,
    hang_restart_count: u32,
}

impl<T: ElabTransport> InteractiveElabSession<T> {
    /// Opens an interactive elaboration session by allocating a dedicated
    /// internal worker [`SessionId`] separate from `user_session` and launching
    /// the initial long-lived compile worker job.
    pub fn open<B: JobBackend, C: JobClock>(
        layer: &mut JobLayer<B, C>,
        user_session: SessionId,
        initial_versions: Versions,
        config: ElabSessionConfig,
        mut transport: T,
    ) -> Result<Self, ElabSessionError> {
        let worker_session = layer.open_session()?;
        let worker_job = layer.submit_single(
            JobSpec::single(worker_session, initial_versions),
            WorkerRoleConfig::Compile(CompileRoleConfig::document_default()),
            config.worker_budget,
            config.snapshot_digest,
        )?;
        if let Err(err) = transport.begin_incarnation(worker_job) {
            let _ = layer.cancel(worker_job, CancelReason::SessionClosed);
            return Err(ElabSessionError::Transport(err));
        }
        Ok(Self {
            user_session,
            worker_session,
            versions: initial_versions,
            config,
            transport,
            phase: SessionPhase::Active { worker_job },
            next_request_id: 1,
            in_flight: BTreeMap::new(),
            outcomes: BTreeMap::new(),
            notices: Vec::new(),
            terminated_workers: Vec::new(),
            hang_restart_count: 0,
        })
    }

    /// Submits an elaboration request bound to the session's current source version.
    ///
    /// Invalid payloads (containing `\n`, `\r`, `\0`, or exceeding
    /// [`MAX_ELAB_REQUEST_PAYLOAD_BYTES`]) return
    /// [`ElabSessionError::InvalidRequest`], and reaching
    /// [`MAX_ELAB_IN_FLIGHT_REQUESTS`] concurrent in-flight requests (including
    /// cancelling and superseded requests until they settle) returns
    /// [`ElabSessionError::InFlightLimitReached`]; both are non-fatal caller
    /// rejections that leave the active session unharmed. When the worker is
    /// `Queued`, callers reaching 64 unresolved requests will see
    /// `InFlightLimitReached` until the worker starts and answers cancellations
    /// (or the incarnation restarts/closes) and should coalesce edits while
    /// queued. Underlying transport I/O failures trigger fatal protocol teardown.
    pub fn submit_request<B: JobBackend, C: JobClock>(
        &mut self,
        layer: &mut JobLayer<B, C>,
        payload: impl Into<String>,
    ) -> Result<ElabRequestId, ElabSessionError> {
        self.observe_active_worker_terminal(layer);
        if layer.is_shutdown() {
            return Err(ElabSessionError::Closed(SessionCloseReason::Shutdown));
        }
        let worker_job = match self.phase {
            SessionPhase::Active { worker_job } => worker_job,
            SessionPhase::Restarting { .. } => return Err(ElabSessionError::Restarting),
            SessionPhase::Closing { reason, .. } | SessionPhase::Closed(reason) => {
                return Err(ElabSessionError::Closed(reason));
            }
        };
        let payload = payload.into();
        if payload.contains(['\n', '\r', '\0']) {
            return Err(ElabSessionError::InvalidRequest(
                "request payload must not contain newline, carriage return, or NUL".to_owned(),
            ));
        }
        if payload.len() > MAX_ELAB_REQUEST_PAYLOAD_BYTES {
            return Err(ElabSessionError::InvalidRequest(format!(
                "request payload size {} exceeds maximum {} bytes",
                payload.len(),
                MAX_ELAB_REQUEST_PAYLOAD_BYTES
            )));
        }
        if self.in_flight.len() >= MAX_ELAB_IN_FLIGHT_REQUESTS {
            return Err(ElabSessionError::InFlightLimitReached {
                limit: MAX_ELAB_IN_FLIGHT_REQUESTS,
            });
        }
        let raw_id = self.next_request_id;
        let Some(id) = ElabRequestId::new(raw_id) else {
            return Err(ElabSessionError::Submit(LayerSubmitError::Machine(
                SubmitError::IdExhausted,
            )));
        };
        self.next_request_id = raw_id.checked_add(1).unwrap_or(0);
        let req = ElabRequest {
            id,
            source_version: self.versions.source,
            payload,
        };
        if let Err(err) = self.transport.send_request(&req) {
            self.enter_protocol_error(layer, worker_job, err.clone());
            return Err(ElabSessionError::Transport(err));
        }
        self.in_flight.insert(
            id,
            ActiveRequest {
                source_version: req.source_version,
                state: InFlightState::InFlight,
            },
        );
        Ok(id)
    }

    /// Requests per-request cancellation of `req_id` using the injected clock
    /// without cancelling or terminating the long-lived worker job.
    ///
    /// Cancellation grace arms only once the worker job is `Running`.
    pub fn cancel_request<B: JobBackend, C: JobClock>(
        &mut self,
        layer: &mut JobLayer<B, C>,
        req_id: ElabRequestId,
    ) -> Result<(), ElabSessionError> {
        self.observe_active_worker_terminal(layer);
        let worker_job = match self.phase {
            SessionPhase::Active { worker_job } => worker_job,
            SessionPhase::Restarting { .. } => return Err(ElabSessionError::Restarting),
            SessionPhase::Closing { reason, .. } | SessionPhase::Closed(reason) => {
                return Err(ElabSessionError::Closed(reason));
            }
        };
        let Some(current) = self.in_flight.get(&req_id).copied() else {
            return Err(ElabSessionError::UnknownRequest(req_id));
        };
        if !matches!(current.state, InFlightState::InFlight) {
            return Ok(());
        }
        if let Err(err) = self.transport.send_cancel(req_id) {
            self.enter_protocol_error(layer, worker_job, err.clone());
            return Err(ElabSessionError::Transport(err));
        }
        let worker_running = layer.machine().phase(worker_job) == Some(JobPhase::Running);
        let deadline_ns = worker_running.then(|| {
            layer
                .clock_mut()
                .now_ns()
                .saturating_add(self.config.request_cancel_grace_ns)
        });
        if let Some(entry) = self.in_flight.get_mut(&req_id) {
            entry.state = InFlightState::CancellingUser { deadline_ns };
        }
        Ok(())
    }

    /// Advances versions monotonically on `user_session` (passing component-wise
    /// merged versions to `layer.advance_versions`) while keeping the
    /// interactive worker alive on source-only changes or recycling it when
    /// `env` or `settings` change.
    ///
    /// Also permitted while restarting so user-session jobs are superseded and
    /// the replacement worker spawns with the latest merged versions. If this
    /// returns `Err(ElabSessionError::Closed(_))`, `user_session` versions were
    /// not advanced on `layer` (callers may invoke `layer.advance_versions`
    /// directly); if this returns `Err(ElabSessionError::Transport(_))`,
    /// `user_session` versions were already advanced on `layer`.
    pub fn advance_versions<B: JobBackend, C: JobClock>(
        &mut self,
        layer: &mut JobLayer<B, C>,
        newer: Versions,
    ) -> Result<CancelCount, ElabSessionError> {
        self.observe_active_worker_terminal(layer);
        let old_versions = self.versions;
        let merged = Versions::new(
            old_versions.source.max(newer.source),
            old_versions.env.max(newer.env),
            old_versions.settings.max(newer.settings),
        );
        match self.phase {
            SessionPhase::Active { worker_job } => {
                let count = layer.advance_versions(self.user_session, merged);
                self.versions = merged;

                if merged.env == old_versions.env && merged.settings == old_versions.settings {
                    let worker_running =
                        layer.machine().phase(worker_job) == Some(JobPhase::Running);
                    let deadline_ns = worker_running.then(|| {
                        layer
                            .clock_mut()
                            .now_ns()
                            .saturating_add(self.config.request_cancel_grace_ns)
                    });
                    let to_cancel: Vec<ElabRequestId> = self
                        .in_flight
                        .iter()
                        .filter_map(|(&id, req)| {
                            (req.source_version < merged.source
                                && matches!(req.state, InFlightState::InFlight))
                            .then_some(id)
                        })
                        .collect();
                    for id in to_cancel {
                        if let Err(err) = self.transport.send_cancel(id) {
                            self.enter_protocol_error(layer, worker_job, err.clone());
                            return Err(ElabSessionError::Transport(err));
                        }
                        if let Some(entry) = self.in_flight.get_mut(&id) {
                            entry.state = InFlightState::CancellingSuperseded { deadline_ns };
                        }
                    }
                } else {
                    self.settle_all_in_flight(ElabRequestOutcome::LostToRestart);
                    let _ = self.transport.send_graceful_shutdown();
                    let _ = layer.cancel(worker_job, CancelReason::Superseded);
                    self.phase = SessionPhase::Restarting {
                        old_job: worker_job,
                        reason: RestartReason::EnvOrSettingsChanged,
                    };
                }
                Ok(count)
            }
            SessionPhase::Restarting { .. } => {
                let count = layer.advance_versions(self.user_session, merged);
                self.versions = merged;
                Ok(count)
            }
            SessionPhase::Closing { reason, .. } | SessionPhase::Closed(reason) => {
                Err(ElabSessionError::Closed(reason))
            }
        }
    }

    /// Initiates permanent user-requested shutdown of the interactive session
    /// (never restarts).
    pub fn close<B: JobBackend, C: JobClock>(&mut self, layer: &mut JobLayer<B, C>) {
        match self.phase {
            SessionPhase::Active { worker_job } => {
                self.settle_all_in_flight(ElabRequestOutcome::Cancelled);
                let _ = self.transport.send_graceful_shutdown();
                let _ = layer.cancel(worker_job, CancelReason::UserStop);
                self.phase = SessionPhase::Closing {
                    worker_job,
                    reason: SessionCloseReason::UserStopped,
                };
            }
            SessionPhase::Restarting { old_job, .. } => {
                let _ = self.transport.send_graceful_shutdown();
                self.phase = SessionPhase::Closing {
                    worker_job: old_job,
                    reason: SessionCloseReason::UserStopped,
                };
            }
            SessionPhase::Closing { .. } | SessionPhase::Closed(_) => {}
        }
    }

    /// Polls transport responses, arms and enforces per-request cancellation
    /// grace deadlines against the injected clock once the worker is `Running`,
    /// consumes worker terminal states exactly once, and drives bounded
    /// incarnation restarts or closure.
    pub fn poll<B: JobBackend, C: JobClock>(
        &mut self,
        layer: &mut JobLayer<B, C>,
    ) -> Result<(), ElabSessionError> {
        if matches!(self.phase, SessionPhase::Closed(_)) {
            return Ok(());
        }
        self.poll_responses_step(layer);
        self.check_cancel_deadlines_step(layer);
        self.check_worker_terminal_step(layer)
    }

    /// Returns the caller-owned user session identifier.
    pub const fn user_session(&self) -> SessionId {
        self.user_session
    }

    /// Returns the dedicated internal worker session identifier.
    pub const fn worker_session(&self) -> SessionId {
        self.worker_session
    }

    /// Returns the currently active worker job identifier, or `None` while
    /// restarting, closing, or closed.
    pub const fn current_worker_job(&self) -> Option<JobId> {
        match self.phase {
            SessionPhase::Active { worker_job } => Some(worker_job),
            SessionPhase::Restarting { .. }
            | SessionPhase::Closing { .. }
            | SessionPhase::Closed(_) => None,
        }
    }

    /// Returns the session's current version triple.
    pub const fn versions(&self) -> Versions {
        self.versions
    }

    /// Returns `true` once the session has permanently closed.
    pub const fn is_closed(&self) -> bool {
        matches!(self.phase, SessionPhase::Closed(_))
    }

    /// Returns the close reason once the session has permanently closed.
    pub const fn close_reason(&self) -> Option<SessionCloseReason> {
        match self.phase {
            SessionPhase::Closed(reason) => Some(reason),
            SessionPhase::Active { .. }
            | SessionPhase::Restarting { .. }
            | SessionPhase::Closing { .. } => None,
        }
    }

    /// Returns the cumulative count of hung-request restarts across the session.
    pub const fn hang_restart_count(&self) -> u32 {
        self.hang_restart_count
    }

    /// Returns all terminated worker incarnations and their single terminal states.
    pub fn terminated_workers(&self) -> &[(JobId, TerminalState)] {
        &self.terminated_workers
    }

    /// Returns the number of currently in-flight elaboration requests.
    pub fn in_flight_count(&self) -> usize {
        self.in_flight.len()
    }

    /// Takes the finalized outcome of `id` at most once.
    pub fn take_request_outcome(&mut self, id: ElabRequestId) -> Option<ElabRequestOutcome> {
        self.outcomes.remove(&id)
    }

    /// Drains all accumulated session lifecycle notices in order.
    pub fn drain_notices(&mut self) -> Vec<ElabSessionNotice> {
        std::mem::take(&mut self.notices)
    }

    /// Returns the earliest armed per-request cancellation deadline, if any.
    pub fn next_cancel_deadline_ns(&self) -> Option<u64> {
        self.in_flight
            .values()
            .filter_map(|req| match req.state {
                InFlightState::InFlight => None,
                InFlightState::CancellingUser { deadline_ns }
                | InFlightState::CancellingSuperseded { deadline_ns } => deadline_ns,
            })
            .min()
    }

    /// Returns a shared reference to the underlying transport.
    pub const fn transport(&self) -> &T {
        &self.transport
    }

    /// Returns a mutable reference to the underlying transport.
    pub fn transport_mut(&mut self) -> &mut T {
        &mut self.transport
    }

    fn observe_active_worker_terminal<B: JobBackend, C: JobClock>(
        &mut self,
        layer: &mut JobLayer<B, C>,
    ) {
        if let SessionPhase::Active { worker_job } = self.phase
            && layer.terminal(worker_job).is_some()
        {
            self.poll_responses_step(layer);
            let _ = self.check_worker_terminal_step(layer);
        }
    }

    fn settle_all_in_flight(&mut self, active_outcome: ElabRequestOutcome) {
        let pending = std::mem::take(&mut self.in_flight);
        for (id, req) in pending {
            self.transport.cleanup_request_files(id);
            let outcome = match req.state {
                InFlightState::CancellingUser { .. } => ElabRequestOutcome::Cancelled,
                InFlightState::CancellingSuperseded { .. } => ElabRequestOutcome::Superseded,
                InFlightState::InFlight => active_outcome.clone(),
            };
            self.outcomes.insert(id, outcome);
        }
    }

    fn enter_protocol_error<B: JobBackend, C: JobClock>(
        &mut self,
        layer: &mut JobLayer<B, C>,
        worker_job: JobId,
        msg: String,
    ) {
        self.settle_all_in_flight(ElabRequestOutcome::Failed(msg));
        let _ = layer.cancel(worker_job, CancelReason::SessionClosed);
        self.phase = SessionPhase::Closing {
            worker_job,
            reason: SessionCloseReason::ProtocolError,
        };
        let _ = self.check_worker_terminal_step(layer);
    }

    fn poll_responses_step<B: JobBackend, C: JobClock>(&mut self, layer: &mut JobLayer<B, C>) {
        let responses = match self.transport.poll_responses() {
            Ok(res) => res,
            Err(err) => {
                if let SessionPhase::Active { worker_job } = self.phase {
                    self.enter_protocol_error(layer, worker_job, err);
                }
                return;
            }
        };
        for resp in responses {
            let SessionPhase::Active { worker_job } = self.phase else {
                self.notices.push(ElabSessionNotice::StaleResponseDropped {
                    request: resp.id,
                    response_source_version: resp.source_version,
                    current_source_version: self.versions.source,
                });
                continue;
            };
            if let ElabResponseKind::ProtocolError(msg) = resp.kind {
                self.enter_protocol_error(layer, worker_job, msg);
                break;
            }
            let Some(active) = self.in_flight.get(&resp.id).copied() else {
                self.notices.push(ElabSessionNotice::StaleResponseDropped {
                    request: resp.id,
                    response_source_version: resp.source_version,
                    current_source_version: self.versions.source,
                });
                continue;
            };
            match (active.state, resp.kind) {
                (InFlightState::CancellingSuperseded { .. }, ElabResponseKind::Cancelled) => {
                    self.in_flight.remove(&resp.id);
                    self.transport.cleanup_request_files(resp.id);
                    self.outcomes
                        .insert(resp.id, ElabRequestOutcome::Superseded);
                }
                (InFlightState::CancellingSuperseded { .. }, ElabResponseKind::Ok { .. }) => {
                    self.in_flight.remove(&resp.id);
                    self.transport.cleanup_request_files(resp.id);
                    self.notices.push(ElabSessionNotice::StaleResponseDropped {
                        request: resp.id,
                        response_source_version: resp.source_version,
                        current_source_version: self.versions.source,
                    });
                    self.outcomes
                        .insert(resp.id, ElabRequestOutcome::Superseded);
                }
                (InFlightState::CancellingUser { .. }, ElabResponseKind::Cancelled) => {
                    self.in_flight.remove(&resp.id);
                    self.transport.cleanup_request_files(resp.id);
                    self.outcomes.insert(resp.id, ElabRequestOutcome::Cancelled);
                }
                (InFlightState::CancellingUser { .. }, ElabResponseKind::Ok { .. }) => {
                    self.in_flight.remove(&resp.id);
                    self.transport.cleanup_request_files(resp.id);
                    self.notices.push(ElabSessionNotice::StaleResponseDropped {
                        request: resp.id,
                        response_source_version: resp.source_version,
                        current_source_version: self.versions.source,
                    });
                    self.outcomes.insert(resp.id, ElabRequestOutcome::Cancelled);
                }
                (
                    InFlightState::InFlight,
                    ElabResponseKind::Ok {
                        payload,
                        worker_pid,
                        incremental_seq,
                    },
                ) => {
                    if resp.source_version != active.source_version
                        || resp.source_version != self.versions.source
                    {
                        self.enter_protocol_error(
                            layer,
                            worker_job,
                            format!(
                                "in-flight response for {} carried mismatched source version {} (expected {})",
                                resp.id, resp.source_version, active.source_version
                            ),
                        );
                        break;
                    }
                    self.in_flight.remove(&resp.id);
                    self.transport.cleanup_request_files(resp.id);
                    self.outcomes.insert(
                        resp.id,
                        ElabRequestOutcome::Completed {
                            source_version: resp.source_version,
                            payload,
                            worker_pid,
                            incremental_seq,
                        },
                    );
                }
                (InFlightState::InFlight, ElabResponseKind::Cancelled) => {
                    self.enter_protocol_error(
                        layer,
                        worker_job,
                        format!(
                            "unsolicited cancellation response for in-flight {}",
                            resp.id
                        ),
                    );
                    break;
                }
                (_, ElabResponseKind::ProtocolError(_)) => unreachable!(),
            }
        }
    }

    fn check_cancel_deadlines_step<B: JobBackend, C: JobClock>(
        &mut self,
        layer: &mut JobLayer<B, C>,
    ) {
        let SessionPhase::Active { worker_job } = self.phase else {
            return;
        };
        if layer.machine().phase(worker_job) != Some(JobPhase::Running) {
            return;
        }
        let now = layer.clock_mut().now_ns();
        let armed_deadline = now.saturating_add(self.config.request_cancel_grace_ns);
        for req in self.in_flight.values_mut() {
            match &mut req.state {
                InFlightState::InFlight => {}
                InFlightState::CancellingUser { deadline_ns }
                | InFlightState::CancellingSuperseded { deadline_ns } => {
                    if deadline_ns.is_none() {
                        *deadline_ns = Some(armed_deadline);
                    }
                }
            }
        }
        let expired = self.in_flight.values().any(|req| match req.state {
            InFlightState::InFlight => false,
            InFlightState::CancellingUser { deadline_ns }
            | InFlightState::CancellingSuperseded { deadline_ns } => {
                deadline_ns.is_some_and(|dl| now >= dl)
            }
        });
        if !expired {
            return;
        }
        self.settle_all_in_flight(ElabRequestOutcome::LostToRestart);
        let _ = layer.cancel(worker_job, CancelReason::SessionClosed);
        self.phase = SessionPhase::Restarting {
            old_job: worker_job,
            reason: RestartReason::HungRequest,
        };
    }

    fn check_worker_terminal_step<B: JobBackend, C: JobClock>(
        &mut self,
        layer: &mut JobLayer<B, C>,
    ) -> Result<(), ElabSessionError> {
        let tracked_job = match self.phase {
            SessionPhase::Active { worker_job } | SessionPhase::Closing { worker_job, .. } => {
                Some(worker_job)
            }
            SessionPhase::Restarting { old_job, .. } => Some(old_job),
            SessionPhase::Closed(_) => None,
        };
        let Some(job) = tracked_job else {
            return Ok(());
        };
        if layer.terminal(job).is_none() {
            return Ok(());
        }
        let term = layer
            .take_terminal(job)
            .or_else(|| layer.terminal(job))
            .expect("worker terminal");
        self.terminated_workers.push((job, term));
        self.transport.finish_incarnation(job);

        match self.phase {
            SessionPhase::Closing { reason, .. } => {
                self.phase = SessionPhase::Closed(reason);
                self.notices
                    .push(ElabSessionNotice::SessionClosed { reason });
            }
            SessionPhase::Restarting { old_job, reason } => {
                if layer.is_shutdown() {
                    let close = SessionCloseReason::Shutdown;
                    self.phase = SessionPhase::Closed(close);
                    self.notices
                        .push(ElabSessionNotice::SessionClosed { reason: close });
                    return Ok(());
                }
                if reason == RestartReason::HungRequest
                    && self.hang_restart_count >= self.config.max_restarts
                {
                    self.notices.push(ElabSessionNotice::IncrementalStateLost {
                        old_job,
                        new_job: None,
                        reason,
                        restart_count: self.hang_restart_count,
                    });
                    let close = SessionCloseReason::RestartLimitExceeded;
                    self.phase = SessionPhase::Closed(close);
                    self.notices
                        .push(ElabSessionNotice::SessionClosed { reason: close });
                    return Ok(());
                }
                let new_job = match layer.submit_single(
                    JobSpec::single(self.worker_session, self.versions),
                    WorkerRoleConfig::Compile(CompileRoleConfig::document_default()),
                    self.config.worker_budget,
                    self.config.snapshot_digest,
                ) {
                    Ok(id) => id,
                    Err(LayerSubmitError::LayerShutdown) => {
                        let close = SessionCloseReason::Shutdown;
                        self.phase = SessionPhase::Closed(close);
                        self.notices
                            .push(ElabSessionNotice::SessionClosed { reason: close });
                        return Ok(());
                    }
                    Err(err) => {
                        self.notices.push(ElabSessionNotice::IncrementalStateLost {
                            old_job,
                            new_job: None,
                            reason,
                            restart_count: self.hang_restart_count,
                        });
                        let close = SessionCloseReason::LaunchFailed;
                        self.phase = SessionPhase::Closed(close);
                        self.notices
                            .push(ElabSessionNotice::SessionClosed { reason: close });
                        return Err(ElabSessionError::Submit(err));
                    }
                };
                if let Err(err) = self.transport.begin_incarnation(new_job) {
                    self.notices.push(ElabSessionNotice::IncrementalStateLost {
                        old_job,
                        new_job: None,
                        reason,
                        restart_count: self.hang_restart_count,
                    });
                    let _ = layer.cancel(new_job, CancelReason::SessionClosed);
                    self.phase = SessionPhase::Closing {
                        worker_job: new_job,
                        reason: SessionCloseReason::LaunchFailed,
                    };
                    let _ = self.check_worker_terminal_step(layer);
                    return Err(ElabSessionError::Transport(err));
                }
                if reason == RestartReason::HungRequest {
                    self.hang_restart_count = self.hang_restart_count.saturating_add(1);
                }
                self.phase = SessionPhase::Active {
                    worker_job: new_job,
                };
                self.notices.push(ElabSessionNotice::IncrementalStateLost {
                    old_job,
                    new_job: Some(new_job),
                    reason,
                    restart_count: self.hang_restart_count,
                });
            }
            SessionPhase::Active { .. } => {
                if layer.is_shutdown() {
                    self.settle_all_in_flight(ElabRequestOutcome::Cancelled);
                    let close = SessionCloseReason::Shutdown;
                    self.phase = SessionPhase::Closed(close);
                    self.notices
                        .push(ElabSessionNotice::SessionClosed { reason: close });
                } else {
                    let msg = format!("worker exited fatally: {term:?}");
                    self.settle_all_in_flight(ElabRequestOutcome::Failed(msg));
                    let close = SessionCloseReason::FatalWorkerExit(term);
                    self.phase = SessionPhase::Closed(close);
                    self.notices
                        .push(ElabSessionNotice::SessionClosed { reason: close });
                }
            }
            SessionPhase::Closed(_) => {}
        }
        Ok(())
    }
}
