//! Split bounded data channel, reserved control lane, and bounded stream drain
//! helpers.
//!
//! High-volume output data chunks flow through a dual-bounded (chunk count and
//! byte count) queue where [`OutputChannel::try_send_data`] drops excess chunks
//! non-blockingly instead of blocking producers or starving lifecycle events.
//! Control messages (`BackendEvent` and final [`OutputSummary`]) use a separate
//! reserved queue that never drops messages and is prioritized ahead of queued
//! data chunks.
//!
//! [`drain_reader_bounded`] and [`drain_reader_to_channel`] hold mutable
//! references to [`OutputPipeline`] (and [`OutputChannel`]) for the duration of
//! a single call. Sharing one [`OutputPipeline`] across multiple sibling
//! streams (`stdout` and `stderr`) therefore requires **both** non-blocking
//! descriptors (`WouldBlock`, preventing silent-stream stalls) **and** a finite
//! [`DrainOptions::max_chunks_per_call`] (`Yielded`, preventing continuous-flood
//! starvation) so sibling streams, clock ticks, and control delivery are never
//! starved. Waking a silent blocking [`Read`] (via OS `poll`, non-blocking
//! file descriptors, or closing the write end on teardown) is the
//! responsibility of the host backend (`crate::host`).
//!
//! `stop_flag` represents a hard read abort and should only be set after worker
//! process exit or forced kill (`DrainStopReason::StopRequested` does not
//! guarantee EOF, so drop counts exclude unread bytes). During cooperative stop
//! after output budget exhaustion, callers should keep draining in
//! [`DrainPolicy::DiscardAfterBudgetUntilEof`] mode in bounded chunks.

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, VecDeque};
use std::io::{self, Read};
use std::sync::atomic::{AtomicBool, Ordering};

use crate::output::{
    OutputBudgetCrossing, OutputBudgetStatus, OutputPipeline, OutputSummary, StreamKind,
};
use crate::port::BackendEvent;
use crate::types::{BudgetKind, JobId};

/// Single chunk of raw stream data carried on the bounded data lane.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DataChunk {
    /// Job that produced this chunk.
    pub job: JobId,
    /// Stream on which the chunk arrived.
    pub stream: StreamKind,
    /// Raw chunk payload bytes.
    pub bytes: Vec<u8>,
}

/// High-priority control message carried on the reserved control lane.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ControlMessage {
    /// Coordinator lifecycle or budget event.
    Backend(BackendEvent),
    /// Final bounded output and truncation summary for a job.
    Summary {
        /// Target job.
        job: JobId,
        /// Final output summary.
        summary: OutputSummary,
    },
}

impl ControlMessage {
    /// Returns the job identifier associated with this control message.
    pub const fn job_id(&self) -> JobId {
        match self {
            Self::Backend(event) => event.job_id(),
            Self::Summary { job, .. } => *job,
        }
    }
}

/// Unified message yielded by [`OutputChannel::recv_next`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ChannelMessage {
    /// Message delivered from the prioritized reserved control lane.
    Control(ControlMessage),
    /// Chunk delivered from the bounded best-effort data lane.
    Data(DataChunk),
}

/// Split data/control channel preventing output floods from blocking producers
/// or displacing lifecycle and summary control messages.
///
/// Callers pairing [`OutputChannel`] with [`drain_reader_to_channel`] should
/// size `chunk_size <= max_pending_data_bytes` so individual chunks fit within
/// the byte bound under normal backpressure.
#[derive(Clone, Debug)]
pub struct OutputChannel {
    max_pending_data_chunks: usize,
    max_pending_data_bytes: usize,
    pending_data_bytes: usize,
    data: VecDeque<DataChunk>,
    control: VecDeque<ControlMessage>,
    dropped_data_chunks: u64,
    dropped_data_bytes: u64,
    per_job_drops: BTreeMap<JobId, (u64, u64)>,
}

impl OutputChannel {
    /// Creates a split channel with a bounded data queue limited by both
    /// `max_pending_data_chunks` and `max_pending_data_bytes` (0 in either
    /// bound drops all data chunks — including empty chunks — non-blockingly)
    /// and an isolated reserved control queue.
    pub fn new(max_pending_data_chunks: usize, max_pending_data_bytes: usize) -> Self {
        Self {
            max_pending_data_chunks,
            max_pending_data_bytes,
            pending_data_bytes: 0,
            data: VecDeque::new(),
            control: VecDeque::new(),
            dropped_data_chunks: 0,
            dropped_data_bytes: 0,
            per_job_drops: BTreeMap::new(),
        }
    }

    /// Attempts to enqueue a data chunk without blocking.
    ///
    /// Rejects and drops the chunk immediately when either bound is zero or
    /// would be exceeded, updating channel-wide and per-job drop counters and
    /// returning `false` without touching the reserved control lane. Excess
    /// spare `Vec` capacity on accepted chunks is shrunk before queueing so
    /// callers cannot smuggle large unused allocations past
    /// `max_pending_data_bytes`.
    pub fn try_send_data(&mut self, mut chunk: DataChunk) -> bool {
        let chunk_len = chunk.bytes.len();
        if self.max_pending_data_chunks == 0
            || self.max_pending_data_bytes == 0
            || self.data.len() >= self.max_pending_data_chunks
            || self.pending_data_bytes.saturating_add(chunk_len) > self.max_pending_data_bytes
        {
            let len_u64 = chunk_len as u64;
            self.dropped_data_chunks = self.dropped_data_chunks.saturating_add(1);
            self.dropped_data_bytes = self.dropped_data_bytes.saturating_add(len_u64);
            let entry = self.per_job_drops.entry(chunk.job).or_insert((0, 0));
            entry.0 = entry.0.saturating_add(1);
            entry.1 = entry.1.saturating_add(len_u64);
            return false;
        }
        if chunk.bytes.capacity() > chunk_len {
            chunk.bytes.shrink_to_fit();
        }
        self.pending_data_bytes = self.pending_data_bytes.saturating_add(chunk_len);
        self.data.push_back(chunk);
        true
    }

    /// Enqueues a message onto the reserved control lane.
    ///
    /// Control messages are never dropped or displaced by data traffic. Under
    /// backend protocol compliance — where repeated `LateMessage` notifications
    /// are coalesced or counted rather than forwarded individually onto the
    /// reserved control lane — each leaf job emits a strictly bounded finite
    /// set of control messages (`Started` <= 1, `StageDone` <= `stages`,
    /// `BudgetExceeded` <= 3, `GraceExpired` <= 1, terminal <= 1, and
    /// `Summary` <= 1 — `O(stages + 7)` messages per job, independent of raw
    /// output volume).
    pub fn send_control(&mut self, msg: ControlMessage) {
        self.control.push_back(msg);
    }

    /// Pops the next message from the reserved control lane, if any.
    pub fn try_recv_control(&mut self) -> Option<ControlMessage> {
        self.control.pop_front()
    }

    /// Pops the next chunk from the bounded data lane, if any.
    pub fn try_recv_data(&mut self) -> Option<DataChunk> {
        let chunk = self.data.pop_front()?;
        self.pending_data_bytes = self.pending_data_bytes.saturating_sub(chunk.bytes.len());
        Some(chunk)
    }

    /// Pops the next message, strictly prioritizing the reserved control lane
    /// ahead of any pending data chunks.
    pub fn recv_next(&mut self) -> Option<ChannelMessage> {
        if let Some(control) = self.control.pop_front() {
            return Some(ChannelMessage::Control(control));
        }
        self.try_recv_data().map(ChannelMessage::Data)
    }

    /// Purges all queued data chunks belonging to `job`, decrementing
    /// [`Self::pending_data_bytes`] and returning the number of removed chunks.
    ///
    /// Removed unread chunks are not added to `dropped_data_*` backpressure
    /// counters. Consumers that want full live display before teardown should
    /// drain queued chunks for the job first (or read [`OutputPipeline`]'s
    /// retained snapshot), and call this upon receiving a job's terminal
    /// control message so stale buffered chunks do not hold data-lane capacity.
    pub fn discard_pending_data_for_job(&mut self, job: JobId) -> usize {
        let before = self.data.len();
        let mut freed_bytes = 0usize;
        self.data.retain(|chunk| {
            if chunk.job == job {
                freed_bytes = freed_bytes.saturating_add(chunk.bytes.len());
                false
            } else {
                true
            }
        });
        self.pending_data_bytes = self.pending_data_bytes.saturating_sub(freed_bytes);
        before - self.data.len()
    }

    /// Returns the configured maximum number of pending data chunks.
    pub const fn max_pending_data_chunks(&self) -> usize {
        self.max_pending_data_chunks
    }

    /// Returns the configured maximum number of pending data bytes.
    pub const fn max_pending_data_bytes(&self) -> usize {
        self.max_pending_data_bytes
    }

    /// Returns the number of data chunks currently buffered.
    pub fn pending_data_chunks(&self) -> usize {
        self.data.len()
    }

    /// Returns the number of data bytes currently buffered.
    pub const fn pending_data_bytes(&self) -> usize {
        self.pending_data_bytes
    }

    /// Returns the number of control messages currently buffered.
    pub fn pending_control_messages(&self) -> usize {
        self.control.len()
    }

    /// Returns the total number of data chunks dropped due to backpressure.
    pub const fn dropped_data_chunks(&self) -> u64 {
        self.dropped_data_chunks
    }

    /// Returns the total number of data bytes dropped due to backpressure.
    pub const fn dropped_data_bytes(&self) -> u64 {
        self.dropped_data_bytes
    }

    /// Returns the number of data chunks dropped on the data lane for `job`.
    pub fn dropped_data_chunks_for_job(&self, job: JobId) -> u64 {
        self.per_job_drops
            .get(&job)
            .map_or(0, |&(chunks, _)| chunks)
    }

    /// Returns the number of data bytes dropped on the data lane for `job`.
    pub fn dropped_data_bytes_for_job(&self, job: JobId) -> u64 {
        self.per_job_drops.get(&job).map_or(0, |&(_, bytes)| bytes)
    }

    /// Removes and returns `(dropped_chunks, dropped_bytes)` for `job` so
    /// per-job drop tracking stays bounded by live jobs.
    pub fn take_job_drop_counts(&mut self, job: JobId) -> (u64, u64) {
        self.per_job_drops.remove(&job).unwrap_or((0, 0))
    }
}

/// Policy applied once a bounded stream drain exceeds the job-level output
/// byte budget.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum DrainPolicy {
    /// Return immediately with [`DrainStopReason::OutputBudgetExceeded`] once
    /// the budget ceiling is crossed (suited for synthetic infinite readers).
    StopOnBudget,
    /// On the first crossing of the job-level output budget, enqueue
    /// `BudgetExceeded(Output)` and yield immediately with
    /// [`DrainStopReason::Yielded`] (`budget_newly_exceeded: true`) so the
    /// coordinator receives the control message without waiting for EOF.
    /// Subsequent drain calls continue reading in `O(1)` count-only discard
    /// mode via [`OutputPipeline::discard_raw_bytes`] without enqueueing to
    /// [`OutputChannel`]'s data lane until `Eof`, `WouldBlock`, `Yielded`,
    /// `IoError`, or `stop_flag`. Callers handling continuous floods must set a
    /// finite [`DrainOptions::max_chunks_per_call`] and keep invoking bounded
    /// drains so cooperatively stopping workers do not stall on a full OS pipe.
    DiscardAfterBudgetUntilEof,
}

/// Configuration for [`drain_reader_bounded`] and [`drain_reader_to_channel`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct DrainOptions {
    /// Logical stream targeted in [`OutputPipeline`].
    pub stream: StreamKind,
    /// Behavior once the job-level output byte budget is exceeded.
    pub policy: DrainPolicy,
    /// Fixed chunk size in bytes per `read()` call (clamped to at least 1).
    /// Callers pairing with [`OutputChannel`] should keep
    /// `chunk_size <= max_pending_data_bytes`.
    pub chunk_size: usize,
    /// Optional upper bound on chunks processed per drain call before returning
    /// [`DrainStopReason::Yielded`] so callers can service control messages,
    /// advance clocks, and interleave sibling streams (`stdout`/`stderr`).
    pub max_chunks_per_call: Option<usize>,
}

impl DrainOptions {
    /// Creates drain options for `stream`, `policy`, and `chunk_size` with
    /// `max_chunks_per_call: None`.
    pub const fn new(stream: StreamKind, policy: DrainPolicy, chunk_size: usize) -> Self {
        Self {
            stream,
            policy,
            chunk_size,
            max_chunks_per_call: None,
        }
    }

    /// Sets the optional maximum number of chunks read before yielding control
    /// back to the caller with [`DrainStopReason::Yielded`].
    pub const fn with_max_chunks_per_call(mut self, max_chunks: Option<usize>) -> Self {
        self.max_chunks_per_call = max_chunks;
        self
    }
}

/// Reason a bounded stream drain stopped reading.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum DrainStopReason {
    /// Reader reached end-of-file.
    Eof,
    /// Hard-abort stop flag was observed before reading the next chunk
    /// (unread bytes remain outside drop counts).
    StopRequested,
    /// Output pipeline crossed its job-level `max_total_output_bytes` ceiling
    /// under [`DrainPolicy::StopOnBudget`].
    OutputBudgetExceeded,
    /// Non-blocking reader returned [`io::ErrorKind::WouldBlock`].
    WouldBlock,
    /// Call yielded back to the caller — either because
    /// [`DrainOptions::max_chunks_per_call`] was reached or because
    /// [`DrainPolicy::DiscardAfterBudgetUntilEof`] just crossed the job-level
    /// output budget and returned immediately so the coordinator can consume
    /// `BudgetExceeded(Output)` before continuing discard draining.
    Yielded,
    /// Reader returned an unrecoverable I/O error.
    IoError(io::ErrorKind),
}

/// Summary returned by [`drain_reader_bounded`] and [`drain_reader_to_channel`].
#[must_use]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct DrainReport {
    /// Why draining terminated.
    pub reason: DrainStopReason,
    /// Total bytes read from the reader during this drain call.
    pub bytes_read: u64,
    /// Total non-empty chunks read from the reader during this drain call.
    pub chunks_read: u64,
    /// Raw bytes drained in count-only discard mode after exceeding the
    /// job-level output byte budget.
    pub discarded_after_budget_bytes: u64,
    /// Whether the job-level output byte budget was exceeded before or during
    /// this drain call.
    pub output_budget_exceeded: bool,
    /// `true` iff this call first crossed `max_total_output_bytes`.
    pub budget_newly_exceeded: bool,
}

/// Drains `reader` in fixed-size chunks into `pipeline` without buffering the
/// full stream in memory.
///
/// Holds `&mut OutputPipeline` for the duration of the call; sharing one
/// pipeline across multiple streams requires **both** non-blocking descriptors
/// (`WouldBlock`, preventing silent-stream stalls) **and** a finite
/// [`DrainOptions::max_chunks_per_call`] (`Yielded`, preventing continuous-flood
/// starvation). `stop_flag` is a hard read abort intended only after worker
/// exit or forced kill; during cooperative stop, keep draining in bounded
/// chunks under [`DrainPolicy::DiscardAfterBudgetUntilEof`].
pub fn drain_reader_bounded<R: Read>(
    reader: &mut R,
    pipeline: &mut OutputPipeline,
    stop_flag: &AtomicBool,
    options: DrainOptions,
) -> DrainReport {
    drain_reader_impl(reader, pipeline, stop_flag, options, |_, _| {})
}

/// Drains `reader` in fixed-size chunks into both `pipeline` and `channel`.
///
/// Before output budget exhaustion, chunks are forwarded non-blockingly via
/// [`OutputChannel::try_send_data`]. The first crossing of `pipeline`'s
/// job-level output byte budget enqueues
/// `ControlMessage::Backend(BackendEvent::BudgetExceeded { job, kind: BudgetKind::Output })`
/// on the reserved control lane and returns immediately — with
/// [`DrainStopReason::OutputBudgetExceeded`] under [`DrainPolicy::StopOnBudget`]
/// or [`DrainStopReason::Yielded`] (`budget_newly_exceeded: true`) under
/// [`DrainPolicy::DiscardAfterBudgetUntilEof`] — so the coordinator can act on
/// the control event without waiting for EOF.
pub fn drain_reader_to_channel<R: Read>(
    job: JobId,
    reader: &mut R,
    pipeline: &mut OutputPipeline,
    channel: &mut OutputChannel,
    stop_flag: &AtomicBool,
    options: DrainOptions,
) -> DrainReport {
    drain_reader_impl(reader, pipeline, stop_flag, options, |chunk, crossing| {
        let _ = channel.try_send_data(DataChunk {
            job,
            stream: options.stream,
            bytes: chunk.to_vec(),
        });
        if crossing.is_newly_exceeded() {
            channel.send_control(ControlMessage::Backend(BackendEvent::BudgetExceeded {
                job,
                kind: BudgetKind::Output,
            }));
        }
    })
}

fn drain_reader_impl<R: Read, F: FnMut(&[u8], OutputBudgetCrossing)>(
    reader: &mut R,
    pipeline: &mut OutputPipeline,
    stop_flag: &AtomicBool,
    options: DrainOptions,
    mut on_chunk: F,
) -> DrainReport {
    let mut buf = vec![0u8; options.chunk_size.max(1)];
    let mut bytes_read = 0u64;
    let mut chunks_read = 0u64;
    let mut discarded_after_budget_bytes = 0u64;
    let mut budget_exceeded = matches!(
        pipeline.budget_status(),
        OutputBudgetStatus::Exceeded { .. }
    );

    loop {
        if stop_flag.load(Ordering::Acquire) {
            return DrainReport {
                reason: DrainStopReason::StopRequested,
                bytes_read,
                chunks_read,
                discarded_after_budget_bytes,
                output_budget_exceeded: budget_exceeded,
                budget_newly_exceeded: false,
            };
        }
        if options.max_chunks_per_call == Some(0) {
            return DrainReport {
                reason: DrainStopReason::Yielded,
                bytes_read,
                chunks_read,
                discarded_after_budget_bytes,
                output_budget_exceeded: budget_exceeded,
                budget_newly_exceeded: false,
            };
        }
        if budget_exceeded && options.policy == DrainPolicy::StopOnBudget {
            return DrainReport {
                reason: DrainStopReason::OutputBudgetExceeded,
                bytes_read,
                chunks_read,
                discarded_after_budget_bytes,
                output_budget_exceeded: true,
                budget_newly_exceeded: false,
            };
        }
        match reader.read(&mut buf) {
            Ok(0) => {
                pipeline.mark_stream_eof(options.stream);
                return DrainReport {
                    reason: DrainStopReason::Eof,
                    bytes_read,
                    chunks_read,
                    discarded_after_budget_bytes,
                    output_budget_exceeded: budget_exceeded,
                    budget_newly_exceeded: false,
                };
            }
            Ok(n) => {
                bytes_read = bytes_read.saturating_add(n as u64);
                chunks_read = chunks_read.saturating_add(1);
                let chunk = &buf[..n];
                if budget_exceeded {
                    let _ = pipeline.discard_raw_bytes(options.stream, chunk);
                    discarded_after_budget_bytes =
                        discarded_after_budget_bytes.saturating_add(n as u64);
                } else {
                    let crossing = pipeline.push_bytes(options.stream, chunk);
                    on_chunk(chunk, crossing);
                    if crossing.is_newly_exceeded() {
                        let reason = match options.policy {
                            DrainPolicy::StopOnBudget => DrainStopReason::OutputBudgetExceeded,
                            DrainPolicy::DiscardAfterBudgetUntilEof => DrainStopReason::Yielded,
                        };
                        return DrainReport {
                            reason,
                            bytes_read,
                            chunks_read,
                            discarded_after_budget_bytes,
                            output_budget_exceeded: true,
                            budget_newly_exceeded: true,
                        };
                    }
                    if crossing.is_exceeded() {
                        budget_exceeded = true;
                        if options.policy == DrainPolicy::StopOnBudget {
                            return DrainReport {
                                reason: DrainStopReason::OutputBudgetExceeded,
                                bytes_read,
                                chunks_read,
                                discarded_after_budget_bytes,
                                output_budget_exceeded: true,
                                budget_newly_exceeded: false,
                            };
                        }
                    }
                }
                if let Some(max_chunks) = options.max_chunks_per_call
                    && chunks_read >= max_chunks as u64
                {
                    return DrainReport {
                        reason: DrainStopReason::Yielded,
                        bytes_read,
                        chunks_read,
                        discarded_after_budget_bytes,
                        output_budget_exceeded: budget_exceeded,
                        budget_newly_exceeded: false,
                    };
                }
            }
            Err(err) if err.kind() == io::ErrorKind::Interrupted => continue,
            Err(err) if err.kind() == io::ErrorKind::WouldBlock => {
                return DrainReport {
                    reason: DrainStopReason::WouldBlock,
                    bytes_read,
                    chunks_read,
                    discarded_after_budget_bytes,
                    output_budget_exceeded: budget_exceeded,
                    budget_newly_exceeded: false,
                };
            }
            Err(err) => {
                return DrainReport {
                    reason: DrainStopReason::IoError(err.kind()),
                    bytes_read,
                    chunks_read,
                    discarded_after_budget_bytes,
                    output_budget_exceeded: budget_exceeded,
                    budget_newly_exceeded: false,
                };
            }
        }
    }
}
