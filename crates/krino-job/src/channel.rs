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
//! [`drain_reader_bounded`] and [`drain_reader_to_channel`] check `stop_flag`
//! between `read()` calls and handle non-blocking `io::ErrorKind::WouldBlock`
//! cleanly; waking a silent blocking [`Read`] (for example via OS `poll`,
//! non-blocking file descriptors, or closing the write end on teardown) is the
//! responsibility of the planned host backend.

#![forbid(unsafe_code)]

use std::collections::VecDeque;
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
#[derive(Clone, Debug)]
pub struct OutputChannel {
    max_pending_data_chunks: usize,
    max_pending_data_bytes: usize,
    pending_data_bytes: usize,
    data: VecDeque<DataChunk>,
    control: VecDeque<ControlMessage>,
    dropped_data_chunks: u64,
    dropped_data_bytes: u64,
}

impl OutputChannel {
    /// Creates a split channel with a bounded data queue limited by both
    /// `max_pending_data_chunks` and `max_pending_data_bytes` (0 in either
    /// bound drops all data chunks non-blockingly) and an isolated reserved
    /// control queue.
    pub fn new(max_pending_data_chunks: usize, max_pending_data_bytes: usize) -> Self {
        Self {
            max_pending_data_chunks,
            max_pending_data_bytes,
            pending_data_bytes: 0,
            data: VecDeque::new(),
            control: VecDeque::new(),
            dropped_data_chunks: 0,
            dropped_data_bytes: 0,
        }
    }

    /// Attempts to enqueue a data chunk without blocking.
    ///
    /// When the bounded data queue would exceed `max_pending_data_chunks` or
    /// `max_pending_data_bytes`, the chunk is dropped immediately, drop
    /// counters are updated, and `false` is returned. The reserved control lane
    /// is never touched.
    pub fn try_send_data(&mut self, chunk: DataChunk) -> bool {
        let chunk_len = chunk.bytes.len();
        if self.data.len() >= self.max_pending_data_chunks
            || self.pending_data_bytes.saturating_add(chunk_len) > self.max_pending_data_bytes
        {
            self.dropped_data_chunks = self.dropped_data_chunks.saturating_add(1);
            self.dropped_data_bytes = self.dropped_data_bytes.saturating_add(chunk_len as u64);
            return false;
        }
        self.pending_data_bytes = self.pending_data_bytes.saturating_add(chunk_len);
        self.data.push_back(chunk);
        true
    }

    /// Enqueues a message onto the reserved control lane.
    ///
    /// Control messages are never dropped or displaced by data traffic. Each
    /// leaf job emits a strictly bounded finite set of control messages
    /// (`Started` <= 1, `StageDone` <= `stages`, `BudgetExceeded` <= 3,
    /// `GraceExpired` <= 1, terminal <= 1, and `Summary` <= 1 — `O(stages + 7)`
    /// messages per job, independent of raw output volume).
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
}

/// Policy applied once a bounded stream drain exceeds the job-level output
/// byte budget.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum DrainPolicy {
    /// Return immediately with [`DrainStopReason::OutputBudgetExceeded`] once
    /// the budget ceiling is crossed (suited for synthetic infinite readers).
    StopOnBudget,
    /// After signaling the one-shot budget crossing, keep draining the reader
    /// in `O(1)` count-only discard mode via [`OutputPipeline::discard_raw_bytes`]
    /// without enqueueing to [`OutputChannel`]'s data lane until `Eof`,
    /// `WouldBlock`, `IoError`, or `stop_flag`, so a cooperatively stopping
    /// worker never deadlocks on a full OS pipe.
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
    pub chunk_size: usize,
}

impl DrainOptions {
    /// Creates drain options for `stream`, `policy`, and `chunk_size`.
    pub const fn new(stream: StreamKind, policy: DrainPolicy, chunk_size: usize) -> Self {
        Self {
            stream,
            policy,
            chunk_size,
        }
    }
}

/// Reason a bounded stream drain stopped reading.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum DrainStopReason {
    /// Reader reached end-of-file.
    Eof,
    /// Stop flag was set before reading the next chunk.
    StopRequested,
    /// Output pipeline crossed its job-level `max_total_output_bytes` ceiling
    /// under [`DrainPolicy::StopOnBudget`].
    OutputBudgetExceeded,
    /// Non-blocking reader returned [`io::ErrorKind::WouldBlock`].
    WouldBlock,
    /// Reader returned an unrecoverable I/O error.
    IoError(io::ErrorKind),
}

/// Summary returned by [`drain_reader_bounded`] and [`drain_reader_to_channel`].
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
}

/// Drains `reader` in fixed-size chunks into `pipeline` without buffering the
/// full stream in memory.
///
/// Checks `stop_flag` before every `read()` call and handles
/// [`io::ErrorKind::WouldBlock`] cleanly. Waking a silent blocking [`Read`]
/// (via OS `poll`, non-blocking descriptors, or closing the write end on
/// teardown) is handled by the planned host backend.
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
/// on the reserved control lane. Subsequent behavior follows `options.policy`
/// ([`DrainPolicy::StopOnBudget`] stops immediately;
/// [`DrainPolicy::DiscardAfterBudgetUntilEof`] continues count-only discarding
/// without enqueueing to the data lane).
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
            };
        }
        if budget_exceeded && options.policy == DrainPolicy::StopOnBudget {
            return DrainReport {
                reason: DrainStopReason::OutputBudgetExceeded,
                bytes_read,
                chunks_read,
                discarded_after_budget_bytes,
                output_budget_exceeded: true,
            };
        }
        match reader.read(&mut buf) {
            Ok(0) => {
                return DrainReport {
                    reason: DrainStopReason::Eof,
                    bytes_read,
                    chunks_read,
                    discarded_after_budget_bytes,
                    output_budget_exceeded: budget_exceeded,
                };
            }
            Ok(n) => {
                bytes_read = bytes_read.saturating_add(n as u64);
                chunks_read = chunks_read.saturating_add(1);
                let chunk = &buf[..n];
                if budget_exceeded {
                    pipeline.discard_raw_bytes(options.stream, chunk);
                    discarded_after_budget_bytes =
                        discarded_after_budget_bytes.saturating_add(n as u64);
                } else {
                    let crossing = pipeline.push_bytes(options.stream, chunk);
                    on_chunk(chunk, crossing);
                    if crossing.is_exceeded() {
                        budget_exceeded = true;
                        if options.policy == DrainPolicy::StopOnBudget {
                            return DrainReport {
                                reason: DrainStopReason::OutputBudgetExceeded,
                                bytes_read,
                                chunks_read,
                                discarded_after_budget_bytes,
                                output_budget_exceeded: true,
                            };
                        }
                    }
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
                };
            }
            Err(err) => {
                return DrainReport {
                    reason: DrainStopReason::IoError(err.kind()),
                    bytes_read,
                    chunks_read,
                    discarded_after_budget_bytes,
                    output_budget_exceeded: budget_exceeded,
                };
            }
        }
    }
}
