//! Split bounded data channel, reserved control lane, and non-blocking bounded
//! stream drain helpers.
//!
//! High-volume output data chunks flow through a bounded queue that drops
//! excess chunks immediately instead of blocking the producer or starving
//! lifecycle events. Control messages (`BackendEvent` and final
//! [`OutputSummary`]) use a separate reserved queue that never drops messages
//! and is prioritized ahead of queued data chunks.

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
    data: VecDeque<DataChunk>,
    control: VecDeque<ControlMessage>,
    dropped_data_chunks: u64,
    dropped_data_bytes: u64,
}

impl OutputChannel {
    /// Creates a split channel with a bounded data queue capacity of
    /// `max_pending_data_chunks` (0 drops all data chunks non-blockingly) and
    /// an isolated reserved control queue.
    pub fn new(max_pending_data_chunks: usize) -> Self {
        Self {
            max_pending_data_chunks,
            data: VecDeque::new(),
            control: VecDeque::new(),
            dropped_data_chunks: 0,
            dropped_data_bytes: 0,
        }
    }

    /// Attempts to enqueue a data chunk without blocking.
    ///
    /// When the bounded data queue is at capacity, the chunk is dropped
    /// immediately, drop counters are updated, and `false` is returned. The
    /// reserved control lane is never touched.
    pub fn try_send_data(&mut self, chunk: DataChunk) -> bool {
        if self.data.len() >= self.max_pending_data_chunks {
            self.dropped_data_chunks = self.dropped_data_chunks.saturating_add(1);
            self.dropped_data_bytes = self
                .dropped_data_bytes
                .saturating_add(chunk.bytes.len() as u64);
            return false;
        }
        self.data.push_back(chunk);
        true
    }

    /// Enqueues a message onto the reserved control lane. Control messages are
    /// never dropped or displaced by data traffic.
    pub fn send_control(&mut self, msg: ControlMessage) {
        self.control.push_back(msg);
    }

    /// Pops the next message from the reserved control lane, if any.
    pub fn try_recv_control(&mut self) -> Option<ControlMessage> {
        self.control.pop_front()
    }

    /// Pops the next chunk from the bounded data lane, if any.
    pub fn try_recv_data(&mut self) -> Option<DataChunk> {
        self.data.pop_front()
    }

    /// Pops the next message, strictly prioritizing the reserved control lane
    /// ahead of any pending data chunks.
    pub fn recv_next(&mut self) -> Option<ChannelMessage> {
        if let Some(control) = self.control.pop_front() {
            return Some(ChannelMessage::Control(control));
        }
        self.data.pop_front().map(ChannelMessage::Data)
    }

    /// Returns the configured maximum number of pending data chunks.
    pub const fn max_pending_data_chunks(&self) -> usize {
        self.max_pending_data_chunks
    }

    /// Returns the number of data chunks currently buffered.
    pub fn pending_data_chunks(&self) -> usize {
        self.data.len()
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

/// Reason a bounded stream drain stopped reading.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum DrainStopReason {
    /// Reader reached end-of-file.
    Eof,
    /// Stop flag was set before reading the next chunk.
    StopRequested,
    /// Output pipeline crossed its job-level `max_total_output_bytes` ceiling.
    OutputBudgetExceeded,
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
}

/// Drains `reader` in fixed-size chunks into `pipeline` without buffering the
/// full stream in memory.
///
/// Checks `stop_flag` before every read and stops immediately if the flag is
/// set or if `pipeline` exceeds its job-level output byte budget.
pub fn drain_reader_bounded<R: Read>(
    reader: &mut R,
    stream: StreamKind,
    pipeline: &mut OutputPipeline,
    stop_flag: &AtomicBool,
    chunk_size: usize,
) -> DrainReport {
    drain_reader_impl(reader, stream, pipeline, stop_flag, chunk_size, |_, _| {})
}

/// Drains `reader` in fixed-size chunks into both `pipeline` and `channel`.
///
/// Data chunks are forwarded via [`OutputChannel::try_send_data`] (dropping
/// non-blockingly under slow consumers). The first crossing of `pipeline`'s
/// job-level output byte budget enqueues
/// `ControlMessage::Backend(BackendEvent::BudgetExceeded { job, kind: BudgetKind::Output })`
/// on the reserved control lane and stops draining immediately.
pub fn drain_reader_to_channel<R: Read>(
    job: JobId,
    reader: &mut R,
    stream: StreamKind,
    pipeline: &mut OutputPipeline,
    channel: &mut OutputChannel,
    stop_flag: &AtomicBool,
    chunk_size: usize,
) -> DrainReport {
    drain_reader_impl(
        reader,
        stream,
        pipeline,
        stop_flag,
        chunk_size,
        |chunk, crossing| {
            let _ = channel.try_send_data(DataChunk {
                job,
                stream,
                bytes: chunk.to_vec(),
            });
            if crossing.is_newly_exceeded() {
                channel.send_control(ControlMessage::Backend(BackendEvent::BudgetExceeded {
                    job,
                    kind: BudgetKind::Output,
                }));
            }
        },
    )
}

fn drain_reader_impl<R: Read, F: FnMut(&[u8], OutputBudgetCrossing)>(
    reader: &mut R,
    stream: StreamKind,
    pipeline: &mut OutputPipeline,
    stop_flag: &AtomicBool,
    chunk_size: usize,
    mut on_chunk: F,
) -> DrainReport {
    let mut buf = vec![0u8; chunk_size.max(1)];
    let mut bytes_read = 0u64;
    let mut chunks_read = 0u64;

    loop {
        if stop_flag.load(Ordering::Acquire) {
            return DrainReport {
                reason: DrainStopReason::StopRequested,
                bytes_read,
                chunks_read,
            };
        }
        if matches!(
            pipeline.budget_status(),
            OutputBudgetStatus::Exceeded { .. }
        ) {
            return DrainReport {
                reason: DrainStopReason::OutputBudgetExceeded,
                bytes_read,
                chunks_read,
            };
        }
        match reader.read(&mut buf) {
            Ok(0) => {
                return DrainReport {
                    reason: DrainStopReason::Eof,
                    bytes_read,
                    chunks_read,
                };
            }
            Ok(n) => {
                bytes_read = bytes_read.saturating_add(n as u64);
                chunks_read = chunks_read.saturating_add(1);
                let chunk = &buf[..n];
                let crossing = pipeline.push_bytes(stream, chunk);
                on_chunk(chunk, crossing);
                if crossing.is_exceeded() {
                    return DrainReport {
                        reason: DrainStopReason::OutputBudgetExceeded,
                        bytes_read,
                        chunks_read,
                    };
                }
            }
            Err(err) if err.kind() == io::ErrorKind::Interrupted => continue,
            Err(err) => {
                return DrainReport {
                    reason: DrainStopReason::IoError(err.kind()),
                    bytes_read,
                    chunks_read,
                };
            }
        }
    }
}
