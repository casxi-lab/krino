//! Integration tests for bounded output streams, diagnostics, goal snapshots,
//! progress coalescing, job-level output byte budgets, and split data/control
//! channels.

#![forbid(unsafe_code)]

use std::io::{self, Cursor, Read};
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};

use krino_job::{
    BackendEvent, BoundedStreamBuffer, BudgetKind, CancelAck, CancelDetail, CancelReason,
    ChannelMessage, CheckRoleConfig, CheckerVerdict, CompileRoleConfig, CompletedOutcome,
    CompletionKind, ControlMessage, ControllableBackend, DataChunk, DiagnosticLog,
    DiagnosticSeverity, DrainOptions, DrainPolicy, DrainStopReason, EventOutcome, ExhaustionDetail,
    FinishReport, GoalSnapshotLog, JobBudget, JobClock, JobId, JobLayer, JobSpec, ManualClock,
    OutputBudgetCrossing, OutputBudgetStatus, OutputChannel, OutputLimitError, OutputLimits,
    OutputPipeline, ProgressTracker, ProgressUpdate, SemanticError, SeverityCounts, SnapshotDigest,
    SourcePosition, StreamKind, StreamLimit, StreamSnapshot, TerminalState, TruncationRecord,
    Versions, WorkerRole, WorkerRoleConfig, drain_reader_bounded, drain_reader_to_channel,
};

fn base_limits(stream_limit: StreamLimit) -> OutputLimits {
    OutputLimits::new(stream_limit, 32, 128, 16, 128, 100)
}

fn sample_budget(grace_period_ns: u64, max_output_bytes: Option<u64>) -> JobBudget {
    JobBudget::new(1, grace_period_ns).with_max_output_bytes(max_output_bytes)
}

fn sample_digest(tag: u8) -> SnapshotDigest {
    SnapshotDigest::new([tag; 32])
}

fn assert_stream_conservation(snap: &StreamSnapshot) {
    assert_eq!(
        snap.head.len() as u64 + snap.tail.len() as u64 + snap.dropped_bytes,
        snap.decoded_bytes + snap.discarded_raw_bytes,
        "conservation violated: {snap:?}"
    );
    assert_eq!(
        snap.dropped_bytes,
        snap.stream_dropped_bytes + snap.line_dropped_bytes + snap.discarded_raw_bytes,
        "drop split violated: {snap:?}"
    );
}

fn forward_control_to_layer(
    channel: &mut OutputChannel,
    layer: &mut JobLayer<ControllableBackend, ManualClock>,
) -> usize {
    let mut forwarded = 0;
    while let Some(msg) = channel.try_recv_control() {
        if let ControlMessage::Backend(event) = msg {
            layer.backend_mut().push_event(event);
            forwarded += 1;
        }
    }
    layer.poll_backend();
    forwarded
}

struct RepeatingReader {
    pattern: &'static [u8],
    remaining: usize,
    offset: usize,
    stop_after_reads: Option<(usize, Arc<AtomicBool>)>,
    reads: usize,
}

impl RepeatingReader {
    fn new(pattern: &'static [u8], total_bytes: usize) -> Self {
        Self {
            pattern,
            remaining: total_bytes,
            offset: 0,
            stop_after_reads: None,
            reads: 0,
        }
    }

    fn with_stop_after_reads(mut self, reads: usize, flag: Arc<AtomicBool>) -> Self {
        self.stop_after_reads = Some((reads, flag));
        self
    }
}

impl Read for RepeatingReader {
    fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
        if self.remaining == 0 || buf.is_empty() {
            return Ok(0);
        }
        let to_write = buf.len().min(self.remaining);
        for slot in &mut buf[..to_write] {
            *slot = self.pattern[self.offset];
            self.offset = (self.offset + 1) % self.pattern.len();
        }
        self.remaining -= to_write;
        self.reads += 1;
        if let Some((trigger, flag)) = &self.stop_after_reads
            && self.reads >= *trigger
        {
            flag.store(true, Ordering::Release);
        }
        Ok(to_write)
    }
}

struct ScriptedErrorReader {
    steps: Vec<io::Result<Vec<u8>>>,
    cursor: usize,
}

impl ScriptedErrorReader {
    fn new(steps: Vec<io::Result<Vec<u8>>>) -> Self {
        Self { steps, cursor: 0 }
    }
}

impl Read for ScriptedErrorReader {
    fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
        if self.cursor >= self.steps.len() {
            return Ok(0);
        }
        let idx = self.cursor;
        self.cursor += 1;
        match &self.steps[idx] {
            Ok(bytes) => {
                let n = bytes.len().min(buf.len());
                buf[..n].copy_from_slice(&bytes[..n]);
                Ok(n)
            }
            Err(err) => Err(io::Error::new(err.kind(), "scripted read failure")),
        }
    }
}

#[test]
fn stream_limit_validation_rejects_head_exceeding_max() {
    let invalid = StreamLimit::new(10).with_head_bytes(11);
    assert_eq!(
        invalid.validate(),
        Err(OutputLimitError::HeadExceedsMaxBytes {
            stream: None,
            head_bytes: 11,
            max_bytes: 10,
        })
    );
    assert!(BoundedStreamBuffer::new(StreamKind::Stdout, invalid).is_err());

    for stream in [
        StreamKind::Stdout,
        StreamKind::Stderr,
        StreamKind::CheckerLog,
    ] {
        let limits = match stream {
            StreamKind::Stdout => base_limits(StreamLimit::new(10)).with_stdout(invalid),
            StreamKind::Stderr => base_limits(StreamLimit::new(10)).with_stderr(invalid),
            StreamKind::CheckerLog => base_limits(StreamLimit::new(10)).with_checker_log(invalid),
        };
        assert_eq!(
            limits.validate(),
            Err(OutputLimitError::HeadExceedsMaxBytes {
                stream: Some(stream),
                head_bytes: 11,
                max_bytes: 10,
            })
        );
        assert!(OutputPipeline::new(limits).is_err());
    }
}

#[test]
fn exact_at_limit_and_plus_one_for_all_streams_and_line_cap() {
    for stream in [
        StreamKind::Stdout,
        StreamKind::Stderr,
        StreamKind::CheckerLog,
    ] {
        let limit = StreamLimit::new(10);
        let mut exact = BoundedStreamBuffer::new(stream, limit).expect("valid limit");
        exact.push_bytes(b"0123456789");
        exact.finish();
        assert!(!exact.truncated());
        assert_eq!(exact.total_bytes(), 10);
        assert_eq!(exact.dropped_bytes(), 0);
        assert_eq!(exact.dropped_lines(), 0);
        assert_eq!(exact.head(), "0123456789");
        assert_eq!(exact.tail(), "");
        assert_eq!(exact.render_with_marker(), "0123456789");
        assert_eq!(exact.truncation_record(), None);

        let mut plus_one = BoundedStreamBuffer::new(stream, limit).expect("valid limit");
        plus_one.push_bytes(b"0123456789A");
        plus_one.finish();
        assert!(plus_one.truncated());
        assert_eq!(plus_one.total_bytes(), 11);
        assert_eq!(plus_one.dropped_bytes(), 1);
        assert_eq!(plus_one.dropped_lines(), 0);
        assert_eq!(plus_one.head(), "01234");
        assert_eq!(plus_one.tail(), "6789A");
        assert_eq!(
            plus_one.render_with_marker(),
            "01234\n... [dropped 1 bytes, 0 lines] ...\n6789A"
        );
        assert_eq!(
            plus_one.truncation_record(),
            Some(TruncationRecord {
                stream,
                dropped_bytes: 1,
                dropped_items: 0,
                line_dropped_bytes: 0,
                truncated_lines: 0,
                discarded_raw_bytes: 0,
                discarded_lines: 0,
            })
        );
    }

    // Per-line cap exact-at-limit vs +1 byte (zero extra blank line before footer).
    let line_limit = StreamLimit::new(64).with_max_line_bytes(Some(5));
    let mut exact_line = BoundedStreamBuffer::new(StreamKind::Stdout, line_limit).expect("valid");
    exact_line.push_bytes(b"hello\nworld\n");
    exact_line.finish();
    assert!(!exact_line.truncated());
    assert_eq!(exact_line.dropped_bytes(), 0);
    assert_eq!(exact_line.head(), "hello\nworld\n");

    let mut over_line = BoundedStreamBuffer::new(StreamKind::Stdout, line_limit).expect("valid");
    over_line.push_bytes(b"hello!\nworld\n");
    over_line.finish();
    assert!(over_line.truncated());
    assert!(!over_line.stream_clipped());
    assert!(over_line.line_truncated());
    assert_eq!(over_line.total_bytes(), 13);
    assert_eq!(over_line.decoded_bytes(), 13);
    assert_eq!(over_line.dropped_bytes(), 1);
    assert_eq!(over_line.stream_dropped_bytes(), 0);
    assert_eq!(over_line.line_dropped_bytes(), 1);
    assert_eq!(over_line.dropped_lines(), 0);
    assert_eq!(over_line.truncated_lines(), 1);
    assert_eq!(over_line.head(), "hello\nworld\n");
    assert_eq!(over_line.tail(), "");
    assert_eq!(
        over_line.render_with_marker(),
        "hello\nworld\n... [line limit dropped 1 bytes across 1 lines] ..."
    );
    assert_stream_conservation(&over_line.snapshot());

    // Combined stream head/tail clipping AND per-line clipping render distinct markers cleanly.
    let both_limit = StreamLimit::new(8)
        .with_head_bytes(4)
        .with_max_line_bytes(Some(3));
    let mut both = BoundedStreamBuffer::new(StreamKind::Stdout, both_limit).expect("valid");
    both.push_bytes(b"12345\nabcdef\nxyz\n");
    both.finish();
    let both_snap = both.snapshot();
    assert!(both_snap.truncated);
    assert!(both_snap.stream_clipped);
    assert!(both_snap.line_truncated);
    assert_eq!(both_snap.truncated_lines, 2);
    assert_eq!(both_snap.line_dropped_bytes, 5); // "45" (2) + "def" (3)
    assert_eq!(both_snap.head, "123\n");
    assert_eq!(both_snap.tail, "xyz\n");
    assert_eq!(both_snap.stream_dropped_bytes, 4); // "abc\n"
    assert_eq!(both_snap.dropped_lines, 1);
    assert_stream_conservation(&both_snap);
    assert_eq!(
        both_snap.render_with_marker(),
        "123\n... [dropped 4 bytes, 1 lines] ...\nxyz\n... [line limit dropped 5 bytes across 2 lines] ..."
    );
}

#[test]
fn head_tail_retention_dropped_lines_discard_latch_and_marker_placement() {
    // Head + tail with multiple dropped lines in the middle (no extra blank line).
    let limit = StreamLimit::new(12).with_head_bytes(6);
    let mut buf = BoundedStreamBuffer::new(StreamKind::Stdout, limit).expect("valid");
    let input = "line1\nline2\nline3\nline4\n";
    buf.push_bytes(input.as_bytes());
    buf.finish();
    let snap = buf.snapshot();
    assert!(snap.truncated);
    assert!(snap.non_terminal_output);
    assert_eq!(snap.head, "line1\n");
    assert_eq!(snap.tail, "line4\n");
    assert_eq!(snap.dropped_bytes, 12);
    assert_eq!(snap.stream_dropped_bytes, 12);
    assert_eq!(snap.dropped_lines, 2);
    assert_eq!(snap.discarded_lines, 0);
    assert_stream_conservation(&snap);
    assert_eq!(
        snap.render_with_marker(),
        "line1\n... [dropped 12 bytes, 2 lines] ...\nline4\n"
    );

    // Head+tail clipped THEN post-budget discarded: discard marker appears strictly AFTER tail,
    // and subsequent push_bytes calls route to discard mode without growing head or tail.
    buf.discard_raw_bytes(b"overflow1\noverflow2\n");
    buf.push_bytes(b"late_push\n");
    let after_discard = buf.snapshot();
    assert_eq!(after_discard.head, "line1\n");
    assert_eq!(after_discard.tail, "line4\n");
    assert!(after_discard.head.len() + after_discard.tail.len() <= 12);
    assert_eq!(after_discard.stream_dropped_bytes, 12);
    assert_eq!(after_discard.dropped_lines, 2);
    assert_eq!(after_discard.discarded_raw_bytes, 30);
    assert_eq!(after_discard.discarded_lines, 3);
    assert_eq!(after_discard.dropped_bytes, 42);
    assert_stream_conservation(&after_discard);
    assert_eq!(
        after_discard.render_with_marker(),
        "line1\n... [dropped 12 bytes, 2 lines] ...\nline4\n... [output budget exceeded: discarded 30 raw bytes, 3 lines] ..."
    );

    // Direct push_bytes after discard_raw_bytes on an unclipped buffer also latches discard mode
    // so retained bytes never exceed max_bytes.
    let mut latched =
        BoundedStreamBuffer::new(StreamKind::Stderr, StreamLimit::new(8)).expect("valid");
    latched.push_bytes(b"hi");
    latched.discard_raw_bytes(b"discard\n");
    latched.push_bytes(b"0123456789abcdef\n");
    let latched_snap = latched.snapshot();
    assert!(!latched_snap.stream_clipped);
    assert_eq!(latched_snap.head, "hi");
    assert_eq!(latched_snap.tail, "");
    assert_eq!(latched_snap.discarded_raw_bytes, 25);
    assert_eq!(latched_snap.discarded_lines, 2);
    assert_stream_conservation(&latched_snap);
    assert_eq!(
        latched_snap.render_with_marker(),
        "hi\n... [output budget exceeded: discarded 25 raw bytes, 2 lines] ..."
    );

    // Empty discard_raw_bytes(b"") still latches discard mode for subsequent push_bytes calls.
    let mut empty_latch =
        BoundedStreamBuffer::new(StreamKind::Stdout, StreamLimit::new(16)).expect("valid");
    empty_latch.discard_raw_bytes(b"");
    assert!(!empty_latch.truncated());
    empty_latch.push_bytes(b"hello");
    assert!(empty_latch.truncated());
    assert_eq!(empty_latch.head(), "");
    assert_eq!(empty_latch.tail(), "");
    assert_eq!(empty_latch.discarded_raw_bytes(), 5);
    assert_stream_conservation(&empty_latch.snapshot());

    // OutputPipeline::discard_raw_bytes returns NewlyExceeded when it first crosses budget.
    let mut direct_pipe =
        OutputPipeline::new(base_limits(StreamLimit::new(16)).with_max_total_output_bytes(Some(5)))
            .expect("valid");
    assert_eq!(
        direct_pipe.discard_raw_bytes(StreamKind::Stdout, b"12345"),
        OutputBudgetCrossing::WithinBudget
    );
    assert_eq!(
        direct_pipe.discard_raw_bytes(StreamKind::Stdout, b"6\n"),
        OutputBudgetCrossing::NewlyExceeded {
            total_bytes: 7,
            limit_bytes: 5,
        }
    );
    assert_eq!(
        direct_pipe.discard_raw_bytes(StreamKind::Stdout, b"7"),
        OutputBudgetCrossing::AlreadyExceeded {
            total_bytes: 8,
            limit_bytes: 5,
        }
    );
    assert_eq!(direct_pipe.stdout().discarded_lines(), 1);

    // Zero-byte retention limit drops every byte and tracks lines cleanly.
    let mut zero =
        BoundedStreamBuffer::new(StreamKind::Stderr, StreamLimit::new(0)).expect("valid");
    zero.push_bytes(b"a\nb\nc");
    zero.finish();
    assert!(zero.truncated());
    assert_eq!(zero.head(), "");
    assert_eq!(zero.tail(), "");
    assert_eq!(zero.total_bytes(), 5);
    assert_eq!(zero.dropped_bytes(), 5);
    assert_eq!(zero.dropped_lines(), 2);
    assert_eq!(
        zero.render_with_marker(),
        "... [dropped 5 bytes, 2 lines] ..."
    );

    // Head-only (tail_bytes == 0).
    let head_only = StreamLimit::new(5).with_head_bytes(5);
    let mut ho = BoundedStreamBuffer::new(StreamKind::Stdout, head_only).expect("valid");
    ho.push_bytes(b"abcde\nfgh");
    ho.finish();
    assert_eq!(ho.head(), "abcde");
    assert_eq!(ho.tail(), "");
    assert_eq!(ho.dropped_bytes(), 4);
    assert_eq!(ho.dropped_lines(), 1);
    assert_eq!(
        ho.render_with_marker(),
        "abcde\n... [dropped 4 bytes, 1 lines] ..."
    );

    // Tail-only (head_bytes == 0).
    let tail_only = StreamLimit::new(5).with_head_bytes(0);
    let mut to = BoundedStreamBuffer::new(StreamKind::Stdout, tail_only).expect("valid");
    to.push_bytes(b"abc\ndefgh");
    to.finish();
    assert_eq!(to.head(), "");
    assert_eq!(to.tail(), "defgh");
    assert_eq!(to.dropped_bytes(), 4);
    assert_eq!(to.dropped_lines(), 1);
    assert_eq!(
        to.render_with_marker(),
        "... [dropped 4 bytes, 1 lines] ...\ndefgh"
    );
}

#[test]
fn utf8_boundaries_chunk_splits_and_invalid_utf8_never_panic() {
    // 2-, 3-, and 4-byte UTF-8 codepoints crossing head and tail boundaries.
    // "ab" (2) + "é" (2) + "€" (3) + "😀" (4) + "z" (1) = 12 bytes.
    let multi = "abé€😀z";
    assert_eq!(multi.len(), 12);

    // Feed byte-by-byte across every chunk split for all capacities 0..=14.
    for max_bytes in 0..=14 {
        for head_bytes in 0..=max_bytes {
            let limit = StreamLimit::new(max_bytes).with_head_bytes(head_bytes);
            let mut single_chunk =
                BoundedStreamBuffer::new(StreamKind::Stdout, limit).expect("valid");
            single_chunk.push_bytes(multi.as_bytes());
            single_chunk.finish();

            let mut byte_by_byte =
                BoundedStreamBuffer::new(StreamKind::Stdout, limit).expect("valid");
            for b in multi.as_bytes() {
                byte_by_byte.push_bytes(&[*b]);
            }
            byte_by_byte.finish();

            let s1 = single_chunk.snapshot();
            let s2 = byte_by_byte.snapshot();
            assert_eq!(s1, s2, "mismatch for max={max_bytes} head={head_bytes}");
            assert_eq!(s1.total_bytes, 12);
            if s1.truncated {
                assert!(s1.head.len() <= head_bytes);
                assert!(s1.tail.len() <= max_bytes - head_bytes);
            } else {
                assert!(s1.head.len() <= max_bytes);
                assert!(s1.tail.is_empty());
            }
            assert_stream_conservation(&s1);
        }
    }

    // Per-line cap cutting across a 3-byte codepoint drops the rest of the line cleanly.
    let line_cap = StreamLimit::new(64).with_max_line_bytes(Some(4));
    let mut line_buf = BoundedStreamBuffer::new(StreamKind::Stdout, line_cap).expect("valid");
    line_buf.push_bytes("ab€z\nok\n".as_bytes());
    line_buf.finish();
    assert!(line_buf.truncated());
    assert_eq!(line_buf.head(), "ab\nok\n");
    assert_eq!(line_buf.dropped_bytes(), 4); // '€' (3) + 'z' (1)
    assert_stream_conservation(&line_buf.snapshot());

    // Invalid UTF-8 bytes (0xFF, lone continuation 0x80, overlong 0xC0 0xAF,
    // truncated prefix 0xE2 0x82 followed by ASCII and at EOF).
    let invalid_samples: &[&[u8]] = &[
        b"\xff",
        b"\x80",
        b"\xc0\xaf",
        b"ok\xe2\x82end",
        b"tail\xe2\x82",
        b"\xf0\x9f\x98ab\xff\x80\xf0\x9f",
    ];
    for &sample in invalid_samples {
        let mut whole = BoundedStreamBuffer::new(StreamKind::Stderr, StreamLimit::new(64))
            .expect("valid limit");
        whole.push_bytes(sample);
        whole.finish();

        let mut split = BoundedStreamBuffer::new(StreamKind::Stderr, StreamLimit::new(64))
            .expect("valid limit");
        for &b in sample {
            split.push_bytes(&[b]);
        }
        split.finish();

        assert_eq!(whole.head(), split.head());
        assert_eq!(whole.head(), String::from_utf8_lossy(sample));
        assert_eq!(whole.total_bytes(), sample.len() as u64);
        assert_eq!(split.total_bytes(), sample.len() as u64);
        assert_stream_conservation(&whole.snapshot());
    }

    // Tiny buffer with invalid UTF-8 never panics and stays valid UTF-8.
    let mut tiny = BoundedStreamBuffer::new(StreamKind::Stderr, StreamLimit::new(2)).expect("ok");
    tiny.push_bytes(b"\xff\x80\xe2\x82");
    tiny.finish();
    assert!(tiny.truncated());
    assert_eq!(tiny.total_bytes(), 4);
    assert!(tiny.head().len() <= 1);
    assert!(tiny.tail().len() <= 1);
    assert!(tiny.dropped_bytes() >= 4);
    assert_stream_conservation(&tiny.snapshot());

    // Invalid UTF-8 exact-at-limit (2 raw bytes -> 6 decoded UTF-8 bytes of U+FFFD)
    // vs +1 invalid byte (3 raw bytes -> 9 decoded UTF-8 bytes, 3 dropped).
    let mut invalid_exact =
        BoundedStreamBuffer::new(StreamKind::Stderr, StreamLimit::new(6)).expect("valid");
    invalid_exact.push_bytes(b"\xff\xfe");
    invalid_exact.finish();
    let exact_snap = invalid_exact.snapshot();
    assert!(!exact_snap.truncated);
    assert_eq!(exact_snap.total_bytes, 2);
    assert_eq!(exact_snap.decoded_bytes, 6);
    assert_eq!(exact_snap.discarded_raw_bytes, 0);
    assert_eq!(exact_snap.dropped_bytes, 0);
    assert_eq!(exact_snap.head, "\u{FFFD}\u{FFFD}");
    assert_eq!(exact_snap.tail, "");
    assert_stream_conservation(&exact_snap);

    let mut invalid_plus_one =
        BoundedStreamBuffer::new(StreamKind::Stderr, StreamLimit::new(6)).expect("valid");
    invalid_plus_one.push_bytes(b"\xff\xfe\x80");
    invalid_plus_one.finish();
    let over_snap = invalid_plus_one.snapshot();
    assert!(over_snap.truncated);
    assert!(over_snap.stream_clipped);
    assert_eq!(over_snap.total_bytes, 3);
    assert_eq!(over_snap.decoded_bytes, 9);
    assert_eq!(over_snap.discarded_raw_bytes, 0);
    assert_eq!(over_snap.dropped_bytes, 3);
    assert_eq!(over_snap.stream_dropped_bytes, 3);
    assert_eq!(over_snap.line_dropped_bytes, 0);
    assert_eq!(over_snap.head, "\u{FFFD}");
    assert_eq!(over_snap.tail, "\u{FFFD}");
    assert_stream_conservation(&over_snap);

    // Multi-byte UTF-8 prefix split right across the budget-crossing boundary into discard mode.
    let mut split_pipe =
        OutputPipeline::new(base_limits(StreamLimit::new(32)).with_max_total_output_bytes(Some(3)))
            .expect("valid");
    // 4 raw bytes ("ok" + first 2 bytes of '€') crosses budget of 3 while leaving 2 pending bytes.
    assert_eq!(
        split_pipe.push_stdout(b"ok\xe2\x82"),
        OutputBudgetCrossing::NewlyExceeded {
            total_bytes: 4,
            limit_bytes: 3,
        }
    );
    assert_eq!(
        split_pipe.discard_raw_bytes(StreamKind::Stdout, b"\xacmore\n"),
        OutputBudgetCrossing::AlreadyExceeded {
            total_bytes: 10,
            limit_bytes: 3,
        }
    );
    let split_snap = split_pipe.stdout().snapshot();
    assert_eq!(split_snap.head, "ok");
    assert_eq!(split_snap.tail, "");
    assert_eq!(split_snap.total_bytes, 10);
    assert_eq!(split_snap.decoded_bytes, 2);
    assert_eq!(split_snap.discarded_raw_bytes, 8); // 2 pending + 6 discarded
    assert_eq!(split_snap.discarded_lines, 1);
    assert_stream_conservation(&split_snap);
}

#[test]
fn diagnostics_exact_limits_5000_flood_ordering_and_oversized_entry() {
    // Exact-at-limit vs +1 on max_diagnostics AND max_diagnostic_bytes.
    let mut exact = DiagnosticLog::new(3, 5);
    exact.push(
        DiagnosticSeverity::Error,
        Some(SourcePosition::new(1, 1)),
        "exact", // 5 bytes == max_diagnostic_bytes
    );
    exact.push(
        DiagnosticSeverity::Warning,
        Some(SourcePosition::new(2, 1)),
        "warn1!", // 6 bytes == max_diagnostic_bytes + 1 -> drops 1 byte
    );
    exact.push(
        DiagnosticSeverity::Info,
        Some(SourcePosition::new(3, 1)),
        "info1",
    );
    assert_eq!(exact.len(), 3);
    assert!(!exact.is_empty());
    assert_eq!(exact.dropped_diagnostics(), 0);
    assert_eq!(exact.dropped_bytes(), 1);
    let exact_items: Vec<_> = exact.iter().collect();
    assert_eq!(exact_items[0].message, "exact");
    assert!(!exact_items[0].truncated);
    assert_eq!(exact_items[1].message, "warn1");
    assert_eq!(exact_items[1].original_bytes, 6);
    assert!(exact_items[1].truncated);

    exact.push(
        DiagnosticSeverity::Error,
        Some(SourcePosition::new(4, 1)),
        "err2",
    );
    assert_eq!(exact.len(), 3);
    assert_eq!(exact.dropped_diagnostics(), 1);
    assert_eq!(exact.dropped_bytes(), 5);
    assert_eq!(
        exact.severity_counts(),
        SeverityCounts {
            error: 2,
            warning: 1,
            info: 1,
        }
    );
    assert_eq!(exact.severity_counts().total(), 4);

    // 5,000-diagnostic flood: exact severity counts, bounded O(max_diagnostics)
    // retention, deterministic earliest source-position ordering.
    let mut flood = DiagnosticLog::new(50, 32);
    for i in (0u32..5_000).rev() {
        let sev = match i % 3 {
            0 => DiagnosticSeverity::Error,
            1 => DiagnosticSeverity::Warning,
            _ => DiagnosticSeverity::Info,
        };
        let pos = if i == 4_999 {
            None
        } else {
            Some(SourcePosition::new(i + 1, (i % 80) + 1))
        };
        flood.push(sev, pos, &format!("diagnostic-{i}"));
    }
    assert_eq!(flood.len(), 50);
    assert_eq!(flood.dropped_diagnostics(), 4_950);
    assert_eq!(flood.severity_counts().total(), 5_000);
    assert_eq!(flood.severity_counts().error, 1_667);
    assert_eq!(flood.severity_counts().warning, 1_667);
    assert_eq!(flood.severity_counts().info, 1_666);

    let retained: Vec<_> = flood.iter().collect();
    assert_eq!(retained.len(), 50);
    for (idx, diag) in retained.iter().enumerate() {
        assert_eq!(
            diag.position,
            Some(SourcePosition::new(idx as u32 + 1, (idx as u32 % 80) + 1))
        );
    }

    // Oversized single diagnostic truncates at UTF-8 boundary without losing others.
    let mut single_over = DiagnosticLog::new(4, 5);
    single_over.push(
        DiagnosticSeverity::Error,
        Some(SourcePosition::new(1, 1)),
        "ab😀cd",
    );
    single_over.push(
        DiagnosticSeverity::Info,
        Some(SourcePosition::new(2, 1)),
        "ok",
    );
    let items: Vec<_> = single_over.iter().collect();
    assert_eq!(items.len(), 2);
    assert_eq!(items[0].message, "ab");
    assert_eq!(items[0].original_bytes, 8);
    assert!(items[0].truncated);
    assert_eq!(items[1].message, "ok");
    assert!(!items[1].truncated);
    assert_eq!(single_over.dropped_bytes(), 6);

    // Zero retention capacity still preserves exact severity totals.
    let mut zero = DiagnosticLog::new(0, 16);
    zero.push(DiagnosticSeverity::Warning, None, "hidden");
    assert!(zero.is_empty());
    assert_eq!(zero.dropped_diagnostics(), 1);
    assert_eq!(zero.dropped_bytes(), 6);
    assert_eq!(zero.severity_counts().warning, 1);
}

#[test]
fn goal_snapshots_exact_limits_plus_one_and_utf8_truncation() {
    // Exact-at-limit vs +1 byte on max_goal_bytes (ASCII) and multi-byte UTF-8 boundary.
    let mut log = GoalSnapshotLog::new(3, 6);
    log.push(0, "goal0!"); // exact 6 bytes
    log.push(1, "goal0!+"); // 7 bytes == max_goal_bytes + 1 -> drops 1 byte
    log.push(2, "abcd€x"); // 8 bytes; byte 6 lands inside '€' -> floor boundary at 4 ("abcd")
    assert_eq!(log.len(), 3);
    assert!(!log.is_empty());
    assert_eq!(log.total_goals(), 3);
    assert_eq!(log.dropped_goals(), 0);
    assert_eq!(log.dropped_bytes(), 5); // 1 + 4
    assert_eq!(log.goals()[0].text, "goal0!");
    assert!(!log.goals()[0].truncated);
    assert_eq!(log.goals()[1].text, "goal0!");
    assert_eq!(log.goals()[1].original_bytes, 7);
    assert!(log.goals()[1].truncated);
    assert_eq!(log.goals()[2].text, "abcd");
    assert_eq!(log.goals()[2].original_bytes, 8);
    assert!(log.goals()[2].truncated);

    // +1 goal beyond max_goals is dropped, but total_goals remains exact.
    log.push(3, "fourth");
    assert_eq!(log.len(), 3);
    assert_eq!(log.total_goals(), 4);
    assert_eq!(log.dropped_goals(), 1);
    assert_eq!(log.dropped_bytes(), 11); // 5 + 6
}

#[test]
fn progress_tracker_coalesces_bounds_phase_and_keeps_monotonic_watermark() {
    let mut clock = ManualClock::new(1_000);
    let mut tracker = ProgressTracker::new(500, 6);
    assert_eq!(tracker.min_interval_ns(), 500);
    assert_eq!(tracker.max_phase_bytes(), 6);
    assert!(!tracker.has_unemitted_latest());

    // First update emits immediately; phase truncated at UTF-8 boundary ("abcd€z" -> "abcd").
    let first = tracker
        .record(ProgressUpdate::new("abcd€z", 1, Some(10), clock.now_ns()))
        .expect("first update emits");
    assert_eq!(first.phase, "abcd");
    assert_eq!(tracker.emitted(), 1);
    assert_eq!(tracker.coalesced(), 0);
    assert!(!tracker.has_unemitted_latest());

    // Burst within 500ns coalesces to latest in O(max_phase_bytes) memory.
    clock.advance_ns(100);
    assert_eq!(
        tracker.record(ProgressUpdate::new("elab", 2, Some(10), clock.now_ns())),
        None
    );
    assert!(tracker.has_unemitted_latest());
    clock.advance_ns(200);
    assert_eq!(
        tracker.record(ProgressUpdate::new("elab", 3, Some(10), clock.now_ns())),
        None
    );
    clock.advance_ns(199); // t = 1_499 < 1_500
    assert_eq!(
        tracker.record(ProgressUpdate::new("elab", 4, Some(10), clock.now_ns())),
        None
    );
    assert_eq!(tracker.coalesced(), 3);
    assert_eq!(tracker.latest().map(|u| u.completed), Some(4));

    // Reaching exact interval boundary emits immediately and clears has_unemitted_latest.
    clock.advance_ns(1); // t = 1_500
    let emitted = tracker
        .record(ProgressUpdate::new("elab", 5, Some(10), clock.now_ns()))
        .expect("emits at interval boundary");
    assert_eq!(emitted.completed, 5);
    assert_eq!(tracker.emitted(), 2);
    assert_eq!(tracker.coalesced(), 3);
    assert!(!tracker.has_unemitted_latest());

    // Trailing coalesced update is retrievable via take_latest(), and an older timestamp
    // arriving AFTER take_latest() does NOT regress latest because max_seen_ns is preserved.
    clock.advance_ns(50); // t = 1_550
    assert_eq!(
        tracker.record(ProgressUpdate::new("check", 10, Some(10), clock.now_ns())),
        None
    );
    assert!(tracker.has_unemitted_latest());
    let final_update = tracker.take_latest().expect("latest progress retained");
    assert_eq!(final_update.phase, "check");
    assert_eq!(final_update.completed, 10);
    assert_eq!(final_update.timestamp_ns, 1_550);
    assert!(!tracker.has_unemitted_latest());
    assert_eq!(tracker.latest(), None);

    // Stale t = 1_510 < max_seen_ns(1_550) after take_latest() leaves latest() == None.
    assert_eq!(
        tracker.record(ProgressUpdate::new("stale", 2, Some(10), 1_510)),
        None
    );
    assert_eq!(tracker.latest(), None);
    assert!(!tracker.has_unemitted_latest());
    assert_eq!(tracker.coalesced(), 5);

    // Newer timestamp t = 1_600 still works cleanly after take_latest(), and a large-capacity
    // coalesced phase string is truncated and shrunk so spare capacity is not retained.
    let mut huge_phase = String::with_capacity(65_536);
    huge_phase.push_str(&"x".repeat(65_536));
    assert_eq!(
        tracker.record(ProgressUpdate::new(huge_phase, 10, Some(10), 1_600)),
        None
    );
    assert!(tracker.has_unemitted_latest());
    let shrunk = tracker.latest().expect("latest coalesced update");
    assert_eq!(shrunk.timestamp_ns, 1_600);
    assert_eq!(shrunk.phase, "xxxxxx");
    assert!(shrunk.phase.len() <= tracker.max_phase_bytes());
    assert!(shrunk.phase.capacity() < 4096);
}

#[test]
fn checker_log_truncation_and_ansi_never_alter_structured_verdict() {
    let mut layer = JobLayer::new(ControllableBackend::new(), ManualClock::new(0));
    let session = layer.open_session().expect("open session");
    let versions = Versions::new(1, 0, 0);

    // Checking parent with one leaf Check child whose checker_log overflows with ANSI text.
    let parent = layer
        .submit_composite(
            JobSpec::check_parent(session, versions, 1),
            WorkerRole::Check,
            sample_budget(200, None),
            sample_digest(0xA1),
        )
        .expect("submit checking parent");
    let child = layer
        .submit_single(
            JobSpec::single(session, versions).with_parent(parent),
            WorkerRoleConfig::Check(CheckRoleConfig::new()),
            sample_budget(200, None),
            sample_digest(0xA2),
        )
        .expect("submit check leaf");

    let mut pipeline = OutputPipeline::new(base_limits(StreamLimit::new(16))).expect("valid");
    let ansi_payload = b"\x1b[31mERROR: fake failure\x1b[0m\n\x1b[32mstatus=ok\x1b[0m\n";
    assert_eq!(
        pipeline.push_checker_log(ansi_payload),
        OutputBudgetCrossing::WithinBudget
    );
    let summary = pipeline.finish_summary();
    assert!(summary.non_terminal_output);
    assert!(pipeline.checker_log().is_non_terminal());
    assert!(pipeline.checker_log().truncated());
    assert!(pipeline.checker_log().head().starts_with("\x1b[31m"));

    // Structured verdict Accepted drives CheckCommitted regardless of truncated ANSI log.
    layer.backend_mut().push_event(BackendEvent::Started(child));
    layer.backend_mut().push_event(BackendEvent::Finished {
        job: child,
        report: CheckerVerdict::Accepted.to_finish_report(),
    });
    layer.poll_backend();
    assert_eq!(
        layer.terminal(child),
        Some(TerminalState::Completed(CompletedOutcome::Succeeded(
            CompletionKind::Standard
        )))
    );
    assert_eq!(layer.commit_gate(parent), EventOutcome::Applied);
    assert_eq!(
        layer.terminal(parent),
        Some(TerminalState::Completed(CompletedOutcome::Succeeded(
            CompletionKind::CheckCommitted
        )))
    );
    assert_eq!(layer.committed_conclusions(), &[parent]);

    // Structured verdict Rejected yields SemanticError(CheckerRejected) even if log claims ok.
    let reject_child = layer
        .submit_single(
            JobSpec::single(session, versions),
            WorkerRoleConfig::Check(CheckRoleConfig::new()),
            sample_budget(200, None),
            sample_digest(0xA3),
        )
        .expect("submit reject check");
    let mut reject_pipe = OutputPipeline::new(base_limits(StreamLimit::new(16))).expect("valid");
    assert_eq!(
        reject_pipe.push_checker_log(b"\x1b[32mall checks green and complete\x1b[0m"),
        OutputBudgetCrossing::WithinBudget
    );
    let reject_summary = reject_pipe.finish_summary();
    assert!(reject_summary.non_terminal_output);
    assert!(reject_summary.has_truncation());

    layer
        .backend_mut()
        .push_event(BackendEvent::Started(reject_child));
    layer.backend_mut().push_event(BackendEvent::Finished {
        job: reject_child,
        report: CheckerVerdict::Rejected.to_finish_report(),
    });
    layer.poll_backend();
    assert_eq!(
        layer.terminal(reject_child),
        Some(TerminalState::Completed(CompletedOutcome::SemanticError(
            SemanticError::CheckerRejected
        )))
    );
}

#[test]
fn dual_limit_end_to_end_wired_through_for_budget_drain_channel_and_job_layer() {
    let clock = ManualClock::new(100);
    let mut layer = JobLayer::new(ControllableBackend::new(), clock.clone());
    let session = layer.open_session().expect("open session");
    let versions = Versions::new(1, 0, 0);
    let role = WorkerRoleConfig::Compile(CompileRoleConfig::document_default());
    let stop_none = AtomicBool::new(false);

    // 1. Per-stream retention truncation with for_budget overriding a prior Some(...) to None -> succeeds.
    let unbudgeted = sample_budget(500, None);
    let job_retained = layer
        .submit_single(
            JobSpec::single(session, versions),
            role,
            unbudgeted,
            sample_digest(0x10),
        )
        .expect("submit");
    let mut pipe_retained = OutputPipeline::for_budget(
        base_limits(StreamLimit::new(12)).with_max_total_output_bytes(Some(4)),
        &unbudgeted,
    )
    .expect("valid");
    assert_eq!(pipe_retained.limits().max_total_output_bytes, None);
    let mut chan_retained = OutputChannel::new(8, 1024);
    let mut r_retained = Cursor::new(b"0123456789abcdefghijklmnopqrstuvwxyz".to_vec());
    let rep_retained = drain_reader_to_channel(
        job_retained,
        &mut r_retained,
        &mut pipe_retained,
        &mut chan_retained,
        &stop_none,
        DrainOptions::new(StreamKind::Stdout, DrainPolicy::StopOnBudget, 16),
    );
    assert_eq!(rep_retained.reason, DrainStopReason::Eof);
    assert!(!rep_retained.output_budget_exceeded);
    assert!(!rep_retained.budget_newly_exceeded);
    let summary_retained = pipe_retained.finish_summary();
    assert!(!summary_retained.output_budget_exceeded);
    assert_eq!(summary_retained.truncations.len(), 1);
    assert_eq!(summary_retained.truncations[0].stream, StreamKind::Stdout);
    assert_eq!(summary_retained.truncations[0].dropped_bytes, 24);
    assert_eq!(forward_control_to_layer(&mut chan_retained, &mut layer), 0);

    layer
        .backend_mut()
        .push_event(BackendEvent::Started(job_retained));
    layer.backend_mut().push_event(BackendEvent::Finished {
        job: job_retained,
        report: FinishReport::CompletedOk,
    });
    layer.poll_backend();
    assert_eq!(
        layer.terminal(job_retained),
        Some(TerminalState::Completed(CompletedOutcome::Succeeded(
            CompletionKind::Standard
        )))
    );

    // 2. Job-level max_output_bytes exact-at-limit via for_budget(None -> Some(32)) + drain_reader_to_channel -> succeeds.
    let exact_budget = sample_budget(500, Some(32));
    let job_exact = layer
        .submit_single(
            JobSpec::single(session, versions),
            role,
            exact_budget,
            sample_digest(0x11),
        )
        .expect("submit");
    let mut pipe_exact =
        OutputPipeline::for_budget(base_limits(StreamLimit::new(12)), &exact_budget)
            .expect("valid");
    assert_eq!(pipe_exact.limits().max_total_output_bytes, Some(32));
    let mut chan_exact = OutputChannel::new(8, 1024);
    let mut r_out = Cursor::new(vec![b'x'; 20]);
    let mut r_err = Cursor::new(vec![b'y'; 12]);
    let rep_out = drain_reader_to_channel(
        job_exact,
        &mut r_out,
        &mut pipe_exact,
        &mut chan_exact,
        &stop_none,
        DrainOptions::new(StreamKind::Stdout, DrainPolicy::StopOnBudget, 16),
    );
    let rep_err = drain_reader_to_channel(
        job_exact,
        &mut r_err,
        &mut pipe_exact,
        &mut chan_exact,
        &stop_none,
        DrainOptions::new(StreamKind::Stderr, DrainPolicy::StopOnBudget, 16),
    );
    assert_eq!(rep_out.reason, DrainStopReason::Eof);
    assert_eq!(rep_err.reason, DrainStopReason::Eof);
    assert_eq!(pipe_exact.budget_status(), OutputBudgetStatus::WithinBudget);
    assert_eq!(forward_control_to_layer(&mut chan_exact, &mut layer), 0);

    layer
        .backend_mut()
        .push_event(BackendEvent::Started(job_exact));
    layer.backend_mut().push_event(BackendEvent::Finished {
        job: job_exact,
        report: FinishReport::CompletedOk,
    });
    layer.poll_backend();
    assert_eq!(
        layer.terminal(job_exact),
        Some(TerminalState::Completed(CompletedOutcome::Succeeded(
            CompletionKind::Standard
        )))
    );

    // 3. Job-level max_output_bytes + 1 wired end-to-end -> cooperative stop -> grace expiry -> ForceKill -> ResourceExhausted(Output, forced: true).
    let forced_budget = sample_budget(500, Some(32));
    let job_forced = layer
        .submit_single(
            JobSpec::single(session, versions),
            role,
            forced_budget,
            sample_digest(0x12),
        )
        .expect("submit");
    layer
        .backend_mut()
        .push_event(BackendEvent::Started(job_forced));
    layer.poll_backend();

    let mut pipe_forced =
        OutputPipeline::for_budget(base_limits(StreamLimit::new(12)), &forced_budget)
            .expect("valid");
    let mut chan_forced = OutputChannel::new(8, 1024);
    let mut r_forced = Cursor::new(vec![b'a'; 33]);
    let rep_forced = drain_reader_to_channel(
        job_forced,
        &mut r_forced,
        &mut pipe_forced,
        &mut chan_forced,
        &stop_none,
        DrainOptions::new(StreamKind::Stdout, DrainPolicy::StopOnBudget, 32),
    );
    assert_eq!(rep_forced.reason, DrainStopReason::OutputBudgetExceeded);
    assert!(rep_forced.budget_newly_exceeded);
    assert!(rep_forced.output_budget_exceeded);
    assert_eq!(
        pipe_forced.budget_status(),
        OutputBudgetStatus::Exceeded {
            total_bytes: 33,
            limit_bytes: 32,
        }
    );
    assert_eq!(forward_control_to_layer(&mut chan_forced, &mut layer), 1);
    assert!(layer.backend().cooperative_stops().contains(&job_forced));
    assert!(!layer.backend().force_kills().contains(&job_forced));

    clock.advance_ns(499);
    layer.tick_clock();
    assert!(!layer.backend().force_kills().contains(&job_forced));

    clock.advance_ns(1);
    layer.tick_clock();
    assert!(layer.backend().force_kills().contains(&job_forced));

    layer
        .backend_mut()
        .push_event(BackendEvent::ForcedKill(job_forced));
    layer.poll_backend();
    assert_eq!(
        layer.terminal(job_forced),
        Some(TerminalState::ResourceExhausted(ExhaustionDetail {
            kind: BudgetKind::Output,
            forced: true,
        }))
    );

    // 4. Cooperative stop after output budget crossing via channel -> ResourceExhausted(Output, forced: false).
    let coop_budget = sample_budget(500, Some(16));
    let job_coop = layer
        .submit_single(
            JobSpec::single(session, versions),
            role,
            coop_budget,
            sample_digest(0x13),
        )
        .expect("submit");
    layer
        .backend_mut()
        .push_event(BackendEvent::Started(job_coop));
    layer.poll_backend();

    let mut pipe_coop =
        OutputPipeline::for_budget(base_limits(StreamLimit::new(12)), &coop_budget).expect("valid");
    let mut chan_coop = OutputChannel::new(8, 1024);
    let mut r_coop = Cursor::new(vec![b'b'; 20]);
    let rep_coop = drain_reader_to_channel(
        job_coop,
        &mut r_coop,
        &mut pipe_coop,
        &mut chan_coop,
        &stop_none,
        DrainOptions::new(
            StreamKind::Stdout,
            DrainPolicy::DiscardAfterBudgetUntilEof,
            16,
        ),
    );
    assert_eq!(rep_coop.reason, DrainStopReason::Yielded);
    assert!(rep_coop.budget_newly_exceeded);
    assert_eq!(forward_control_to_layer(&mut chan_coop, &mut layer), 1);
    layer.backend_mut().push_event(BackendEvent::Finished {
        job: job_coop,
        report: FinishReport::BudgetStop(BudgetKind::Output),
    });
    layer.poll_backend();
    assert_eq!(
        layer.terminal(job_coop),
        Some(TerminalState::ResourceExhausted(ExhaustionDetail {
            kind: BudgetKind::Output,
            forced: false,
        }))
    );

    // 5. Prior user cancel + Output budget exceeded via channel -> Cancelled { budget_note: Some(Output) }.
    for &(forced_kill, tag) in &[(false, 0x14u8), (true, 0x15u8)] {
        let cancel_budget = sample_budget(200, Some(16));
        let job_cancel = layer
            .submit_single(
                JobSpec::single(session, versions),
                role,
                cancel_budget,
                sample_digest(tag),
            )
            .expect("submit");
        layer
            .backend_mut()
            .push_event(BackendEvent::Started(job_cancel));
        layer.poll_backend();
        assert_eq!(
            layer.cancel(job_cancel, CancelReason::UserStop),
            CancelAck::Requested
        );

        let mut pipe_cancel =
            OutputPipeline::for_budget(base_limits(StreamLimit::new(12)), &cancel_budget)
                .expect("valid");
        let mut chan_cancel = OutputChannel::new(8, 1024);
        let mut r_cancel = Cursor::new(vec![b'c'; 24]);
        let rep_cancel = drain_reader_to_channel(
            job_cancel,
            &mut r_cancel,
            &mut pipe_cancel,
            &mut chan_cancel,
            &stop_none,
            DrainOptions::new(StreamKind::Stdout, DrainPolicy::StopOnBudget, 16),
        );
        assert_eq!(rep_cancel.reason, DrainStopReason::OutputBudgetExceeded);
        assert_eq!(forward_control_to_layer(&mut chan_cancel, &mut layer), 1);

        if forced_kill {
            clock.advance_ns(200);
            layer.tick_clock();
            layer
                .backend_mut()
                .push_event(BackendEvent::ForcedKill(job_cancel));
        } else {
            layer.backend_mut().push_event(BackendEvent::Finished {
                job: job_cancel,
                report: FinishReport::Cancelled,
            });
        }
        layer.poll_backend();
        assert_eq!(
            layer.terminal(job_cancel),
            Some(TerminalState::Cancelled(CancelDetail {
                reason: CancelReason::UserStop,
                forced: forced_kill,
                budget_note: Some(BudgetKind::Output),
            }))
        );
    }
}

#[test]
fn infinite_flood_yields_on_budget_crossing_and_escalates_to_forced_kill() {
    let clock = ManualClock::new(1_000);
    let mut layer = JobLayer::new(ControllableBackend::new(), clock.clone());
    let session = layer.open_session().expect("open session");
    let budget = sample_budget(300, Some(16_384));
    let job = layer
        .submit_single(
            JobSpec::single(session, Versions::new(1, 0, 0)),
            WorkerRoleConfig::Compile(CompileRoleConfig::document_default()),
            budget,
            sample_digest(0x77),
        )
        .expect("submit");
    layer.backend_mut().push_event(BackendEvent::Started(job));
    layer.poll_backend();

    let mut infinite = io::repeat(b'x');
    let mut pipe =
        OutputPipeline::for_budget(base_limits(StreamLimit::new(256)), &budget).expect("valid");
    let mut channel = OutputChannel::new(4, 16_384);
    let stop_flag = AtomicBool::new(false);
    let opts = DrainOptions::new(
        StreamKind::Stdout,
        DrainPolicy::DiscardAfterBudgetUntilEof,
        4096,
    )
    .with_max_chunks_per_call(Some(4));

    // Zero chunk budget yields immediately without issuing any read().
    let zero_rep = drain_reader_to_channel(
        job,
        &mut infinite,
        &mut pipe,
        &mut channel,
        &stop_flag,
        opts.with_max_chunks_per_call(Some(0)),
    );
    assert_eq!(zero_rep.reason, DrainStopReason::Yielded);
    assert_eq!(zero_rep.bytes_read, 0);
    assert!(!zero_rep.budget_newly_exceeded);

    // Call 1: reads 4 chunks (16,384 bytes == exact budget) and yields due to max_chunks_per_call.
    let r1 = drain_reader_to_channel(
        job,
        &mut infinite,
        &mut pipe,
        &mut channel,
        &stop_flag,
        opts,
    );
    assert_eq!(r1.reason, DrainStopReason::Yielded);
    assert_eq!(r1.chunks_read, 4);
    assert_eq!(r1.bytes_read, 16_384);
    assert!(!r1.output_budget_exceeded);
    assert!(!r1.budget_newly_exceeded);

    // Call 2: chunk 5 crosses budget -> enqueues BudgetExceeded(Output) and yields IMMEDIATELY!
    let r2 = drain_reader_to_channel(
        job,
        &mut infinite,
        &mut pipe,
        &mut channel,
        &stop_flag,
        opts,
    );
    assert_eq!(r2.reason, DrainStopReason::Yielded);
    assert_eq!(r2.chunks_read, 1);
    assert_eq!(r2.bytes_read, 4096);
    assert!(r2.output_budget_exceeded);
    assert!(r2.budget_newly_exceeded);
    assert_eq!(r2.discarded_after_budget_bytes, 0);

    // Coordinator receives BudgetExceeded(Output) immediately despite infinite flood.
    assert_eq!(forward_control_to_layer(&mut channel, &mut layer), 1);
    assert!(layer.backend().cooperative_stops().contains(&job));
    assert!(!layer.backend().force_kills().contains(&job));

    // During cooperative grace window, caller continues bounded discard draining without
    // enqueueing extra data chunks or duplicate BudgetExceeded events while clock advances.
    let data_before_discard = channel.pending_data_chunks();
    let r3 = drain_reader_to_channel(
        job,
        &mut infinite,
        &mut pipe,
        &mut channel,
        &stop_flag,
        opts,
    );
    assert_eq!(r3.reason, DrainStopReason::Yielded);
    assert_eq!(r3.chunks_read, 4);
    assert_eq!(r3.discarded_after_budget_bytes, 16_384);
    assert!(r3.output_budget_exceeded);
    assert!(!r3.budget_newly_exceeded);
    assert_eq!(channel.pending_data_chunks(), data_before_discard);
    assert_eq!(channel.pending_control_messages(), 0);

    // Grace expires -> ForceKill -> stop_flag set -> drain halts with StopRequested -> terminal!
    clock.advance_ns(300);
    layer.tick_clock();
    assert!(layer.backend().force_kills().contains(&job));
    stop_flag.store(true, Ordering::Release);

    let r4 = drain_reader_to_channel(
        job,
        &mut infinite,
        &mut pipe,
        &mut channel,
        &stop_flag,
        opts,
    );
    assert_eq!(r4.reason, DrainStopReason::StopRequested);
    assert_eq!(r4.bytes_read, 0);

    let purged = channel.discard_pending_data_for_job(job);
    assert_eq!(purged, data_before_discard);
    assert_eq!(channel.pending_data_bytes(), 0);

    layer
        .backend_mut()
        .push_event(BackendEvent::ForcedKill(job));
    layer.poll_backend();
    assert_eq!(
        layer.terminal(job),
        Some(TerminalState::ResourceExhausted(ExhaustionDetail {
            kind: BudgetKind::Output,
            forced: true,
        }))
    );
    assert_stream_conservation(&pipe.stdout().snapshot());
}

#[test]
fn output_channel_flood_bounds_bytes_capacity_purges_jobs_and_carries_summary_drops() {
    let job = JobId::new(7).expect("non-zero job id");
    let other_job = JobId::new(8).expect("non-zero job id");
    let mut channel = OutputChannel::new(4, 4 * 64);
    assert_eq!(channel.max_pending_data_chunks(), 4);
    assert_eq!(channel.max_pending_data_bytes(), 256);

    // Flood 2,000 distinct data chunks under a slow consumer.
    let mut accepted = 0u64;
    for i in 0u64..2_000 {
        let byte_tag = (i % 251) as u8;
        let ok = channel.try_send_data(DataChunk {
            job,
            stream: StreamKind::Stdout,
            bytes: vec![byte_tag; 64],
        });
        if ok {
            accepted += 1;
        }
        assert!(channel.pending_data_chunks() <= 4);
        assert!(channel.pending_data_bytes() <= 256);
        if i == 500 {
            channel.send_control(ControlMessage::Backend(BackendEvent::BudgetExceeded {
                job,
                kind: BudgetKind::Output,
            }));
        }
        if i == 1_999 {
            channel.send_control(ControlMessage::Backend(BackendEvent::Finished {
                job,
                report: FinishReport::BudgetStop(BudgetKind::Output),
            }));
        }
    }

    assert_eq!(accepted, 4);
    assert_eq!(channel.pending_data_chunks(), 4);
    assert_eq!(channel.pending_data_bytes(), 256);
    assert_eq!(channel.dropped_data_chunks(), 1_996);
    assert_eq!(channel.dropped_data_bytes(), 1_996 * 64);

    let summary = OutputPipeline::new(base_limits(StreamLimit::new(32)))
        .expect("valid")
        .finish_summary()
        .with_channel_drops(channel.dropped_data_chunks(), channel.dropped_data_bytes());
    assert_eq!(summary.dropped_channel_chunks, 1_996);
    assert_eq!(summary.dropped_channel_bytes, 1_996 * 64);
    let summary_msg = ControlMessage::Summary {
        job,
        summary: summary.clone(),
    };
    assert_eq!(summary_msg.job_id(), job);
    channel.send_control(summary_msg);
    assert_eq!(channel.pending_control_messages(), 3);

    // All three control messages arrive strictly ahead of buffered data chunks.
    assert_eq!(
        channel.recv_next(),
        Some(ChannelMessage::Control(ControlMessage::Backend(
            BackendEvent::BudgetExceeded {
                job,
                kind: BudgetKind::Output,
            }
        )))
    );
    assert_eq!(
        channel.recv_next(),
        Some(ChannelMessage::Control(ControlMessage::Backend(
            BackendEvent::Finished {
                job,
                report: FinishReport::BudgetStop(BudgetKind::Output),
            }
        )))
    );
    assert_eq!(
        channel.recv_next(),
        Some(ChannelMessage::Control(ControlMessage::Summary {
            job,
            summary,
        }))
    );
    assert_eq!(channel.try_recv_control(), None);

    // Verify exact FIFO payloads, job IDs, and stream kinds of all 4 buffered data chunks.
    for expected_tag in 0u8..4 {
        let msg = channel.recv_next();
        assert_eq!(
            msg,
            Some(ChannelMessage::Data(DataChunk {
                job,
                stream: StreamKind::Stdout,
                bytes: vec![expected_tag; 64],
            }))
        );
    }
    assert_eq!(channel.pending_data_bytes(), 0);
    assert_eq!(channel.recv_next(), None);

    // Byte bound rejects oversized single chunk, cumulative overflow, and shrinks spare Vec capacity.
    let mut byte_bounded = OutputChannel::new(8, 10);
    assert!(!byte_bounded.try_send_data(DataChunk {
        job,
        stream: StreamKind::Stdout,
        bytes: vec![b'z'; 11],
    }));
    assert_eq!(byte_bounded.pending_data_chunks(), 0);
    assert_eq!(byte_bounded.pending_data_bytes(), 0);
    assert_eq!(byte_bounded.dropped_data_chunks(), 1);
    assert_eq!(byte_bounded.dropped_data_bytes(), 11);

    let mut oversized_cap = Vec::with_capacity(4096);
    oversized_cap.extend_from_slice(b"abcd");
    assert!(byte_bounded.try_send_data(DataChunk {
        job,
        stream: StreamKind::Stderr,
        bytes: oversized_cap,
    }));
    let dequeued = byte_bounded.try_recv_data().expect("accepted chunk");
    assert_eq!(dequeued.job, job);
    assert_eq!(dequeued.stream, StreamKind::Stderr);
    assert_eq!(dequeued.bytes, b"abcd");
    assert!(dequeued.bytes.capacity() < 4096);
    assert_eq!(byte_bounded.pending_data_bytes(), 0);

    // discard_pending_data_for_job purges only target job's chunks and frees pending_data_bytes.
    assert!(byte_bounded.try_send_data(DataChunk {
        job,
        stream: StreamKind::Stdout,
        bytes: b"aaa".to_vec(),
    }));
    assert!(byte_bounded.try_send_data(DataChunk {
        job: other_job,
        stream: StreamKind::CheckerLog,
        bytes: b"bb".to_vec(),
    }));
    assert!(byte_bounded.try_send_data(DataChunk {
        job,
        stream: StreamKind::Stderr,
        bytes: b"cccc".to_vec(),
    }));
    assert_eq!(byte_bounded.pending_data_bytes(), 9);
    assert_eq!(byte_bounded.discard_pending_data_for_job(job), 2);
    assert_eq!(byte_bounded.pending_data_chunks(), 1);
    assert_eq!(byte_bounded.pending_data_bytes(), 2);
    assert_eq!(
        byte_bounded.try_recv_data(),
        Some(DataChunk {
            job: other_job,
            stream: StreamKind::CheckerLog,
            bytes: b"bb".to_vec(),
        })
    );
    assert_eq!(byte_bounded.pending_data_bytes(), 0);

    // Zero in either bound — including (4, 0) with empty chunks — drops non-blockingly.
    let mut zero_bytes = OutputChannel::new(4, 0);
    assert!(!zero_bytes.try_send_data(DataChunk {
        job,
        stream: StreamKind::Stdout,
        bytes: Vec::new(),
    }));
    assert_eq!(zero_bytes.dropped_data_chunks(), 1);
    assert_eq!(zero_bytes.dropped_data_bytes(), 0);
    zero_bytes.send_control(ControlMessage::Backend(BackendEvent::Started(job)));
    assert_eq!(
        zero_bytes.try_recv_control(),
        Some(ControlMessage::Backend(BackendEvent::Started(job)))
    );
    assert_eq!(zero_bytes.try_recv_data(), None);

    // Multi-job per-job drop counters isolate two jobs accurately and feed into OutputSummary.
    let mut multi_job_chan = OutputChannel::new(1, 8);
    assert!(multi_job_chan.try_send_data(DataChunk {
        job,
        stream: StreamKind::Stdout,
        bytes: b"fill".to_vec(),
    }));
    assert!(!multi_job_chan.try_send_data(DataChunk {
        job,
        stream: StreamKind::Stdout,
        bytes: b"12345".to_vec(),
    }));
    assert!(!multi_job_chan.try_send_data(DataChunk {
        job: other_job,
        stream: StreamKind::Stderr,
        bytes: b"abcdefg".to_vec(),
    }));
    assert!(!multi_job_chan.try_send_data(DataChunk {
        job,
        stream: StreamKind::Stderr,
        bytes: b"xy".to_vec(),
    }));
    assert_eq!(multi_job_chan.dropped_data_chunks_for_job(job), 2);
    assert_eq!(multi_job_chan.dropped_data_bytes_for_job(job), 7);
    assert_eq!(multi_job_chan.dropped_data_chunks_for_job(other_job), 1);
    assert_eq!(multi_job_chan.dropped_data_bytes_for_job(other_job), 7);

    let (j1_chunks, j1_bytes) = multi_job_chan.take_job_drop_counts(job);
    assert_eq!((j1_chunks, j1_bytes), (2, 7));
    assert_eq!(multi_job_chan.dropped_data_chunks_for_job(job), 0);
    assert_eq!(multi_job_chan.dropped_data_bytes_for_job(job), 0);
    assert_eq!(multi_job_chan.dropped_data_chunks_for_job(other_job), 1);
    let (j2_chunks, j2_bytes) = multi_job_chan.take_job_drop_counts(other_job);
    assert_eq!((j2_chunks, j2_bytes), (1, 7));

    let j1_summary = OutputPipeline::new(base_limits(StreamLimit::new(32)))
        .expect("valid")
        .finish_summary()
        .with_channel_drops(j1_chunks, j1_bytes);
    assert!(!j1_summary.has_truncation());
    assert_eq!(j1_summary.dropped_channel_chunks, 2);
    assert_eq!(j1_summary.dropped_channel_bytes, 7);
}

#[test]
fn drain_reader_bounded_handles_16_mib_flood_all_streams_discard_wouldblock_and_errors() {
    const SIXTEEN_MIB: usize = 16 * 1024 * 1024;
    let pattern = b"0123456789abcde\n"; // 16 bytes per line

    // 1. Full 16 MiB drain without job output budget keeps O(max_bytes) memory.
    let mut flood_reader = RepeatingReader::new(pattern, SIXTEEN_MIB);
    let mut pipe = OutputPipeline::new(base_limits(StreamLimit::new(256))).expect("valid");
    let stop_flag = AtomicBool::new(false);
    let report = drain_reader_bounded(
        &mut flood_reader,
        &mut pipe,
        &stop_flag,
        DrainOptions::new(StreamKind::Stdout, DrainPolicy::StopOnBudget, 8192),
    );
    assert_eq!(report.reason, DrainStopReason::Eof);
    assert!(!report.output_budget_exceeded);
    assert!(!report.budget_newly_exceeded);
    assert_eq!(report.discarded_after_budget_bytes, 0);
    assert_eq!(report.bytes_read, SIXTEEN_MIB as u64);
    assert_eq!(pipe.total_raw_bytes(), SIXTEEN_MIB as u64);
    let snap = pipe.stdout().snapshot();
    assert!(snap.truncated);
    assert!(snap.head.len() <= 128);
    assert!(snap.tail.len() <= 128);
    assert_stream_conservation(&snap);
    assert_eq!(snap.dropped_lines, (SIXTEEN_MIB / 16 - 16) as u64);

    // 2. StopOnBudget stops 16 MiB flood immediately after crossing ceiling.
    let mut budget_reader = RepeatingReader::new(pattern, SIXTEEN_MIB);
    let mut budget_pipe = OutputPipeline::new(
        base_limits(StreamLimit::new(256)).with_max_total_output_bytes(Some(32_768)),
    )
    .expect("valid");
    let budget_report = drain_reader_bounded(
        &mut budget_reader,
        &mut budget_pipe,
        &stop_flag,
        DrainOptions::new(StreamKind::Stdout, DrainPolicy::StopOnBudget, 4096),
    );
    assert_eq!(budget_report.reason, DrainStopReason::OutputBudgetExceeded);
    assert!(budget_report.output_budget_exceeded);
    assert!(budget_report.budget_newly_exceeded);
    assert_eq!(budget_report.discarded_after_budget_bytes, 0);
    assert_eq!(budget_report.bytes_read, 36_864);
    assert_eq!(budget_report.chunks_read, 9);
    assert!(budget_report.bytes_read < SIXTEEN_MIB as u64);
    assert_eq!(
        budget_pipe.budget_status(),
        OutputBudgetStatus::Exceeded {
            total_bytes: 36_864,
            limit_bytes: 32_768,
        }
    );

    // 3. Hard-abort stop flag terminates drain promptly on stderr (leaving stdout untouched).
    let stop = Arc::new(AtomicBool::new(false));
    let mut stop_reader =
        RepeatingReader::new(pattern, SIXTEEN_MIB).with_stop_after_reads(3, Arc::clone(&stop));
    let mut stop_pipe = OutputPipeline::new(base_limits(StreamLimit::new(256))).expect("valid");
    let stop_report = drain_reader_bounded(
        &mut stop_reader,
        &mut stop_pipe,
        &stop,
        DrainOptions::new(StreamKind::Stderr, DrainPolicy::StopOnBudget, 4096),
    );
    assert_eq!(stop_report.reason, DrainStopReason::StopRequested);
    assert_eq!(stop_report.chunks_read, 3);
    assert_eq!(stop_report.bytes_read, 3 * 4096);
    assert_eq!(stop_pipe.stdout().total_bytes(), 0);
    assert_eq!(stop_pipe.stderr().total_bytes(), 3 * 4096);

    // 4. Draining & discarding on Stderr and CheckerLog leaves Stdout untouched, verifies exact
    // dequeued DataChunk payloads, and populates finish_summary().truncations.
    let job = JobId::new(42).expect("non-zero");
    let mut multi_pipe = OutputPipeline::new(
        base_limits(StreamLimit::new(32)).with_max_total_output_bytes(Some(10)),
    )
    .expect("valid");
    let mut multi_chan = OutputChannel::new(8, 1024);
    let mut err_src = Cursor::new(b"stderr_chunk".to_vec()); // 12 bytes > 10
    let err_rep = drain_reader_to_channel(
        job,
        &mut err_src,
        &mut multi_pipe,
        &mut multi_chan,
        &stop_flag,
        DrainOptions::new(
            StreamKind::Stderr,
            DrainPolicy::DiscardAfterBudgetUntilEof,
            12,
        ),
    );
    assert_eq!(err_rep.reason, DrainStopReason::Yielded);
    assert!(err_rep.budget_newly_exceeded);
    assert_eq!(
        multi_chan.try_recv_data(),
        Some(DataChunk {
            job,
            stream: StreamKind::Stderr,
            bytes: b"stderr_chunk".to_vec(),
        })
    );
    assert_eq!(multi_chan.try_recv_data(), None);

    let mut chk_src = Cursor::new(b"chk-1\nchk-2\nchk-3\n".to_vec()); // 18 bytes discarded
    let chk_rep = drain_reader_to_channel(
        job,
        &mut chk_src,
        &mut multi_pipe,
        &mut multi_chan,
        &stop_flag,
        DrainOptions::new(
            StreamKind::CheckerLog,
            DrainPolicy::DiscardAfterBudgetUntilEof,
            18,
        ),
    );
    assert_eq!(chk_rep.reason, DrainStopReason::Eof);
    assert!(chk_rep.output_budget_exceeded);
    assert!(!chk_rep.budget_newly_exceeded);
    assert_eq!(chk_rep.discarded_after_budget_bytes, 18);

    // Draining a second stderr reader after budget exhaustion discards strictly on Stderr
    // without disturbing Stdout or CheckerLog discard counts.
    let mut err_src2 = Cursor::new(b"err-tail\n".to_vec()); // 9 bytes discarded
    let err_rep2 = drain_reader_to_channel(
        job,
        &mut err_src2,
        &mut multi_pipe,
        &mut multi_chan,
        &stop_flag,
        DrainOptions::new(
            StreamKind::Stderr,
            DrainPolicy::DiscardAfterBudgetUntilEof,
            16,
        ),
    );
    assert_eq!(err_rep2.reason, DrainStopReason::Eof);
    assert!(err_rep2.output_budget_exceeded);
    assert!(!err_rep2.budget_newly_exceeded);
    assert_eq!(err_rep2.discarded_after_budget_bytes, 9);
    assert_eq!(multi_chan.try_recv_data(), None);

    assert_eq!(multi_pipe.stdout().total_bytes(), 0);
    assert_eq!(multi_pipe.stdout().discarded_raw_bytes(), 0);
    assert_eq!(multi_pipe.stderr().total_bytes(), 21);
    assert_eq!(multi_pipe.stderr().discarded_raw_bytes(), 9);
    assert_eq!(multi_pipe.stderr().discarded_lines(), 1);
    assert_eq!(multi_pipe.checker_log().total_bytes(), 18);
    assert_eq!(multi_pipe.checker_log().discarded_raw_bytes(), 18);
    assert_eq!(multi_pipe.checker_log().discarded_lines(), 3);
    assert!(multi_pipe.checker_log().truncated());
    assert_eq!(multi_pipe.total_raw_bytes(), 39);
    let multi_summary = multi_pipe.finish_summary();
    assert!(multi_summary.output_budget_exceeded);
    assert_eq!(
        multi_summary.truncations,
        vec![
            TruncationRecord {
                stream: StreamKind::Stderr,
                dropped_bytes: 9,
                dropped_items: 0,
                line_dropped_bytes: 0,
                truncated_lines: 0,
                discarded_raw_bytes: 9,
                discarded_lines: 1,
            },
            TruncationRecord {
                stream: StreamKind::CheckerLog,
                dropped_bytes: 18,
                dropped_items: 0,
                line_dropped_bytes: 0,
                truncated_lines: 0,
                discarded_raw_bytes: 18,
                discarded_lines: 3,
            },
        ]
    );

    // 5. DiscardAfterBudgetUntilEof yields on crossing, then drains remaining bytes in discard mode
    // without enqueueing data chunks or duplicating BudgetExceeded, and honors stop_flag mid-discard.
    let mid_stop = Arc::new(AtomicBool::new(false));
    let mut discard_reader =
        RepeatingReader::new(pattern, 40_960).with_stop_after_reads(8, Arc::clone(&mid_stop));
    let mut discard_pipe = OutputPipeline::new(
        base_limits(StreamLimit::new(256)).with_max_total_output_bytes(Some(16_384)),
    )
    .expect("valid");
    let mut discard_chan = OutputChannel::new(16, 128_000);
    let discard_opts = DrainOptions::new(
        StreamKind::Stdout,
        DrainPolicy::DiscardAfterBudgetUntilEof,
        4096,
    );
    let d1 = drain_reader_to_channel(
        job,
        &mut discard_reader,
        &mut discard_pipe,
        &mut discard_chan,
        &mid_stop,
        discard_opts,
    );
    assert_eq!(d1.reason, DrainStopReason::Yielded);
    assert!(d1.budget_newly_exceeded);
    assert!(d1.output_budget_exceeded);
    assert_eq!(d1.chunks_read, 5);
    assert_eq!(d1.discarded_after_budget_bytes, 0);
    assert_eq!(discard_chan.pending_data_chunks(), 5);
    assert_eq!(discard_chan.pending_control_messages(), 1);
    assert_eq!(
        discard_chan.try_recv_control(),
        Some(ControlMessage::Backend(BackendEvent::BudgetExceeded {
            job,
            kind: BudgetKind::Output,
        }))
    );

    // Second call enters discard mode directly and stops mid-discard when mid_stop flips after read 8.
    let d2 = drain_reader_to_channel(
        job,
        &mut discard_reader,
        &mut discard_pipe,
        &mut discard_chan,
        &mid_stop,
        discard_opts,
    );
    assert_eq!(d2.reason, DrainStopReason::StopRequested);
    assert!(d2.output_budget_exceeded);
    assert!(!d2.budget_newly_exceeded);
    assert_eq!(d2.chunks_read, 3); // reads 6, 7, 8
    assert_eq!(d2.discarded_after_budget_bytes, 3 * 4096);
    assert_eq!(discard_chan.pending_data_chunks(), 5); // zero extra data chunks enqueued
    assert_eq!(discard_chan.pending_control_messages(), 0); // zero duplicate BudgetExceeded

    // Verify all 5 queued pre-budget chunks carry exact job/stream and the first 20,480 input bytes.
    let mut received = Vec::with_capacity(5 * 4096);
    for _ in 0..5 {
        let chunk = discard_chan.try_recv_data().expect("queued chunk");
        assert_eq!(chunk.job, job);
        assert_eq!(chunk.stream, StreamKind::Stdout);
        received.extend_from_slice(&chunk.bytes);
    }
    assert_eq!(discard_chan.try_recv_data(), None);
    let mut expected_prefix = Vec::with_capacity(5 * 4096);
    while expected_prefix.len() < 5 * 4096 {
        expected_prefix.extend_from_slice(pattern);
    }
    assert_eq!(received, expected_prefix);

    let discard_snap = discard_pipe.stdout().snapshot();
    assert_eq!(discard_snap.total_bytes, 8 * 4096);
    assert_eq!(discard_snap.discarded_raw_bytes, 3 * 4096);
    assert_eq!(discard_snap.discarded_lines, (3 * 4096 / 16) as u64);
    assert_stream_conservation(&discard_snap);

    // 6. Non-blocking WouldBlock returns DrainStopReason::WouldBlock (and resumes
    // cleanly in count-only discard mode on subsequent poll wakeups).
    let mut wb_reader = ScriptedErrorReader::new(vec![
        Ok(b"123456".to_vec()),
        Err(io::Error::new(io::ErrorKind::WouldBlock, "try later")),
        Ok(b"7890\n".to_vec()),
        Err(io::Error::new(io::ErrorKind::WouldBlock, "try later")),
        Ok(b"tail\n".to_vec()),
    ]);
    let mut wb_pipe =
        OutputPipeline::new(base_limits(StreamLimit::new(32)).with_max_total_output_bytes(Some(4)))
            .expect("valid");
    let mut wb_chan = OutputChannel::new(4, 1024);
    let wb_opts = DrainOptions::new(
        StreamKind::Stdout,
        DrainPolicy::DiscardAfterBudgetUntilEof,
        64,
    );
    // Call 1 crosses budget on "123456" and yields immediately so coordinator gets BudgetExceeded.
    let r1 = drain_reader_to_channel(
        job,
        &mut wb_reader,
        &mut wb_pipe,
        &mut wb_chan,
        &stop_flag,
        wb_opts,
    );
    assert_eq!(r1.reason, DrainStopReason::Yielded);
    assert!(r1.budget_newly_exceeded);
    assert!(r1.output_budget_exceeded);
    assert_eq!(r1.bytes_read, 6);
    assert_eq!(wb_chan.pending_control_messages(), 1);
    assert_eq!(wb_chan.pending_data_chunks(), 1);

    // Call 2 hits WouldBlock immediately before reading more.
    let r2 = drain_reader_to_channel(
        job,
        &mut wb_reader,
        &mut wb_pipe,
        &mut wb_chan,
        &stop_flag,
        wb_opts,
    );
    assert_eq!(r2.reason, DrainStopReason::WouldBlock);
    assert!(r2.output_budget_exceeded);
    assert!(!r2.budget_newly_exceeded);
    assert_eq!(r2.bytes_read, 0);

    // Call 3 discards "7890\n" then hits WouldBlock.
    let r3 = drain_reader_to_channel(
        job,
        &mut wb_reader,
        &mut wb_pipe,
        &mut wb_chan,
        &stop_flag,
        wb_opts,
    );
    assert_eq!(r3.reason, DrainStopReason::WouldBlock);
    assert!(r3.output_budget_exceeded);
    assert!(!r3.budget_newly_exceeded);
    assert_eq!(r3.bytes_read, 5);
    assert_eq!(r3.discarded_after_budget_bytes, 5);
    assert_eq!(wb_chan.pending_control_messages(), 1);
    assert_eq!(wb_chan.pending_data_chunks(), 1);

    // Call 4 discards "tail\n" then reaches Eof.
    let r4 = drain_reader_to_channel(
        job,
        &mut wb_reader,
        &mut wb_pipe,
        &mut wb_chan,
        &stop_flag,
        wb_opts,
    );
    assert_eq!(r4.reason, DrainStopReason::Eof);
    assert!(r4.output_budget_exceeded);
    assert_eq!(r4.bytes_read, 5);
    assert_eq!(r4.discarded_after_budget_bytes, 5);
    let wb_snap = wb_pipe.stdout().snapshot();
    assert_eq!(wb_snap.discarded_lines, 2);
    assert_stream_conservation(&wb_snap);

    // 7. Interrupted reads retry; other I/O errors return DrainStopReason::IoError.
    let mut err_reader = ScriptedErrorReader::new(vec![
        Err(io::Error::new(io::ErrorKind::Interrupted, "retry")),
        Ok(b"hello".to_vec()),
        Err(io::Error::new(io::ErrorKind::BrokenPipe, "pipe closed")),
    ]);
    let mut err_pipe = OutputPipeline::new(base_limits(StreamLimit::new(64))).expect("valid");
    let err_report = drain_reader_bounded(
        &mut err_reader,
        &mut err_pipe,
        &stop_flag,
        DrainOptions::new(StreamKind::Stdout, DrainPolicy::StopOnBudget, 64),
    );
    assert_eq!(
        err_report.reason,
        DrainStopReason::IoError(io::ErrorKind::BrokenPipe)
    );
    assert_eq!(err_report.bytes_read, 5);
    assert_eq!(err_pipe.stdout().head(), "hello");
}

#[test]
fn pipeline_summary_combines_streams_diagnostics_goals_progress_and_budget() {
    let limits = OutputLimits::new(StreamLimit::new(8), 2, 10, 1, 8, 250)
        .with_diagnostics(2, 10)
        .with_goals(1, 8)
        .with_progress_min_interval_ns(250)
        .with_max_progress_phase_bytes(4)
        .with_max_total_output_bytes(Some(40));
    assert_eq!(limits.stream_limit(StreamKind::Stdout), StreamLimit::new(8));
    assert_eq!(limits.max_progress_phase_bytes, 4);

    let mut pipe = OutputPipeline::new(limits).expect("valid limits");
    assert_eq!(pipe.limits(), limits);

    assert_eq!(
        pipe.push_stdout(b"1234567890"), // 10 bytes -> truncated (2 dropped)
        OutputBudgetCrossing::WithinBudget
    );
    assert_eq!(
        pipe.push_stderr(b"ok"), // 2 bytes -> total 12
        OutputBudgetCrossing::WithinBudget
    );
    assert_eq!(
        pipe.push_diagnostic(
            DiagnosticSeverity::Error,
            Some(SourcePosition::new(1, 1)),
            "0123456789ab", // 12 bytes -> total 24, 2 bytes truncated
        ),
        OutputBudgetCrossing::WithinBudget
    );
    assert_eq!(
        pipe.push_diagnostic(
            DiagnosticSeverity::Warning,
            Some(SourcePosition::new(2, 1)),
            "warn", // 4 bytes -> total 28
        ),
        OutputBudgetCrossing::WithinBudget
    );
    assert_eq!(
        pipe.push_diagnostic(
            DiagnosticSeverity::Info,
            Some(SourcePosition::new(3, 1)),
            "drop", // 4 bytes -> total 32, dropped by max_diagnostics
        ),
        OutputBudgetCrossing::WithinBudget
    );
    assert_eq!(
        pipe.push_goal(0, "goal_text_long"), // 14 bytes -> total 46 > 40!
        OutputBudgetCrossing::NewlyExceeded {
            total_bytes: 46,
            limit_bytes: 40,
        }
    );
    assert_eq!(
        pipe.push_goal(1, "extra"), // 5 bytes -> total 51, already exceeded
        OutputBudgetCrossing::AlreadyExceeded {
            total_bytes: 51,
            limit_bytes: 40,
        }
    );

    // Progress phase label is truncated to 4 bytes and excluded from raw output byte budget.
    let emitted = pipe
        .record_progress(ProgressUpdate::new("elaborate", 1, Some(2), 100))
        .expect("emits first");
    assert_eq!(emitted.phase, "elab");
    assert!(
        pipe.record_progress(ProgressUpdate::new("elaborate", 2, Some(2), 200))
            .is_none()
    );
    assert_eq!(pipe.total_raw_bytes(), 51);
    assert_eq!(pipe.stream(StreamKind::Stderr).head(), "ok");
    assert_eq!(pipe.stderr().head(), "ok");
    assert_eq!(pipe.diagnostics().len(), 2);
    assert_eq!(pipe.goals().len(), 1);
    assert_eq!(pipe.progress().coalesced(), 1);

    let summary = pipe.finish_summary().with_channel_drops(3, 192);
    assert!(summary.has_truncation());
    assert!(summary.non_terminal_output);
    assert!(summary.output_budget_exceeded);
    assert_eq!(summary.total_raw_bytes, 51);
    assert_eq!(summary.dropped_channel_chunks, 3);
    assert_eq!(summary.dropped_channel_bytes, 192);
    assert_eq!(
        summary.truncations,
        vec![TruncationRecord {
            stream: StreamKind::Stdout,
            dropped_bytes: 2,
            dropped_items: 0,
            line_dropped_bytes: 0,
            truncated_lines: 0,
            discarded_raw_bytes: 0,
            discarded_lines: 0,
        }]
    );
    assert_eq!(
        summary.severity_counts,
        SeverityCounts {
            error: 1,
            warning: 1,
            info: 1,
        }
    );
    assert_eq!(summary.dropped_diagnostics, 1);
    assert_eq!(summary.dropped_diagnostic_bytes, 6);
    assert_eq!(summary.total_goals, 2);
    assert_eq!(summary.dropped_goals, 1);
    assert_eq!(summary.dropped_goal_bytes, 11);
    assert_eq!(summary.coalesced_progress, 1);
}

#[test]
fn line_prefix_summary_counts_across_chunk_splits_discard_utf8_crlf_and_eof() {
    fn assert_copy<T: Copy>() {}
    assert_copy::<StreamLimit>();
    assert_copy::<OutputLimits>();

    let mut buf = BoundedStreamBuffer::new(StreamKind::Stderr, StreamLimit::new(24)).expect("buf");
    assert_eq!(
        buf.set_line_prefixes(vec![Vec::new()]),
        Err(OutputLimitError::InvalidLinePrefix)
    );
    assert_eq!(
        buf.set_line_prefixes(vec![b"bad\nprefix".to_vec()]),
        Err(OutputLimitError::InvalidLinePrefix)
    );

    buf.set_line_prefixes(vec![b"PANIC at ".to_vec(), b"Error: oob".to_vec()])
        .expect("valid prefixes");

    // Chunk split mid-prefix, invalid UTF-8 elsewhere on line, CRLF, mid-line non-match.
    buf.push_bytes(b"PAN");
    buf.push_bytes(b"IC at \xff\xfe foo\r\nnot PANIC at all\n");
    // Incomplete UTF-8 prefix left in pending_utf8 right before discard mode transition,
    // followed by a split prefix crossing from push_bytes into discard_raw_bytes.
    buf.push_bytes(b"Error: ");
    buf.discard_raw_bytes(b"oob\r\n");
    // Subsequent push_bytes routes through discard_raw_bytes without double scanning.
    buf.push_bytes(b"PANIC at after_discard");

    // finish() must NEVER set eof_reached.
    buf.finish();
    assert!(!buf.eof_reached());
    let pre_eof = buf.line_prefix_summary();
    assert_eq!(pre_eof.counts, vec![2, 1]);
    assert_eq!(pre_eof.total_lines, 3);
    assert!(!pre_eof.complete);

    buf.mark_eof();
    assert!(buf.eof_reached());
    let snap = buf.snapshot();
    assert!(snap.eof_reached);
    assert_eq!(snap.line_prefix_counts, vec![2, 1]);
    assert_eq!(snap.line_prefix_total, 3);
    assert!(buf.line_prefix_summary().complete);

    // drain_reader_bounded marks EOF ONLY on DrainStopReason::Eof.
    let mut pipe = OutputPipeline::new(base_limits(StreamLimit::new(32))).expect("pipe");
    pipe.set_stream_line_prefixes(StreamKind::Stderr, vec![b"HIT:".to_vec()])
        .expect("prefixes");
    let stop = AtomicBool::new(false);
    let mut cursor = Cursor::new(b"HIT:1\nHIT:2\n".to_vec());
    let yielded = drain_reader_bounded(
        &mut cursor,
        &mut pipe,
        &stop,
        DrainOptions::new(StreamKind::Stderr, DrainPolicy::StopOnBudget, 4)
            .with_max_chunks_per_call(Some(1)),
    );
    assert_eq!(yielded.reason, DrainStopReason::Yielded);
    assert!(!pipe.stderr().eof_reached());

    let eof_rep = drain_reader_bounded(
        &mut cursor,
        &mut pipe,
        &stop,
        DrainOptions::new(StreamKind::Stderr, DrainPolicy::StopOnBudget, 64),
    );
    assert_eq!(eof_rep.reason, DrainStopReason::Eof);
    assert!(pipe.stderr().eof_reached());
    assert_eq!(pipe.stderr().line_prefix_summary().counts, vec![2]);
    assert_eq!(pipe.stderr().line_prefix_summary().total_lines, 2);
    assert!(pipe.stderr().line_prefix_summary().complete);
}
