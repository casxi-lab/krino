//! Integration tests for bounded output streams, diagnostics, goal snapshots,
//! progress coalescing, job-level output byte budgets, and split data/control
//! channels.

#![forbid(unsafe_code)]

use std::io::{self, Read};
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};

use krino_job::{
    BackendEvent, BoundedStreamBuffer, BudgetKind, CancelAck, CancelDetail, CancelReason,
    ChannelMessage, CheckRoleConfig, CheckerVerdict, CompileRoleConfig, CompletedOutcome,
    CompletionKind, ControlMessage, ControllableBackend, DataChunk, DiagnosticLog,
    DiagnosticSeverity, DrainOptions, DrainPolicy, DrainStopReason, EventOutcome, ExhaustionDetail,
    FinishReport, GoalSnapshotLog, JobClock, JobId, JobLayer, JobSpec, ManualClock,
    OutputBudgetCrossing, OutputBudgetStatus, OutputChannel, OutputLimitError, OutputLimits,
    OutputPipeline, ProgressTracker, ProgressUpdate, SemanticError, SeverityCounts, SnapshotDigest,
    SourcePosition, StreamKind, StreamLimit, StreamSnapshot, TerminalState, TruncationRecord,
    Versions, WorkerRole, WorkerRoleConfig, drain_reader_bounded, drain_reader_to_channel,
};

fn assert_stream_conservation(snap: &StreamSnapshot) {
    assert_eq!(
        snap.head.len() as u64 + snap.tail.len() as u64 + snap.dropped_bytes,
        snap.decoded_bytes + snap.discarded_raw_bytes,
        "conservation violated: {snap:?}"
    );
    assert_eq!(
        snap.dropped_bytes,
        snap.stream_dropped_bytes + snap.line_dropped_bytes,
        "drop split violated: {snap:?}"
    );
}

fn base_limits(stream_limit: StreamLimit) -> OutputLimits {
    OutputLimits::new(stream_limit, 32, 128, 16, 128, 100)
}

fn sample_budget(grace_period_ns: u64, max_output_bytes: Option<u64>) -> krino_job::JobBudget {
    krino_job::JobBudget::new(1, grace_period_ns).with_max_output_bytes(max_output_bytes)
}

fn sample_digest(tag: u8) -> SnapshotDigest {
    SnapshotDigest::new([tag; 32])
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
            })
        );
    }

    // Per-line cap exact-at-limit vs +1 byte.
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
        "hello\nworld\n\n... [line limit dropped 1 bytes across 1 lines] ..."
    );
    assert_stream_conservation(&over_line.snapshot());

    // Combined stream head/tail clipping AND per-line clipping render distinct markers.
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
        "123\n\n... [dropped 4 bytes, 1 lines] ...\nxyz\n\n... [line limit dropped 5 bytes across 2 lines] ..."
    );
}

#[test]
fn head_tail_retention_dropped_lines_and_edge_capacities() {
    // Head + tail with multiple dropped lines in the middle.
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
    assert_eq!(snap.dropped_lines, 2);
    assert_eq!(
        snap.head.len() as u64 + snap.tail.len() as u64 + snap.dropped_bytes,
        snap.total_bytes
    );
    assert_eq!(
        snap.render_with_marker(),
        "line1\n\n... [dropped 12 bytes, 2 lines] ...\nline4\n"
    );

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
            assert_eq!(
                s1.head.len() as u64 + s1.tail.len() as u64 + s1.dropped_bytes,
                12
            );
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
}

#[test]
fn diagnostics_exact_limits_5000_flood_ordering_and_oversized_entry() {
    // Exact-at-limit vs +1.
    let mut exact = DiagnosticLog::new(3, 16);
    exact.push(
        DiagnosticSeverity::Error,
        Some(SourcePosition::new(1, 1)),
        "err1",
    );
    exact.push(
        DiagnosticSeverity::Warning,
        Some(SourcePosition::new(2, 1)),
        "warn1",
    );
    exact.push(
        DiagnosticSeverity::Info,
        Some(SourcePosition::new(3, 1)),
        "info1",
    );
    assert_eq!(exact.len(), 3);
    assert!(!exact.is_empty());
    assert_eq!(exact.dropped_diagnostics(), 0);
    assert_eq!(exact.dropped_bytes(), 0);

    exact.push(
        DiagnosticSeverity::Error,
        Some(SourcePosition::new(4, 1)),
        "err2",
    );
    assert_eq!(exact.len(), 3);
    assert_eq!(exact.dropped_diagnostics(), 1);
    assert_eq!(exact.dropped_bytes(), 4);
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
    let mut log = GoalSnapshotLog::new(2, 6);
    log.push(0, "goal0!"); // exact 6 bytes
    log.push(1, "abcd€x"); // 8 bytes; byte 6 lands inside '€' -> floor boundary at 4 ("abcd")
    assert_eq!(log.len(), 2);
    assert!(!log.is_empty());
    assert_eq!(log.total_goals(), 2);
    assert_eq!(log.dropped_goals(), 0);
    assert_eq!(log.dropped_bytes(), 4);
    assert_eq!(log.goals()[0].text, "goal0!");
    assert!(!log.goals()[0].truncated);
    assert_eq!(log.goals()[1].text, "abcd");
    assert_eq!(log.goals()[1].original_bytes, 8);
    assert!(log.goals()[1].truncated);

    // +1 goal beyond max_goals is dropped, but total_goals remains exact.
    log.push(2, "third");
    assert_eq!(log.len(), 2);
    assert_eq!(log.total_goals(), 3);
    assert_eq!(log.dropped_goals(), 1);
    assert_eq!(log.dropped_bytes(), 9);
}

#[test]
fn progress_tracker_coalesces_with_manual_clock() {
    let mut clock = ManualClock::new(1_000);
    let mut tracker = ProgressTracker::new(500);
    assert_eq!(tracker.min_interval_ns(), 500);

    let first = ProgressUpdate::new("elaborate", 1, Some(10), clock.now_ns());
    assert_eq!(tracker.record(first.clone()), Some(first));
    assert_eq!(tracker.emitted(), 1);
    assert_eq!(tracker.coalesced(), 0);

    // Burst within 500ns coalesces to latest in O(1) memory.
    clock.advance_ns(100);
    assert_eq!(
        tracker.record(ProgressUpdate::new(
            "elaborate",
            2,
            Some(10),
            clock.now_ns()
        )),
        None
    );
    clock.advance_ns(200);
    assert_eq!(
        tracker.record(ProgressUpdate::new(
            "elaborate",
            3,
            Some(10),
            clock.now_ns()
        )),
        None
    );
    clock.advance_ns(199); // t = 1_499 < 1_500
    assert_eq!(
        tracker.record(ProgressUpdate::new(
            "elaborate",
            4,
            Some(10),
            clock.now_ns()
        )),
        None
    );
    assert_eq!(tracker.coalesced(), 3);
    assert_eq!(tracker.latest().map(|u| u.completed), Some(4));

    // Reaching exact interval boundary emits immediately.
    clock.advance_ns(1); // t = 1_500
    let emitted = tracker
        .record(ProgressUpdate::new(
            "elaborate",
            5,
            Some(10),
            clock.now_ns(),
        ))
        .expect("emits at interval boundary");
    assert_eq!(emitted.completed, 5);
    assert_eq!(tracker.emitted(), 2);
    assert_eq!(tracker.coalesced(), 3);

    // Trailing coalesced update is still retrievable via take_latest(), and
    // out-of-order stale timestamps do not clobber a newer retained latest.
    clock.advance_ns(50); // t = 1_550
    assert_eq!(
        tracker.record(ProgressUpdate::new("check", 10, Some(10), clock.now_ns())),
        None
    );
    assert_eq!(
        tracker.record(ProgressUpdate::new("stale", 2, Some(10), 1_510)),
        None
    );
    assert_eq!(tracker.coalesced(), 5);
    let final_update = tracker.take_latest().expect("latest progress retained");
    assert_eq!(final_update.phase, "check");
    assert_eq!(final_update.completed, 10);
    assert_eq!(final_update.timestamp_ns, 1_550);
    assert_eq!(tracker.latest(), None);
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
fn dual_limit_end_to_end_retention_vs_output_budget_escalation() {
    let clock = ManualClock::new(100);
    let mut layer = JobLayer::new(ControllableBackend::new(), clock.clone());
    let session = layer.open_session().expect("open session");
    let versions = Versions::new(1, 0, 0);
    let role = WorkerRoleConfig::Compile(CompileRoleConfig::document_default());

    // 1. Per-stream retention truncation with no job output budget -> succeeds cleanly.
    let job_retained = layer
        .submit_single(
            JobSpec::single(session, versions),
            role,
            sample_budget(500, None),
            sample_digest(0x10),
        )
        .expect("submit");
    let mut pipe_retained = OutputPipeline::new(base_limits(StreamLimit::new(12))).expect("valid");
    assert_eq!(
        pipe_retained.push_stdout(b"0123456789abcdefghijklmnopqrstuvwxyz"),
        OutputBudgetCrossing::WithinBudget
    );
    let summary_retained = pipe_retained.finish_summary();
    assert!(!summary_retained.output_budget_exceeded);
    assert_eq!(summary_retained.truncations.len(), 1);
    assert_eq!(summary_retained.truncations[0].stream, StreamKind::Stdout);
    assert_eq!(summary_retained.truncations[0].dropped_bytes, 24);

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

    // 2. Job-level max_output_bytes exact-at-limit (derived via OutputPipeline::for_budget) -> succeeds cleanly.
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
    assert_eq!(
        pipe_exact.push_stdout(&[b'x'; 20]),
        OutputBudgetCrossing::WithinBudget
    );
    assert_eq!(
        pipe_exact.push_stderr(&[b'y'; 12]),
        OutputBudgetCrossing::WithinBudget
    );
    assert_eq!(pipe_exact.budget_status(), OutputBudgetStatus::WithinBudget);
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

    // 3. Job-level max_output_bytes + 1 -> cooperative stop -> grace expiry -> ForceKill -> ResourceExhausted(Output, forced: true).
    let job_forced = layer
        .submit_single(
            JobSpec::single(session, versions),
            role,
            sample_budget(500, Some(32)),
            sample_digest(0x12),
        )
        .expect("submit");
    layer
        .backend_mut()
        .push_event(BackendEvent::Started(job_forced));
    layer.poll_backend();

    let mut pipe_forced = OutputPipeline::new(
        base_limits(StreamLimit::new(12)).with_max_total_output_bytes(Some(32)),
    )
    .expect("valid");
    assert_eq!(
        pipe_forced.push_stdout(&[b'a'; 32]),
        OutputBudgetCrossing::WithinBudget
    );
    assert_eq!(
        pipe_forced.push_stdout(b"b"),
        OutputBudgetCrossing::NewlyExceeded {
            total_bytes: 33,
            limit_bytes: 32,
        }
    );
    assert_eq!(
        pipe_forced.push_stdout(b"c"),
        OutputBudgetCrossing::AlreadyExceeded {
            total_bytes: 34,
            limit_bytes: 32,
        }
    );
    assert_eq!(
        pipe_forced.budget_status(),
        OutputBudgetStatus::Exceeded {
            total_bytes: 34,
            limit_bytes: 32,
        }
    );

    layer
        .backend_mut()
        .push_event(BackendEvent::BudgetExceeded {
            job: job_forced,
            kind: BudgetKind::Output,
        });
    layer.poll_backend();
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

    // 4. Job-level max_output_bytes + 1 with cooperative stop -> ResourceExhausted(Output, forced: false).
    let job_coop = layer
        .submit_single(
            JobSpec::single(session, versions),
            role,
            sample_budget(500, Some(16)),
            sample_digest(0x13),
        )
        .expect("submit");
    layer
        .backend_mut()
        .push_event(BackendEvent::Started(job_coop));
    layer
        .backend_mut()
        .push_event(BackendEvent::BudgetExceeded {
            job: job_coop,
            kind: BudgetKind::Output,
        });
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

    // 5. Prior user cancel + Output budget exceeded -> Cancelled with budget_note: Some(Output).
    let job_cancel_coop = layer
        .submit_single(
            JobSpec::single(session, versions),
            role,
            sample_budget(500, Some(16)),
            sample_digest(0x14),
        )
        .expect("submit");
    layer
        .backend_mut()
        .push_event(BackendEvent::Started(job_cancel_coop));
    layer.poll_backend();
    assert_eq!(
        layer.cancel(job_cancel_coop, CancelReason::UserStop),
        CancelAck::Requested
    );
    layer
        .backend_mut()
        .push_event(BackendEvent::BudgetExceeded {
            job: job_cancel_coop,
            kind: BudgetKind::Output,
        });
    layer.backend_mut().push_event(BackendEvent::Finished {
        job: job_cancel_coop,
        report: FinishReport::Cancelled,
    });
    layer.poll_backend();
    assert_eq!(
        layer.terminal(job_cancel_coop),
        Some(TerminalState::Cancelled(CancelDetail {
            reason: CancelReason::UserStop,
            forced: false,
            budget_note: Some(BudgetKind::Output),
        }))
    );

    // Same race with grace expiry -> ForcedKill -> Cancelled { forced: true, budget_note: Some(Output) }.
    let job_cancel_forced = layer
        .submit_single(
            JobSpec::single(session, versions),
            role,
            sample_budget(200, Some(16)),
            sample_digest(0x15),
        )
        .expect("submit");
    layer
        .backend_mut()
        .push_event(BackendEvent::Started(job_cancel_forced));
    layer.poll_backend();
    assert_eq!(
        layer.cancel(job_cancel_forced, CancelReason::UserStop),
        CancelAck::Requested
    );
    layer
        .backend_mut()
        .push_event(BackendEvent::BudgetExceeded {
            job: job_cancel_forced,
            kind: BudgetKind::Output,
        });
    layer.poll_backend();
    clock.advance_ns(200);
    layer.tick_clock();
    layer
        .backend_mut()
        .push_event(BackendEvent::ForcedKill(job_cancel_forced));
    layer.poll_backend();
    assert_eq!(
        layer.terminal(job_cancel_forced),
        Some(TerminalState::Cancelled(CancelDetail {
            reason: CancelReason::UserStop,
            forced: true,
            budget_note: Some(BudgetKind::Output),
        }))
    );
}

#[test]
fn output_channel_flood_drops_data_non_blockingly_and_preserves_control_priority() {
    let job = JobId::new(7).expect("non-zero job id");
    let mut channel = OutputChannel::new(4, 4 * 64);
    assert_eq!(channel.max_pending_data_chunks(), 4);
    assert_eq!(channel.max_pending_data_bytes(), 256);

    // Flood 2,000 data chunks under a slow consumer.
    let mut accepted = 0u64;
    for i in 0u64..2_000 {
        let ok = channel.try_send_data(DataChunk {
            job,
            stream: StreamKind::Stdout,
            bytes: vec![b'x'; 64],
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
        .finish_summary();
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

    // Remaining 4 buffered data chunks drain afterward and release pending_data_bytes.
    for _ in 0..4 {
        assert!(matches!(channel.recv_next(), Some(ChannelMessage::Data(_))));
    }
    assert_eq!(channel.pending_data_bytes(), 0);
    assert_eq!(channel.recv_next(), None);

    // Byte bound rejects an oversized single chunk and cumulative byte overflow.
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

    assert!(byte_bounded.try_send_data(DataChunk {
        job,
        stream: StreamKind::Stdout,
        bytes: vec![b'a'; 6],
    }));
    assert!(!byte_bounded.try_send_data(DataChunk {
        job,
        stream: StreamKind::Stdout,
        bytes: vec![b'b'; 5],
    }));
    assert_eq!(byte_bounded.pending_data_bytes(), 6);
    assert!(byte_bounded.try_recv_data().is_some());
    assert_eq!(byte_bounded.pending_data_bytes(), 0);
    assert!(byte_bounded.try_send_data(DataChunk {
        job,
        stream: StreamKind::Stdout,
        bytes: vec![b'c'; 10],
    }));
    assert_eq!(byte_bounded.pending_data_bytes(), 10);

    // Zero data queue capacity drops all data non-blockingly while keeping control intact.
    let mut zero_cap = OutputChannel::new(0, 0);
    assert!(!zero_cap.try_send_data(DataChunk {
        job,
        stream: StreamKind::Stderr,
        bytes: b"drop".to_vec(),
    }));
    assert_eq!(zero_cap.dropped_data_chunks(), 1);
    assert_eq!(zero_cap.dropped_data_bytes(), 4);
    zero_cap.send_control(ControlMessage::Backend(BackendEvent::Started(job)));
    assert_eq!(
        zero_cap.try_recv_control(),
        Some(ControlMessage::Backend(BackendEvent::Started(job)))
    );
    assert_eq!(zero_cap.try_recv_data(), None);
}

#[test]
fn drain_reader_bounded_handles_16_mib_flood_budget_stop_flag_and_io_errors() {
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

    // 3. Cooperative stop flag terminates drain promptly.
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

    // 4. drain_reader_to_channel under StopOnBudget emits exactly one BudgetExceeded on reserved control lane.
    let job = JobId::new(42).expect("non-zero");
    let mut chan_reader = RepeatingReader::new(pattern, SIXTEEN_MIB);
    let mut chan_pipe = OutputPipeline::new(
        base_limits(StreamLimit::new(256)).with_max_total_output_bytes(Some(16_384)),
    )
    .expect("valid");
    let mut channel = OutputChannel::new(2, 16_384);
    let chan_report = drain_reader_to_channel(
        job,
        &mut chan_reader,
        &mut chan_pipe,
        &mut channel,
        &stop_flag,
        DrainOptions::new(StreamKind::Stdout, DrainPolicy::StopOnBudget, 4096),
    );
    assert_eq!(chan_report.reason, DrainStopReason::OutputBudgetExceeded);
    assert!(chan_report.output_budget_exceeded);
    assert_eq!(chan_report.chunks_read, 5);
    assert_eq!(channel.pending_data_chunks(), 2);
    assert_eq!(channel.dropped_data_chunks(), 3);
    assert_eq!(
        channel.recv_next(),
        Some(ChannelMessage::Control(ControlMessage::Backend(
            BackendEvent::BudgetExceeded {
                job,
                kind: BudgetKind::Output,
            }
        )))
    );
    assert_eq!(channel.try_recv_control(), None);

    // Subsequent drain under StopOnBudget on an already-exceeded pipeline stops immediately with zero extra events.
    let repeat_report = drain_reader_to_channel(
        job,
        &mut chan_reader,
        &mut chan_pipe,
        &mut channel,
        &stop_flag,
        DrainOptions::new(StreamKind::Stderr, DrainPolicy::StopOnBudget, 4096),
    );
    assert_eq!(repeat_report.reason, DrainStopReason::OutputBudgetExceeded);
    assert!(repeat_report.output_budget_exceeded);
    assert_eq!(repeat_report.bytes_read, 0);
    assert_eq!(channel.try_recv_control(), None);

    // 5. DiscardAfterBudgetUntilEof drains remaining bytes in count-only mode
    // without enqueueing to OutputChannel's data lane or duplicating BudgetExceeded.
    let mut discard_reader = RepeatingReader::new(pattern, 40_960); // 10 chunks of 4096
    let mut discard_pipe = OutputPipeline::new(
        base_limits(StreamLimit::new(256)).with_max_total_output_bytes(Some(16_384)),
    )
    .expect("valid");
    let mut discard_chan = OutputChannel::new(16, 128_000);
    let discard_report = drain_reader_to_channel(
        job,
        &mut discard_reader,
        &mut discard_pipe,
        &mut discard_chan,
        &stop_flag,
        DrainOptions::new(
            StreamKind::Stdout,
            DrainPolicy::DiscardAfterBudgetUntilEof,
            4096,
        ),
    );
    assert_eq!(discard_report.reason, DrainStopReason::Eof);
    assert!(discard_report.output_budget_exceeded);
    assert_eq!(discard_report.bytes_read, 40_960);
    assert_eq!(discard_report.chunks_read, 10);
    assert_eq!(discard_report.discarded_after_budget_bytes, 20_480); // chunks 6..=10
    assert_eq!(discard_chan.pending_data_chunks(), 5); // only pre-discard chunks 1..=5 enqueued
    assert_eq!(discard_chan.pending_control_messages(), 1);
    assert_eq!(
        discard_chan.try_recv_control(),
        Some(ControlMessage::Backend(BackendEvent::BudgetExceeded {
            job,
            kind: BudgetKind::Output,
        }))
    );
    let discard_snap = discard_pipe.stdout().snapshot();
    assert_eq!(discard_snap.total_bytes, 40_960);
    assert_eq!(discard_snap.discarded_raw_bytes, 20_480);
    assert_stream_conservation(&discard_snap);

    // 6. Non-blocking WouldBlock returns DrainStopReason::WouldBlock (and resumes
    // cleanly in count-only discard mode on the next poll wakeup).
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
    let r1 = drain_reader_to_channel(
        job,
        &mut wb_reader,
        &mut wb_pipe,
        &mut wb_chan,
        &stop_flag,
        wb_opts,
    );
    assert_eq!(r1.reason, DrainStopReason::WouldBlock);
    assert!(r1.output_budget_exceeded);
    assert_eq!(r1.bytes_read, 6);
    assert_eq!(r1.discarded_after_budget_bytes, 0);
    assert_eq!(wb_chan.pending_control_messages(), 1);
    assert_eq!(wb_chan.pending_data_chunks(), 1);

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
    assert_eq!(r2.bytes_read, 5);
    assert_eq!(r2.discarded_after_budget_bytes, 5);
    assert_eq!(wb_chan.pending_control_messages(), 1);
    assert_eq!(wb_chan.pending_data_chunks(), 1);

    let r3 = drain_reader_to_channel(
        job,
        &mut wb_reader,
        &mut wb_pipe,
        &mut wb_chan,
        &stop_flag,
        wb_opts,
    );
    assert_eq!(r3.reason, DrainStopReason::Eof);
    assert!(r3.output_budget_exceeded);
    assert_eq!(r3.bytes_read, 5);
    assert_eq!(r3.discarded_after_budget_bytes, 5);
    assert_stream_conservation(&wb_pipe.stdout().snapshot());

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
        .with_max_total_output_bytes(Some(40));
    assert_eq!(limits.stream_limit(StreamKind::Stdout), StreamLimit::new(8));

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

    assert!(
        pipe.record_progress(ProgressUpdate::new("elab", 1, Some(2), 100))
            .is_some()
    );
    assert!(
        pipe.record_progress(ProgressUpdate::new("elab", 2, Some(2), 200))
            .is_none()
    );
    assert_eq!(pipe.stream(StreamKind::Stderr).head(), "ok");
    assert_eq!(pipe.stderr().head(), "ok");
    assert_eq!(pipe.diagnostics().len(), 2);
    assert_eq!(pipe.goals().len(), 1);
    assert_eq!(pipe.progress().coalesced(), 1);

    let summary = pipe.finish_summary();
    assert!(summary.has_truncation());
    assert!(summary.non_terminal_output);
    assert!(summary.output_budget_exceeded);
    assert_eq!(summary.total_raw_bytes, 51);
    assert_eq!(
        summary.truncations,
        vec![TruncationRecord {
            stream: StreamKind::Stdout,
            dropped_bytes: 2,
            dropped_items: 0,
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
