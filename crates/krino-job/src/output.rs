//! Bounded output streams, structured diagnostics, goal snapshots, progress
//! coalescing, and job-level output byte budget tracking.
//!
//! Per-stream retention limits (`StreamLimit`) bound memory to `O(max_bytes)`
//! without terminating the job. The optional job-level ceiling
//! (`OutputLimits::max_total_output_bytes`) tracks total raw output bytes and
//! signals a one-shot [`OutputBudgetCrossing::NewlyExceeded`] transition so an
//! outer coordinator can emit `BackendEvent::BudgetExceeded` for
//! [`crate::BudgetKind::Output`].

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, VecDeque};
use std::error::Error;
use std::fmt;

use crate::types::{FinishReport, SemanticError};

/// Logical text stream produced by a worker.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum StreamKind {
    /// Worker standard output.
    Stdout,
    /// Worker standard error.
    Stderr,
    /// Free-text checker log (never interpreted as a structured verdict).
    CheckerLog,
}

impl fmt::Display for StreamKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Stdout => f.write_str("stdout"),
            Self::Stderr => f.write_str("stderr"),
            Self::CheckerLog => f.write_str("checker_log"),
        }
    }
}

/// Validation error returned when stream or output limits are malformed.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum OutputLimitError {
    /// Configured `head_bytes` exceeded `max_bytes`.
    HeadExceedsMaxBytes {
        /// Stream whose configuration failed validation, if known.
        stream: Option<StreamKind>,
        /// Configured head retention budget in bytes.
        head_bytes: usize,
        /// Configured total retention budget in bytes.
        max_bytes: usize,
    },
}

impl fmt::Display for OutputLimitError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::HeadExceedsMaxBytes {
                stream: Some(stream),
                head_bytes,
                max_bytes,
            } => write!(
                f,
                "stream {stream} head_bytes ({head_bytes}) exceeds max_bytes ({max_bytes})"
            ),
            Self::HeadExceedsMaxBytes {
                stream: None,
                head_bytes,
                max_bytes,
            } => write!(
                f,
                "stream head_bytes ({head_bytes}) exceeds max_bytes ({max_bytes})"
            ),
        }
    }
}

impl Error for OutputLimitError {}

/// Per-stream retention limit controlling head/tail and single-line clipping.
#[non_exhaustive]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct StreamLimit {
    /// Total retained UTF-8 byte budget for the stream.
    pub max_bytes: usize,
    /// Portion reserved for the head slice once the stream is truncated.
    pub head_bytes: usize,
    /// Optional per-line retention cap in UTF-8 bytes before `\n`.
    pub max_line_bytes: Option<usize>,
}

impl StreamLimit {
    /// Creates a stream limit with `head_bytes = max_bytes / 2` and no per-line cap.
    pub const fn new(max_bytes: usize) -> Self {
        Self {
            max_bytes,
            head_bytes: max_bytes / 2,
            max_line_bytes: None,
        }
    }

    /// Sets the number of bytes reserved for the head slice when truncated.
    pub const fn with_head_bytes(mut self, head_bytes: usize) -> Self {
        self.head_bytes = head_bytes;
        self
    }

    /// Sets the optional per-line retention cap before `\n`.
    pub const fn with_max_line_bytes(mut self, max_line_bytes: Option<usize>) -> Self {
        self.max_line_bytes = max_line_bytes;
        self
    }

    /// Returns the number of bytes reserved for the tail slice when truncated.
    pub const fn tail_bytes(&self) -> usize {
        self.max_bytes.saturating_sub(self.head_bytes)
    }

    /// Validates that `head_bytes <= max_bytes`.
    pub const fn validate(&self) -> Result<(), OutputLimitError> {
        if self.head_bytes > self.max_bytes {
            return Err(OutputLimitError::HeadExceedsMaxBytes {
                stream: None,
                head_bytes: self.head_bytes,
                max_bytes: self.max_bytes,
            });
        }
        Ok(())
    }
}

/// Configurable retention limits and job-level raw output byte ceiling.
#[non_exhaustive]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct OutputLimits {
    /// Retention limit for [`StreamKind::Stdout`].
    pub stdout: StreamLimit,
    /// Retention limit for [`StreamKind::Stderr`].
    pub stderr: StreamLimit,
    /// Retention limit for [`StreamKind::CheckerLog`].
    pub checker_log: StreamLimit,
    /// Maximum number of retained structured diagnostics.
    pub max_diagnostics: usize,
    /// Maximum retained UTF-8 bytes per diagnostic message.
    pub max_diagnostic_bytes: usize,
    /// Maximum number of retained goal snapshots.
    pub max_goals: usize,
    /// Maximum retained UTF-8 bytes per goal snapshot.
    pub max_goal_bytes: usize,
    /// Minimum logical nanosecond interval between emitted progress updates.
    pub progress_min_interval_ns: u64,
    /// Optional job-level ceiling on total raw output bytes before signaling
    /// output budget exhaustion.
    pub max_total_output_bytes: Option<u64>,
}

impl OutputLimits {
    /// Creates an [`OutputLimits`] using `stream_limit` for all three streams
    /// and no job-level raw output exhaustion ceiling.
    pub const fn new(
        stream_limit: StreamLimit,
        max_diagnostics: usize,
        max_diagnostic_bytes: usize,
        max_goals: usize,
        max_goal_bytes: usize,
        progress_min_interval_ns: u64,
    ) -> Self {
        Self {
            stdout: stream_limit,
            stderr: stream_limit,
            checker_log: stream_limit,
            max_diagnostics,
            max_diagnostic_bytes,
            max_goals,
            max_goal_bytes,
            progress_min_interval_ns,
            max_total_output_bytes: None,
        }
    }

    /// Sets the retention limit for [`StreamKind::Stdout`].
    pub const fn with_stdout(mut self, limit: StreamLimit) -> Self {
        self.stdout = limit;
        self
    }

    /// Sets the retention limit for [`StreamKind::Stderr`].
    pub const fn with_stderr(mut self, limit: StreamLimit) -> Self {
        self.stderr = limit;
        self
    }

    /// Sets the retention limit for [`StreamKind::CheckerLog`].
    pub const fn with_checker_log(mut self, limit: StreamLimit) -> Self {
        self.checker_log = limit;
        self
    }

    /// Sets diagnostic retention count and per-diagnostic byte limits.
    pub const fn with_diagnostics(
        mut self,
        max_diagnostics: usize,
        max_diagnostic_bytes: usize,
    ) -> Self {
        self.max_diagnostics = max_diagnostics;
        self.max_diagnostic_bytes = max_diagnostic_bytes;
        self
    }

    /// Sets goal snapshot retention count and per-goal byte limits.
    pub const fn with_goals(mut self, max_goals: usize, max_goal_bytes: usize) -> Self {
        self.max_goals = max_goals;
        self.max_goal_bytes = max_goal_bytes;
        self
    }

    /// Sets the minimum logical interval in nanoseconds between emitted progress updates.
    pub const fn with_progress_min_interval_ns(mut self, interval_ns: u64) -> Self {
        self.progress_min_interval_ns = interval_ns;
        self
    }

    /// Sets the optional job-level ceiling on total raw output bytes.
    pub const fn with_max_total_output_bytes(mut self, max_bytes: Option<u64>) -> Self {
        self.max_total_output_bytes = max_bytes;
        self
    }

    /// Returns the configured [`StreamLimit`] for `kind`.
    pub const fn stream_limit(&self, kind: StreamKind) -> StreamLimit {
        match kind {
            StreamKind::Stdout => self.stdout,
            StreamKind::Stderr => self.stderr,
            StreamKind::CheckerLog => self.checker_log,
        }
    }

    /// Validates all stream limits.
    pub const fn validate(&self) -> Result<(), OutputLimitError> {
        if let Err(err) = validate_stream_limit(StreamKind::Stdout, self.stdout) {
            return Err(err);
        }
        if let Err(err) = validate_stream_limit(StreamKind::Stderr, self.stderr) {
            return Err(err);
        }
        validate_stream_limit(StreamKind::CheckerLog, self.checker_log)
    }
}

const fn validate_stream_limit(
    stream: StreamKind,
    limit: StreamLimit,
) -> Result<(), OutputLimitError> {
    if limit.head_bytes > limit.max_bytes {
        return Err(OutputLimitError::HeadExceedsMaxBytes {
            stream: Some(stream),
            head_bytes: limit.head_bytes,
            max_bytes: limit.max_bytes,
        });
    }
    Ok(())
}

/// Summary of bytes and items dropped from a single truncated stream.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct TruncationRecord {
    /// Stream that experienced truncation.
    pub stream: StreamKind,
    /// Total bytes dropped from this stream.
    pub dropped_bytes: u64,
    /// Total newline-delimited lines dropped from this stream.
    pub dropped_items: u64,
}

/// Immutable snapshot of a [`BoundedStreamBuffer`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StreamSnapshot {
    /// Stream represented by this snapshot.
    pub stream: StreamKind,
    /// Retained head text (strictly valid UTF-8).
    pub head: String,
    /// Retained tail text (strictly valid UTF-8, empty unless stream-clipped).
    pub tail: String,
    /// Total raw input bytes received on this stream.
    pub total_bytes: u64,
    /// Total bytes dropped due to stream or per-line caps.
    pub dropped_bytes: u64,
    /// Total newline-delimited lines dropped from this stream.
    pub dropped_lines: u64,
    /// Whether any byte was dropped from this stream.
    pub truncated: bool,
    /// Plain non-terminal output marker (never interpreted as control signals).
    pub non_terminal_output: bool,
}

impl StreamSnapshot {
    /// Renders retained content verbatim when not truncated, or inserts a drop
    /// marker between `head` and `tail` when truncated.
    pub fn render_with_marker(&self) -> String {
        if !self.truncated {
            return self.head.clone();
        }
        let marker = format!(
            "... [dropped {} bytes, {} lines] ...",
            self.dropped_bytes, self.dropped_lines
        );
        match (self.head.is_empty(), self.tail.is_empty()) {
            (false, false) => format!("{}\n{marker}\n{}", self.head, self.tail),
            (false, true) => format!("{}\n{marker}", self.head),
            (true, false) => format!("{marker}\n{}", self.tail),
            (true, true) => marker,
        }
    }
}

/// Streaming bounded text buffer keeping `O(max_bytes)` memory under arbitrary
/// chunked input floods.
///
/// Handles multi-byte UTF-8 codepoints split across consecutive chunks and
/// replaces invalid UTF-8 byte sequences with `U+FFFD` without panicking.
#[derive(Clone, Debug)]
pub struct BoundedStreamBuffer {
    stream: StreamKind,
    limit: StreamLimit,
    head: String,
    tail: VecDeque<u8>,
    pending_utf8: [u8; 4],
    pending_len: usize,
    current_line_bytes: usize,
    current_line_clipped: bool,
    stream_clipped: bool,
    truncated: bool,
    total_bytes: u64,
    dropped_bytes: u64,
    dropped_lines: u64,
}

impl BoundedStreamBuffer {
    /// Creates a new bounded stream buffer after validating `limit`.
    pub fn new(stream: StreamKind, limit: StreamLimit) -> Result<Self, OutputLimitError> {
        if limit.head_bytes > limit.max_bytes {
            return Err(OutputLimitError::HeadExceedsMaxBytes {
                stream: Some(stream),
                head_bytes: limit.head_bytes,
                max_bytes: limit.max_bytes,
            });
        }
        Ok(Self {
            stream,
            limit,
            head: String::new(),
            tail: VecDeque::new(),
            pending_utf8: [0u8; 4],
            pending_len: 0,
            current_line_bytes: 0,
            current_line_clipped: false,
            stream_clipped: false,
            truncated: false,
            total_bytes: 0,
            dropped_bytes: 0,
            dropped_lines: 0,
        })
    }

    /// Appends raw bytes from an arbitrary chunk boundary into the buffer.
    pub fn push_bytes(&mut self, mut slice: &[u8]) {
        self.total_bytes = self.total_bytes.saturating_add(slice.len() as u64);

        while self.pending_len > 0 && !slice.is_empty() {
            let take = (4 - self.pending_len).min(slice.len());
            let mut combined = [0u8; 4];
            combined[..self.pending_len].copy_from_slice(&self.pending_utf8[..self.pending_len]);
            combined[self.pending_len..self.pending_len + take].copy_from_slice(&slice[..take]);
            let total = self.pending_len + take;

            match std::str::from_utf8(&combined[..total]) {
                Ok(valid) => {
                    self.pending_len = 0;
                    slice = &slice[take..];
                    self.ingest_valid_str(valid);
                }
                Err(err) => {
                    let valid_up_to = err.valid_up_to();
                    if valid_up_to > 0 {
                        let valid = std::str::from_utf8(&combined[..valid_up_to])
                            .expect("valid_up_to prefix is valid UTF-8");
                        let consumed_from_slice = valid_up_to.saturating_sub(self.pending_len);
                        self.pending_len = 0;
                        slice = &slice[consumed_from_slice..];
                        self.ingest_valid_str(valid);
                    } else if let Some(error_len) = err.error_len() {
                        self.ingest_valid_str("\u{FFFD}");
                        if error_len < self.pending_len {
                            let rem = self.pending_len - error_len;
                            self.pending_utf8
                                .copy_within(error_len..self.pending_len, 0);
                            self.pending_len = rem;
                        } else {
                            let consumed_from_slice = error_len - self.pending_len;
                            self.pending_len = 0;
                            slice = &slice[consumed_from_slice..];
                        }
                    } else {
                        self.pending_utf8[..total].copy_from_slice(&combined[..total]);
                        self.pending_len = total;
                        return;
                    }
                }
            }
        }

        while !slice.is_empty() {
            match std::str::from_utf8(slice) {
                Ok(valid) => {
                    self.ingest_valid_str(valid);
                    break;
                }
                Err(err) => {
                    let valid_up_to = err.valid_up_to();
                    if valid_up_to > 0 {
                        let valid = std::str::from_utf8(&slice[..valid_up_to])
                            .expect("valid_up_to prefix is valid UTF-8");
                        self.ingest_valid_str(valid);
                        slice = &slice[valid_up_to..];
                    }
                    if let Some(error_len) = err.error_len() {
                        self.ingest_valid_str("\u{FFFD}");
                        slice = &slice[error_len..];
                    } else {
                        self.pending_utf8[..slice.len()].copy_from_slice(slice);
                        self.pending_len = slice.len();
                        break;
                    }
                }
            }
        }
    }

    /// Flushes any trailing incomplete UTF-8 prefix bytes as `U+FFFD`.
    /// Calling `finish` repeatedly is idempotent.
    pub fn finish(&mut self) {
        if self.pending_len > 0 {
            self.pending_len = 0;
            self.ingest_valid_str("\u{FFFD}");
        }
    }

    /// Returns the stream kind owned by this buffer.
    pub const fn stream(&self) -> StreamKind {
        self.stream
    }

    /// Returns the retention limit configured for this buffer.
    pub const fn limit(&self) -> StreamLimit {
        self.limit
    }

    /// Returns total raw input bytes received so far.
    pub const fn total_bytes(&self) -> u64 {
        self.total_bytes
    }

    /// Returns total bytes dropped due to stream or per-line caps.
    pub const fn dropped_bytes(&self) -> u64 {
        self.dropped_bytes
    }

    /// Returns total newline-delimited lines dropped from this stream.
    pub const fn dropped_lines(&self) -> u64 {
        self.dropped_lines
    }

    /// Returns `true` if any byte has been dropped from this stream.
    pub const fn truncated(&self) -> bool {
        self.truncated
    }

    /// Always returns `true`: stream text is non-terminal and never alters
    /// structured check verdicts or job terminal states.
    pub const fn is_non_terminal(&self) -> bool {
        true
    }

    /// Returns the currently retained head text (always valid UTF-8).
    pub fn head(&self) -> &str {
        &self.head
    }

    /// Returns the currently retained tail text (always valid UTF-8).
    pub fn tail(&self) -> String {
        let mut bytes = Vec::with_capacity(self.tail.len());
        let (front, back) = self.tail.as_slices();
        bytes.extend_from_slice(front);
        bytes.extend_from_slice(back);
        String::from_utf8(bytes).expect("tail ring buffer always holds valid UTF-8")
    }

    /// Returns an immutable [`StreamSnapshot`] of the current buffer contents.
    pub fn snapshot(&self) -> StreamSnapshot {
        StreamSnapshot {
            stream: self.stream,
            head: self.head.clone(),
            tail: self.tail(),
            total_bytes: self.total_bytes,
            dropped_bytes: self.dropped_bytes,
            dropped_lines: self.dropped_lines,
            truncated: self.truncated,
            non_terminal_output: true,
        }
    }

    /// Renders retained content with a middle drop marker when truncated, or
    /// verbatim when not truncated.
    pub fn render_with_marker(&self) -> String {
        self.snapshot().render_with_marker()
    }

    /// Returns a [`TruncationRecord`] when bytes were dropped, or `None`.
    pub const fn truncation_record(&self) -> Option<TruncationRecord> {
        if self.truncated {
            Some(TruncationRecord {
                stream: self.stream,
                dropped_bytes: self.dropped_bytes,
                dropped_items: self.dropped_lines,
            })
        } else {
            None
        }
    }

    fn ingest_valid_str(&mut self, text: &str) {
        if self.stream_clipped && self.limit.max_line_bytes.is_none() {
            let tail_cap = self.limit.tail_bytes();
            if tail_cap == 0 {
                self.dropped_bytes = self.dropped_bytes.saturating_add(text.len() as u64);
                let newlines = text.bytes().filter(|&b| b == b'\n').count() as u64;
                self.dropped_lines = self.dropped_lines.saturating_add(newlines);
                return;
            }
            if text.len() > tail_cap {
                self.dropped_bytes = self.dropped_bytes.saturating_add(self.tail.len() as u64);
                let old_newlines = self.tail.iter().filter(|&&b| b == b'\n').count() as u64;
                self.dropped_lines = self.dropped_lines.saturating_add(old_newlines);
                self.tail.clear();

                let start = ceil_char_boundary(text, text.len() - tail_cap);
                self.dropped_bytes = self.dropped_bytes.saturating_add(start as u64);
                let skip_newlines = text[..start].bytes().filter(|&b| b == b'\n').count() as u64;
                self.dropped_lines = self.dropped_lines.saturating_add(skip_newlines);
                self.tail.extend(text[start..].bytes());
                return;
            }
        }
        for ch in text.chars() {
            if ch == '\n' {
                self.current_line_bytes = 0;
                self.current_line_clipped = false;
                self.ingest_char('\n');
                continue;
            }
            let ch_len = ch.len_utf8();
            if let Some(line_cap) = self.limit.max_line_bytes {
                if self.current_line_clipped || self.current_line_bytes + ch_len > line_cap {
                    self.current_line_clipped = true;
                    self.truncated = true;
                    self.dropped_bytes = self.dropped_bytes.saturating_add(ch_len as u64);
                    continue;
                }
                self.current_line_bytes += ch_len;
            }
            self.ingest_char(ch);
        }
    }

    fn ingest_char(&mut self, ch: char) {
        let mut encoded = [0u8; 4];
        let ch_bytes = ch.encode_utf8(&mut encoded).as_bytes();

        if !self.stream_clipped {
            if self.head.len() + ch_bytes.len() <= self.limit.max_bytes {
                self.head.push(ch);
                return;
            }
            self.enter_clipped_mode();
        }
        self.push_tail_char_bytes(ch_bytes);
    }

    fn enter_clipped_mode(&mut self) {
        self.stream_clipped = true;
        self.truncated = true;
        let split_at = floor_char_boundary(&self.head, self.limit.head_bytes);
        let overflow = self.head.split_off(split_at);
        for ch in overflow.chars() {
            let mut encoded = [0u8; 4];
            let ch_bytes = ch.encode_utf8(&mut encoded).as_bytes();
            self.push_tail_char_bytes(ch_bytes);
        }
    }

    fn push_tail_char_bytes(&mut self, ch_bytes: &[u8]) {
        let tail_cap = self.limit.tail_bytes();
        if tail_cap == 0 {
            self.dropped_bytes = self.dropped_bytes.saturating_add(ch_bytes.len() as u64);
            if ch_bytes == b"\n" {
                self.dropped_lines = self.dropped_lines.saturating_add(1);
            }
            return;
        }
        for &byte in ch_bytes {
            if self.tail.len() == tail_cap
                && let Some(evicted) = self.tail.pop_front()
            {
                self.dropped_bytes = self.dropped_bytes.saturating_add(1);
                if evicted == b'\n' {
                    self.dropped_lines = self.dropped_lines.saturating_add(1);
                }
            }
            self.tail.push_back(byte);
        }
        self.trim_tail_leading_continuations();
    }

    fn trim_tail_leading_continuations(&mut self) {
        while let Some(&front) = self.tail.front() {
            if (front & 0xC0) == 0x80 {
                let _ = self.tail.pop_front();
                self.dropped_bytes = self.dropped_bytes.saturating_add(1);
            } else {
                break;
            }
        }
    }
}

/// Severity level of a structured diagnostic.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum DiagnosticSeverity {
    /// Fatal or semantic error diagnostic.
    Error,
    /// Non-fatal warning diagnostic.
    Warning,
    /// Informational diagnostic.
    Info,
}

/// Exact diagnostic totals by severity across all emitted diagnostics,
/// including entries dropped by retention bounds.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct SeverityCounts {
    /// Total error diagnostics seen.
    pub error: u64,
    /// Total warning diagnostics seen.
    pub warning: u64,
    /// Total informational diagnostics seen.
    pub info: u64,
}

impl SeverityCounts {
    /// Increments the counter for `severity`.
    pub fn record(&mut self, severity: DiagnosticSeverity) {
        match severity {
            DiagnosticSeverity::Error => self.error = self.error.saturating_add(1),
            DiagnosticSeverity::Warning => self.warning = self.warning.saturating_add(1),
            DiagnosticSeverity::Info => self.info = self.info.saturating_add(1),
        }
    }

    /// Returns the sum of error, warning, and informational counts.
    pub const fn total(&self) -> u64 {
        self.error
            .saturating_add(self.warning)
            .saturating_add(self.info)
    }
}

/// One-based source location attached to a diagnostic.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct SourcePosition {
    /// Line number.
    pub line: u32,
    /// Column number.
    pub column: u32,
}

impl SourcePosition {
    /// Creates a source position at `(line, column)`.
    pub const fn new(line: u32, column: u32) -> Self {
        Self { line, column }
    }
}

/// Structured diagnostic retained within configured byte and count bounds.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Diagnostic {
    /// Diagnostic severity.
    pub severity: DiagnosticSeverity,
    /// Optional source location.
    pub position: Option<SourcePosition>,
    /// Retained UTF-8 message text (`<= max_diagnostic_bytes`).
    pub message: String,
    /// Original byte length of the diagnostic message before truncation.
    pub original_bytes: usize,
    /// Whether `message` was truncated at a UTF-8 codepoint boundary.
    pub truncated: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct DiagnosticKey {
    unpositioned: bool,
    position: Option<SourcePosition>,
    seq: u64,
}

impl DiagnosticKey {
    const fn new(position: Option<SourcePosition>, seq: u64) -> Self {
        Self {
            unpositioned: position.is_none(),
            position,
            seq,
        }
    }
}

/// Bounded diagnostic collector preserving exact [`SeverityCounts`] and the
/// earliest source-ordered diagnostics in `O(max_diagnostics)` memory.
#[derive(Clone, Debug)]
pub struct DiagnosticLog {
    max_diagnostics: usize,
    max_diagnostic_bytes: usize,
    next_seq: u64,
    entries: BTreeMap<DiagnosticKey, Diagnostic>,
    severity_counts: SeverityCounts,
    dropped_diagnostics: u64,
    dropped_bytes: u64,
}

impl DiagnosticLog {
    /// Creates a bounded diagnostic log with the given entry and message limits.
    pub fn new(max_diagnostics: usize, max_diagnostic_bytes: usize) -> Self {
        Self {
            max_diagnostics,
            max_diagnostic_bytes,
            next_seq: 0,
            entries: BTreeMap::new(),
            severity_counts: SeverityCounts::default(),
            dropped_diagnostics: 0,
            dropped_bytes: 0,
        }
    }

    /// Records a diagnostic, updating exact severity totals and keeping at most
    /// `max_diagnostics` earliest source-ordered entries.
    pub fn push(
        &mut self,
        severity: DiagnosticSeverity,
        position: Option<SourcePosition>,
        message: &str,
    ) {
        self.severity_counts.record(severity);
        let seq = self.next_seq;
        self.next_seq = self.next_seq.saturating_add(1);

        if self.max_diagnostics == 0 {
            self.dropped_diagnostics = self.dropped_diagnostics.saturating_add(1);
            self.dropped_bytes = self.dropped_bytes.saturating_add(message.len() as u64);
            return;
        }

        let key = DiagnosticKey::new(position, seq);
        if self.entries.len() == self.max_diagnostics
            && let Some((last_key, _)) = self.entries.last_key_value()
            && key >= *last_key
        {
            self.dropped_diagnostics = self.dropped_diagnostics.saturating_add(1);
            self.dropped_bytes = self.dropped_bytes.saturating_add(message.len() as u64);
            return;
        }

        let original_bytes = message.len();
        let kept_len = floor_char_boundary(message, self.max_diagnostic_bytes);
        let truncated = kept_len < original_bytes;
        let dropped_here = (original_bytes - kept_len) as u64;
        self.dropped_bytes = self.dropped_bytes.saturating_add(dropped_here);

        self.entries.insert(
            key,
            Diagnostic {
                severity,
                position,
                message: message[..kept_len].to_owned(),
                original_bytes,
                truncated,
            },
        );

        if self.entries.len() > self.max_diagnostics
            && let Some((_, evicted)) = self.entries.pop_last()
        {
            self.dropped_diagnostics = self.dropped_diagnostics.saturating_add(1);
            self.dropped_bytes = self
                .dropped_bytes
                .saturating_add(evicted.message.len() as u64);
        }
    }

    /// Iterates over retained diagnostics in deterministic `(position, sequence)` order.
    pub fn iter(&self) -> impl Iterator<Item = &Diagnostic> {
        self.entries.values()
    }

    /// Returns the number of currently retained diagnostics.
    pub fn len(&self) -> usize {
        self.entries.len()
    }

    /// Returns `true` when no diagnostics are retained.
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    /// Returns exact diagnostic counts by severity across all pushed entries.
    pub const fn severity_counts(&self) -> SeverityCounts {
        self.severity_counts
    }

    /// Returns the number of diagnostics dropped by `max_diagnostics`.
    pub const fn dropped_diagnostics(&self) -> u64 {
        self.dropped_diagnostics
    }

    /// Returns total diagnostic message bytes dropped due to count or size caps.
    pub const fn dropped_bytes(&self) -> u64 {
        self.dropped_bytes
    }
}

/// Bounded proof-goal snapshot retained for display.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct GoalSnapshot {
    /// Zero-based or logical goal index supplied by the worker.
    pub index: u32,
    /// Retained UTF-8 goal text (`<= max_goal_bytes`).
    pub text: String,
    /// Original byte length of the goal text before truncation.
    pub original_bytes: usize,
    /// Whether `text` was truncated at a UTF-8 codepoint boundary.
    pub truncated: bool,
}

/// Bounded collector for goal snapshots keeping `O(max_goals)` memory.
#[derive(Clone, Debug)]
pub struct GoalSnapshotLog {
    max_goals: usize,
    max_goal_bytes: usize,
    goals: Vec<GoalSnapshot>,
    total_goals: u64,
    dropped_goals: u64,
    dropped_bytes: u64,
}

impl GoalSnapshotLog {
    /// Creates a bounded goal snapshot collector.
    pub fn new(max_goals: usize, max_goal_bytes: usize) -> Self {
        Self {
            max_goals,
            max_goal_bytes,
            goals: Vec::new(),
            total_goals: 0,
            dropped_goals: 0,
            dropped_bytes: 0,
        }
    }

    /// Records a goal snapshot, truncating `text` at a UTF-8 codepoint boundary
    /// or dropping the entry if `max_goals` has already been reached.
    pub fn push(&mut self, index: u32, text: &str) {
        self.total_goals = self.total_goals.saturating_add(1);
        if self.goals.len() >= self.max_goals {
            self.dropped_goals = self.dropped_goals.saturating_add(1);
            self.dropped_bytes = self.dropped_bytes.saturating_add(text.len() as u64);
            return;
        }
        let original_bytes = text.len();
        let kept_len = floor_char_boundary(text, self.max_goal_bytes);
        let truncated = kept_len < original_bytes;
        self.dropped_bytes = self
            .dropped_bytes
            .saturating_add((original_bytes - kept_len) as u64);
        self.goals.push(GoalSnapshot {
            index,
            text: text[..kept_len].to_owned(),
            original_bytes,
            truncated,
        });
    }

    /// Returns the retained goal snapshots in insertion order.
    pub fn goals(&self) -> &[GoalSnapshot] {
        &self.goals
    }

    /// Returns the number of retained goal snapshots.
    pub const fn len(&self) -> usize {
        self.goals.len()
    }

    /// Returns `true` when no goal snapshots are retained.
    pub const fn is_empty(&self) -> bool {
        self.goals.is_empty()
    }

    /// Returns the total number of goal snapshots received (including dropped ones).
    pub const fn total_goals(&self) -> u64 {
        self.total_goals
    }

    /// Returns the number of goal snapshots dropped by `max_goals`.
    pub const fn dropped_goals(&self) -> u64 {
        self.dropped_goals
    }

    /// Returns total goal bytes dropped due to count or per-goal byte limits.
    pub const fn dropped_bytes(&self) -> u64 {
        self.dropped_bytes
    }
}

/// Progress update timestamped by an injected logical clock.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct ProgressUpdate {
    /// Human-readable phase label.
    pub phase: String,
    /// Completed work units.
    pub completed: u64,
    /// Optional total work units.
    pub total: Option<u64>,
    /// Logical monotonic timestamp in nanoseconds.
    pub timestamp_ns: u64,
}

impl ProgressUpdate {
    /// Creates a progress update.
    pub fn new(
        phase: impl Into<String>,
        completed: u64,
        total: Option<u64>,
        timestamp_ns: u64,
    ) -> Self {
        Self {
            phase: phase.into(),
            completed,
            total,
            timestamp_ns,
        }
    }
}

/// Rate-coalescing tracker retaining only the latest [`ProgressUpdate`] in `O(1)` memory.
#[derive(Clone, Debug)]
pub struct ProgressTracker {
    min_interval_ns: u64,
    last_emitted_ns: Option<u64>,
    latest: Option<ProgressUpdate>,
    coalesced: u64,
    emitted: u64,
}

impl ProgressTracker {
    /// Creates a tracker that emits updates separated by at least `min_interval_ns`.
    pub const fn new(min_interval_ns: u64) -> Self {
        Self {
            min_interval_ns,
            last_emitted_ns: None,
            latest: None,
            coalesced: 0,
            emitted: 0,
        }
    }

    /// Records a progress update, returning `Some(update)` when it should be
    /// emitted immediately or `None` when coalesced within `min_interval_ns`.
    pub fn record(&mut self, update: ProgressUpdate) -> Option<ProgressUpdate> {
        let should_emit = match self.last_emitted_ns {
            None => true,
            Some(last) => update.timestamp_ns >= last.saturating_add(self.min_interval_ns),
        };
        if should_emit {
            self.last_emitted_ns = Some(update.timestamp_ns);
            self.emitted = self.emitted.saturating_add(1);
            self.latest = Some(update.clone());
            Some(update)
        } else {
            self.coalesced = self.coalesced.saturating_add(1);
            self.latest = Some(update);
            None
        }
    }

    /// Returns a reference to the latest observed progress update, if any.
    pub fn latest(&self) -> Option<&ProgressUpdate> {
        self.latest.as_ref()
    }

    /// Takes and clears the latest observed progress update, if any.
    pub fn take_latest(&mut self) -> Option<ProgressUpdate> {
        self.latest.take()
    }

    /// Returns the number of updates coalesced within `min_interval_ns`.
    pub const fn coalesced(&self) -> u64 {
        self.coalesced
    }

    /// Returns the number of updates emitted immediately.
    pub const fn emitted(&self) -> u64 {
        self.emitted
    }

    /// Returns the configured minimum logical emission interval in nanoseconds.
    pub const fn min_interval_ns(&self) -> u64 {
        self.min_interval_ns
    }
}

/// Current state of the job-level raw output byte budget.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum OutputBudgetStatus {
    /// Total raw output bytes remain within the configured ceiling (or none is set).
    WithinBudget,
    /// Total raw output bytes exceeded the configured job-level ceiling.
    Exceeded {
        /// Total raw output bytes observed.
        total_bytes: u64,
        /// Configured job-level output byte limit.
        limit_bytes: u64,
    },
}

/// One-shot crossing indicator returned by [`OutputPipeline`] writes.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum OutputBudgetCrossing {
    /// Total raw output bytes remain within budget.
    WithinBudget,
    /// This write was the first to exceed `max_total_output_bytes`.
    NewlyExceeded {
        /// Total raw output bytes observed when crossing occurred.
        total_bytes: u64,
        /// Configured job-level output byte limit.
        limit_bytes: u64,
    },
    /// The job-level output byte budget had already been exceeded earlier.
    AlreadyExceeded {
        /// Total raw output bytes observed so far.
        total_bytes: u64,
        /// Configured job-level output byte limit.
        limit_bytes: u64,
    },
}

impl OutputBudgetCrossing {
    /// Returns `true` only on the first write that crossed the output budget.
    pub const fn is_newly_exceeded(self) -> bool {
        matches!(self, Self::NewlyExceeded { .. })
    }

    /// Returns `true` when the output budget is exceeded (newly or already).
    pub const fn is_exceeded(self) -> bool {
        matches!(
            self,
            Self::NewlyExceeded { .. } | Self::AlreadyExceeded { .. }
        )
    }
}

/// Structured proof-checker verdict kept strictly separate from free-text
/// [`StreamKind::CheckerLog`] truncation.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum CheckerVerdict {
    /// Checker accepted the exported proof.
    Accepted,
    /// Checker rejected the exported proof.
    Rejected,
}

impl CheckerVerdict {
    /// Converts this structured verdict into the corresponding worker [`FinishReport`].
    pub const fn to_finish_report(self) -> FinishReport {
        match self {
            Self::Accepted => FinishReport::CompletedOk,
            Self::Rejected => FinishReport::SemanticError(SemanticError::CheckerRejected),
        }
    }
}

/// Complete structured summary of output retention, truncation, diagnostics,
/// goals, progress coalescing, and output byte budget status for a job.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OutputSummary {
    /// Per-stream truncation records for every stream that dropped bytes.
    pub truncations: Vec<TruncationRecord>,
    /// Exact diagnostic counts by severity across all pushed diagnostics.
    pub severity_counts: SeverityCounts,
    /// Number of diagnostics dropped due to `max_diagnostics`.
    pub dropped_diagnostics: u64,
    /// Number of diagnostic message bytes dropped due to count or size caps.
    pub dropped_diagnostic_bytes: u64,
    /// Total goal snapshots received (including dropped entries).
    pub total_goals: u64,
    /// Number of goal snapshots dropped due to `max_goals`.
    pub dropped_goals: u64,
    /// Number of goal snapshot bytes dropped due to count or size caps.
    pub dropped_goal_bytes: u64,
    /// Number of progress updates coalesced within `progress_min_interval_ns`.
    pub coalesced_progress: u64,
    /// Total raw output bytes observed across all streams and structured payloads.
    pub total_raw_bytes: u64,
    /// Whether the job-level raw output byte budget was exceeded.
    pub output_budget_exceeded: bool,
    /// Marker confirming captured text output is non-terminal and never alters
    /// structured verdicts or job terminal states.
    pub non_terminal_output: bool,
}

impl OutputSummary {
    /// Returns `true` if any stream, diagnostic, or goal experienced truncation or dropping.
    pub fn has_truncation(&self) -> bool {
        !self.truncations.is_empty()
            || self.dropped_diagnostics > 0
            || self.dropped_diagnostic_bytes > 0
            || self.dropped_goals > 0
            || self.dropped_goal_bytes > 0
    }
}

/// Job-scoped bounded output pipeline combining all text streams, diagnostics,
/// goal snapshots, progress coalescing, and the job-level output byte budget.
#[derive(Clone, Debug)]
pub struct OutputPipeline {
    limits: OutputLimits,
    stdout: BoundedStreamBuffer,
    stderr: BoundedStreamBuffer,
    checker_log: BoundedStreamBuffer,
    diagnostics: DiagnosticLog,
    goals: GoalSnapshotLog,
    progress: ProgressTracker,
    total_raw_bytes: u64,
    budget_exceeded: bool,
}

impl OutputPipeline {
    /// Creates a validated bounded output pipeline for a single job.
    pub fn new(limits: OutputLimits) -> Result<Self, OutputLimitError> {
        limits.validate()?;
        Ok(Self {
            stdout: BoundedStreamBuffer::new(StreamKind::Stdout, limits.stdout)?,
            stderr: BoundedStreamBuffer::new(StreamKind::Stderr, limits.stderr)?,
            checker_log: BoundedStreamBuffer::new(StreamKind::CheckerLog, limits.checker_log)?,
            diagnostics: DiagnosticLog::new(limits.max_diagnostics, limits.max_diagnostic_bytes),
            goals: GoalSnapshotLog::new(limits.max_goals, limits.max_goal_bytes),
            progress: ProgressTracker::new(limits.progress_min_interval_ns),
            limits,
            total_raw_bytes: 0,
            budget_exceeded: false,
        })
    }

    /// Pushes raw bytes into `stream` and checks the job-level output byte budget.
    pub fn push_bytes(&mut self, stream: StreamKind, bytes: &[u8]) -> OutputBudgetCrossing {
        match stream {
            StreamKind::Stdout => self.stdout.push_bytes(bytes),
            StreamKind::Stderr => self.stderr.push_bytes(bytes),
            StreamKind::CheckerLog => self.checker_log.push_bytes(bytes),
        }
        self.account_raw_bytes(bytes.len() as u64)
    }

    /// Pushes raw bytes into [`StreamKind::Stdout`].
    pub fn push_stdout(&mut self, bytes: &[u8]) -> OutputBudgetCrossing {
        self.push_bytes(StreamKind::Stdout, bytes)
    }

    /// Pushes raw bytes into [`StreamKind::Stderr`].
    pub fn push_stderr(&mut self, bytes: &[u8]) -> OutputBudgetCrossing {
        self.push_bytes(StreamKind::Stderr, bytes)
    }

    /// Pushes raw bytes into [`StreamKind::CheckerLog`].
    pub fn push_checker_log(&mut self, bytes: &[u8]) -> OutputBudgetCrossing {
        self.push_bytes(StreamKind::CheckerLog, bytes)
    }

    /// Records a structured diagnostic and accounts its raw message bytes against
    /// the job-level output byte budget.
    pub fn push_diagnostic(
        &mut self,
        severity: DiagnosticSeverity,
        position: Option<SourcePosition>,
        message: &str,
    ) -> OutputBudgetCrossing {
        self.diagnostics.push(severity, position, message);
        self.account_raw_bytes(message.len() as u64)
    }

    /// Records a goal snapshot and accounts its raw bytes against the job-level
    /// output byte budget.
    pub fn push_goal(&mut self, index: u32, text: &str) -> OutputBudgetCrossing {
        self.goals.push(index, text);
        self.account_raw_bytes(text.len() as u64)
    }

    /// Records a logical-clock progress update, returning `Some(update)` when
    /// emitted immediately or `None` when coalesced.
    pub fn record_progress(&mut self, update: ProgressUpdate) -> Option<ProgressUpdate> {
        self.progress.record(update)
    }

    /// Returns the configured limits.
    pub const fn limits(&self) -> OutputLimits {
        self.limits
    }

    /// Returns total raw output bytes accounted across streams and structured payloads.
    pub const fn total_raw_bytes(&self) -> u64 {
        self.total_raw_bytes
    }

    /// Returns the current job-level output byte budget status.
    pub const fn budget_status(&self) -> OutputBudgetStatus {
        match self.limits.max_total_output_bytes {
            Some(limit_bytes) if self.budget_exceeded => OutputBudgetStatus::Exceeded {
                total_bytes: self.total_raw_bytes,
                limit_bytes,
            },
            _ => OutputBudgetStatus::WithinBudget,
        }
    }

    /// Returns a shared reference to the stream buffer for `kind`.
    pub const fn stream(&self, kind: StreamKind) -> &BoundedStreamBuffer {
        match kind {
            StreamKind::Stdout => &self.stdout,
            StreamKind::Stderr => &self.stderr,
            StreamKind::CheckerLog => &self.checker_log,
        }
    }

    /// Returns a shared reference to the stdout buffer.
    pub const fn stdout(&self) -> &BoundedStreamBuffer {
        &self.stdout
    }

    /// Returns a shared reference to the stderr buffer.
    pub const fn stderr(&self) -> &BoundedStreamBuffer {
        &self.stderr
    }

    /// Returns a shared reference to the checker log buffer.
    pub const fn checker_log(&self) -> &BoundedStreamBuffer {
        &self.checker_log
    }

    /// Returns a shared reference to the bounded diagnostic log.
    pub const fn diagnostics(&self) -> &DiagnosticLog {
        &self.diagnostics
    }

    /// Returns a shared reference to the bounded goal snapshot log.
    pub const fn goals(&self) -> &GoalSnapshotLog {
        &self.goals
    }

    /// Returns a shared reference to the progress tracker.
    pub const fn progress(&self) -> &ProgressTracker {
        &self.progress
    }

    /// Flushes trailing incomplete UTF-8 prefixes on all streams and returns the
    /// final [`OutputSummary`].
    pub fn finish_summary(&mut self) -> OutputSummary {
        self.stdout.finish();
        self.stderr.finish();
        self.checker_log.finish();

        let mut truncations = Vec::new();
        for buf in [&self.stdout, &self.stderr, &self.checker_log] {
            if let Some(record) = buf.truncation_record() {
                truncations.push(record);
            }
        }

        OutputSummary {
            truncations,
            severity_counts: self.diagnostics.severity_counts(),
            dropped_diagnostics: self.diagnostics.dropped_diagnostics(),
            dropped_diagnostic_bytes: self.diagnostics.dropped_bytes(),
            total_goals: self.goals.total_goals(),
            dropped_goals: self.goals.dropped_goals(),
            dropped_goal_bytes: self.goals.dropped_bytes(),
            coalesced_progress: self.progress.coalesced(),
            total_raw_bytes: self.total_raw_bytes,
            output_budget_exceeded: self.budget_exceeded,
            non_terminal_output: true,
        }
    }

    fn account_raw_bytes(&mut self, bytes: u64) -> OutputBudgetCrossing {
        self.total_raw_bytes = self.total_raw_bytes.saturating_add(bytes);
        let Some(limit_bytes) = self.limits.max_total_output_bytes else {
            return OutputBudgetCrossing::WithinBudget;
        };
        if self.total_raw_bytes > limit_bytes {
            if self.budget_exceeded {
                OutputBudgetCrossing::AlreadyExceeded {
                    total_bytes: self.total_raw_bytes,
                    limit_bytes,
                }
            } else {
                self.budget_exceeded = true;
                OutputBudgetCrossing::NewlyExceeded {
                    total_bytes: self.total_raw_bytes,
                    limit_bytes,
                }
            }
        } else {
            OutputBudgetCrossing::WithinBudget
        }
    }
}

fn floor_char_boundary(s: &str, max_bytes: usize) -> usize {
    let mut idx = max_bytes.min(s.len());
    while idx > 0 && !s.is_char_boundary(idx) {
        idx -= 1;
    }
    idx
}

fn ceil_char_boundary(s: &str, min_bytes: usize) -> usize {
    let mut idx = min_bytes.min(s.len());
    while idx < s.len() && !s.is_char_boundary(idx) {
        idx += 1;
    }
    idx
}
