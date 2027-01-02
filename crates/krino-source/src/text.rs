//! Source text ingestion, UTF-8 validation, LF-only snapshot normalization,
//! standalone-CR rejection, and frozen size caps.
//!
//! Every internal position in `krino-source` refers exclusively to bytes of a
//! [`NormalizedSource`] snapshot (valid UTF-8 using LF line endings only).
//! When disk input contained CRLF (`\r\n`), ingestion converts `\r\n` to `\n`,
//! records `crlf_normalized = true`, and preserves `raw_sha256` (the SHA-256
//! digest of the pre-normalization bytes). Snapshot byte offsets must never be
//! indexed directly against unnormalized disk bytes when `crlf_normalized` is
//! `true`. Standalone CR (`U+000D` not followed by `U+000A`) is unconditionally
//! rejected because LSP treats lone CR as a line break while Lean's `FileMap`
//! does not.

use std::fmt;

use crate::position::{PositionError, SourceIndex};
use crate::sha256::{format_hex, sha256_bytes};

/// Frozen upper bound for a single unit's source bytes (`1 MiB`).
pub const MAX_UNIT_BYTES: usize = 1024 * 1024;

/// Frozen upper bound for a single line's content bytes (`16 KiB`).
pub const MAX_LINE_BYTES: usize = 16 * 1024;

/// Frozen upper bound for the combined source bytes of a problem (`4 MiB`).
pub const MAX_PROBLEM_BYTES: usize = 4 * 1024 * 1024;

/// Frozen upper bound for the number of proof units in a problem (`256`).
pub const MAX_PROBLEM_UNITS: usize = 256;

/// Size caps applied when ingesting raw source text.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SourceTextLimits {
    pub max_bytes: usize,
    pub max_line_bytes: usize,
}

impl SourceTextLimits {
    /// Frozen default limits for a single proof unit (`1 MiB` total, `16 KiB` per line).
    pub const UNIT_DEFAULT: Self = Self {
        max_bytes: MAX_UNIT_BYTES,
        max_line_bytes: MAX_LINE_BYTES,
    };

    /// Frozen default limits for a complete problem (`4 MiB` total, `16 KiB` per line).
    pub const PROBLEM_DEFAULT: Self = Self {
        max_bytes: MAX_PROBLEM_BYTES,
        max_line_bytes: MAX_LINE_BYTES,
    };
}

/// Errors returned when ingesting raw source bytes into a [`NormalizedSource`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SourceTextError {
    /// Input exceeded the configured byte limit (never truncated).
    ExceedsMaxBytes { len: usize, max_bytes: usize },
    /// Input was not valid UTF-8.
    InvalidUtf8 { valid_up_to: usize },
    /// Input contained a standalone `\r` (`U+000D`) not followed by `\n`.
    StandaloneCarriageReturn { byte_offset: usize, line: u32 },
    /// A single line exceeded the configured per-line byte cap (never truncated).
    LineExceedsMaxBytes {
        line: u32,
        len: usize,
        max_line_bytes: usize,
    },
    /// Failed indexing the normalized text (e.g., line count overflow).
    Index(PositionError),
}

impl fmt::Display for SourceTextError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::ExceedsMaxBytes { len, max_bytes } => {
                write!(f, "source length {len} bytes exceeds limit {max_bytes}")
            }
            Self::InvalidUtf8 { valid_up_to } => {
                write!(f, "invalid UTF-8 at byte offset {valid_up_to}")
            }
            Self::StandaloneCarriageReturn { byte_offset, line } => write!(
                f,
                "standalone CR (U+000D) rejected at raw byte offset {byte_offset} (line {line})"
            ),
            Self::LineExceedsMaxBytes {
                line,
                len,
                max_line_bytes,
            } => write!(
                f,
                "line {line} length {len} bytes exceeds per-line limit {max_line_bytes}"
            ),
            Self::Index(err) => write!(f, "source index error: {err}"),
        }
    }
}

impl std::error::Error for SourceTextError {}

/// Validated, LF-only UTF-8 source snapshot with raw provenance metadata.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NormalizedSource {
    index: SourceIndex,
    raw_sha256: [u8; 32],
    snapshot_sha256: [u8; 32],
    crlf_normalized: bool,
    crlf_count: usize,
}

impl NormalizedSource {
    /// Ingests raw bytes with [`SourceTextLimits::UNIT_DEFAULT`]:
    /// checks raw size cap, validates UTF-8, rejects standalone `\r`,
    /// normalizes `\r\n` to `\n`, checks per-line byte cap, and computes both
    /// raw and normalized SHA-256 digests.
    pub fn ingest_unit_bytes(raw: &[u8]) -> Result<Self, SourceTextError> {
        Self::ingest_bytes(raw, SourceTextLimits::UNIT_DEFAULT)
    }

    /// Ingests raw bytes under explicit [`SourceTextLimits`].
    pub fn ingest_bytes(raw: &[u8], limits: SourceTextLimits) -> Result<Self, SourceTextError> {
        if raw.len() > limits.max_bytes {
            return Err(SourceTextError::ExceedsMaxBytes {
                len: raw.len(),
                max_bytes: limits.max_bytes,
            });
        }
        let text = std::str::from_utf8(raw).map_err(|e| SourceTextError::InvalidUtf8 {
            valid_up_to: e.valid_up_to(),
        })?;

        let raw_bytes = text.as_bytes();
        let mut normalized = String::with_capacity(raw_bytes.len());
        let mut crlf_count = 0usize;
        let mut line_no = 1u32;
        let mut line_start_norm = 0usize;
        let mut i = 0usize;

        while i < raw_bytes.len() {
            match raw_bytes[i] {
                b'\r' => {
                    if i + 1 < raw_bytes.len() && raw_bytes[i + 1] == b'\n' {
                        let line_len = normalized.len() - line_start_norm;
                        if line_len > limits.max_line_bytes {
                            return Err(SourceTextError::LineExceedsMaxBytes {
                                line: line_no,
                                len: line_len,
                                max_line_bytes: limits.max_line_bytes,
                            });
                        }
                        normalized.push('\n');
                        crlf_count += 1;
                        line_no = line_no.saturating_add(1);
                        line_start_norm = normalized.len();
                        i += 2;
                    } else {
                        return Err(SourceTextError::StandaloneCarriageReturn {
                            byte_offset: i,
                            line: line_no,
                        });
                    }
                }
                b'\n' => {
                    let line_len = normalized.len() - line_start_norm;
                    if line_len > limits.max_line_bytes {
                        return Err(SourceTextError::LineExceedsMaxBytes {
                            line: line_no,
                            len: line_len,
                            max_line_bytes: limits.max_line_bytes,
                        });
                    }
                    normalized.push('\n');
                    line_no = line_no.saturating_add(1);
                    line_start_norm = normalized.len();
                    i += 1;
                }
                _ => {
                    let chunk_start = i;
                    while i < raw_bytes.len() && raw_bytes[i] != b'\r' && raw_bytes[i] != b'\n' {
                        i += 1;
                    }
                    // Safe: `b'\r'` and `b'\n'` are ASCII, so boundaries align with UTF-8 char boundaries.
                    normalized.push_str(&text[chunk_start..i]);
                }
            }
        }

        let final_line_len = normalized.len() - line_start_norm;
        if final_line_len > limits.max_line_bytes {
            return Err(SourceTextError::LineExceedsMaxBytes {
                line: line_no,
                len: final_line_len,
                max_line_bytes: limits.max_line_bytes,
            });
        }

        let raw_sha256 = sha256_bytes(raw);
        let crlf_normalized = crlf_count > 0;
        let snapshot_sha256 = if crlf_normalized {
            sha256_bytes(normalized.as_bytes())
        } else {
            raw_sha256
        };
        let index = SourceIndex::new(normalized).map_err(SourceTextError::Index)?;

        Ok(Self {
            index,
            raw_sha256,
            snapshot_sha256,
            crlf_normalized,
            crlf_count,
        })
    }

    /// Normalized LF-only UTF-8 snapshot text.
    pub fn text(&self) -> &str {
        self.index.text()
    }

    /// [`SourceIndex`] over the normalized LF-only snapshot bytes.
    pub fn index(&self) -> &SourceIndex {
        &self.index
    }

    /// SHA-256 digest of the raw disk bytes prior to CRLF normalization.
    pub const fn raw_sha256(&self) -> &[u8; 32] {
        &self.raw_sha256
    }

    /// Lowercase hex SHA-256 digest of the raw disk bytes.
    pub fn raw_sha256_hex(&self) -> String {
        format_hex(&self.raw_sha256)
    }

    /// SHA-256 digest of the normalized LF-only snapshot bytes.
    pub const fn snapshot_sha256(&self) -> &[u8; 32] {
        &self.snapshot_sha256
    }

    /// Lowercase hex SHA-256 digest of the normalized snapshot bytes.
    pub fn snapshot_sha256_hex(&self) -> String {
        format_hex(&self.snapshot_sha256)
    }

    /// Returns `true` when one or more CRLF pairs were normalized to LF.
    /// When `true`, snapshot byte offsets must not be applied directly to the
    /// raw disk bytes.
    pub const fn crlf_normalized(&self) -> bool {
        self.crlf_normalized
    }

    /// Number of CRLF line terminators converted to LF during ingestion.
    pub const fn crlf_count(&self) -> usize {
        self.crlf_count
    }

    /// Original pre-normalization byte length (`text().len() + crlf_count()`).
    pub fn raw_byte_len(&self) -> usize {
        self.text().len().saturating_add(self.crlf_count)
    }
}
