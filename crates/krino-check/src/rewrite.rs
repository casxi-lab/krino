//! Trusted pure-byte statement-side source rewriting and verification.
//!
//! Replaces half-open UTF-8 proof-body byte spans `[start, end)` with the fixed
//! bytes `:= sorry` and independently verifies that the rewritten source differs
//! from the original exclusively inside those spans.
//!
//! Inputs containing carriage-return (`0x0D`) bytes are rejected up front so
//! Lean's CRLF-to-LF input normalization cannot shift reported UTF-8 byte
//! offsets relative to the original source bytes.
//!
//! **Contract boundary:** This module guarantees only that every byte outside
//! `spans` is unchanged and that every span in `spans` was replaced with
//! `:= sorry`. It does not parse Lean or prove that `spans` lie exclusively
//! inside theorem proof bodies (a span inside a `def` body leaves theorem type
//! signatures untouched while turning a depended-on definition into `sorry`);
//! verifying that depended-on definitions match belongs to downstream statement
//! comparison.

use crate::seal::RewriteSpan;

/// Fixed UTF-8 replacement bytes substituted for each proof-body span.
pub const PROOF_REPLACEMENT: &[u8] = b":= sorry";

define_unit_enum! {
    "Machine-readable reason source rewriting or rewrite verification failed.",
    RewriteErrorKind {
        InvalidUtf8 => "source is not valid UTF-8",
        CarriageReturn => "source contains forbidden carriage-return byte (0x0D)",
        EmptySpans => "rewrite span list must not be empty",
        InvalidSpan => "rewrite span is empty or out of bounds",
        UnsortedOrOverlappingSpans => "rewrite spans are unsorted or overlapping",
        NonCharBoundary => "rewrite span does not lie on UTF-8 character boundaries",
        UnexpectedDiff => "rewritten source differs outside spans or does not match replacement",
    }
}

/// Exhaustive list of every [`RewriteErrorKind`] variant.
pub const ALL_REWRITE_ERROR_KINDS: [RewriteErrorKind; 7] = [
    RewriteErrorKind::InvalidUtf8,
    RewriteErrorKind::CarriageReturn,
    RewriteErrorKind::EmptySpans,
    RewriteErrorKind::InvalidSpan,
    RewriteErrorKind::UnsortedOrOverlappingSpans,
    RewriteErrorKind::NonCharBoundary,
    RewriteErrorKind::UnexpectedDiff,
];

define_error!(
    "Error returned by proof-span rewriting or independent rewrite verification.",
    RewriteError,
    RewriteErrorKind
);

use RewriteErrorKind as R;

fn validate_lf_utf8<'a>(bytes: &'a [u8], label: &str) -> Result<&'a str, RewriteError> {
    if let Some(pos) = bytes.iter().position(|&b| b == b'\r') {
        return Err(RewriteError::new(
            R::CarriageReturn,
            format!("{label}: byte offset {pos}"),
        ));
    }
    std::str::from_utf8(bytes)
        .map_err(|e| RewriteError::new(R::InvalidUtf8, format!("{label}: {e}")))
}

fn checked_spans(
    source_text: &str,
    spans: &[RewriteSpan],
) -> Result<Vec<(usize, usize)>, RewriteError> {
    if spans.is_empty() {
        return Err(RewriteError::new(R::EmptySpans, "no rewrite spans"));
    }
    let len = source_text.len();
    let mut out = Vec::with_capacity(spans.len());
    let mut prev_end: Option<usize> = None;
    for (idx, span) in spans.iter().enumerate() {
        if span.start >= span.end {
            return Err(RewriteError::new(
                R::InvalidSpan,
                format!("span[{idx}] has start {} >= end {}", span.start, span.end),
            ));
        }
        let start = usize::try_from(span.start).map_err(|_| {
            RewriteError::new(R::InvalidSpan, format!("span[{idx}] start overflows usize"))
        })?;
        let end = usize::try_from(span.end).map_err(|_| {
            RewriteError::new(R::InvalidSpan, format!("span[{idx}] end overflows usize"))
        })?;
        if end > len {
            return Err(RewriteError::new(
                R::InvalidSpan,
                format!("span[{idx}] end {end} exceeds source length {len}"),
            ));
        }
        if let Some(pe) = prev_end
            && start < pe
        {
            return Err(RewriteError::new(
                R::UnsortedOrOverlappingSpans,
                format!("span[{idx}] start {start} precedes previous end {pe}"),
            ));
        }
        if !source_text.is_char_boundary(start) || !source_text.is_char_boundary(end) {
            return Err(RewriteError::new(
                R::NonCharBoundary,
                format!("span[{idx}] [{start}, {end}) is not on UTF-8 char boundaries"),
            ));
        }
        out.push((start, end));
        prev_end = Some(end);
    }
    Ok(out)
}

/// Validates that `source` is LF-only UTF-8 and that `spans` is a non-empty,
/// sorted, non-overlapping list of valid in-bounds UTF-8 half-open spans.
pub fn validate_rewrite_spans(source: &[u8], spans: &[RewriteSpan]) -> Result<(), RewriteError> {
    let text = validate_lf_utf8(source, "source")?;
    let _ = checked_spans(text, spans)?;
    Ok(())
}

/// Rewrites each half-open UTF-8 span in `spans` to [`PROOF_REPLACEMENT`]
/// (`:= sorry`) and independently verifies the result with
/// [`verify_rewritten_source`] before returning it.
pub fn rewrite_proof_spans_to_sorry(
    source: &[u8],
    spans: &[RewriteSpan],
) -> Result<Vec<u8>, RewriteError> {
    let text = validate_lf_utf8(source, "source")?;
    let checked = checked_spans(text, spans)?;

    let removed: usize = checked.iter().map(|&(s, e)| e - s).sum();
    let added = checked
        .len()
        .checked_mul(PROOF_REPLACEMENT.len())
        .ok_or_else(|| RewriteError::new(R::InvalidSpan, "replacement size overflow"))?;
    let out_len = (source.len() - removed)
        .checked_add(added)
        .ok_or_else(|| RewriteError::new(R::InvalidSpan, "rewritten length overflow"))?;

    let mut out = Vec::with_capacity(out_len);
    let mut cursor = 0usize;
    for &(start, end) in &checked {
        out.extend_from_slice(&source[cursor..start]);
        out.extend_from_slice(PROOF_REPLACEMENT);
        cursor = end;
    }
    out.extend_from_slice(&source[cursor..]);

    verify_rewritten_source(source, &out, spans)?;
    Ok(out)
}

/// Independently verifies that `rewritten` differs from `original` exclusively
/// at the half-open spans in `spans`, with each span replaced by the exact
/// bytes [`PROOF_REPLACEMENT`] (`:= sorry`).
pub fn verify_rewritten_source(
    original: &[u8],
    rewritten: &[u8],
    spans: &[RewriteSpan],
) -> Result<(), RewriteError> {
    let orig_text = validate_lf_utf8(original, "original")?;
    let _ = validate_lf_utf8(rewritten, "rewritten")?;
    let checked = checked_spans(orig_text, spans)?;

    let mut orig_pos = 0usize;
    let mut rew_pos = 0usize;
    for (idx, &(start, end)) in checked.iter().enumerate() {
        let gap = &original[orig_pos..start];
        let Some(rew_gap) = rewritten.get(rew_pos..rew_pos + gap.len()) else {
            return Err(RewriteError::new(
                R::UnexpectedDiff,
                format!("rewritten source truncated before span[{idx}]"),
            ));
        };
        if rew_gap != gap {
            return Err(RewriteError::new(
                R::UnexpectedDiff,
                format!("byte mismatch outside spans before span[{idx}]"),
            ));
        }
        rew_pos += gap.len();

        let Some(rep) = rewritten.get(rew_pos..rew_pos + PROOF_REPLACEMENT.len()) else {
            return Err(RewriteError::new(
                R::UnexpectedDiff,
                format!("rewritten source truncated inside span[{idx}]"),
            ));
        };
        if rep != PROOF_REPLACEMENT {
            return Err(RewriteError::new(
                R::UnexpectedDiff,
                format!("span[{idx}] does not equal `:= sorry`"),
            ));
        }
        rew_pos += PROOF_REPLACEMENT.len();
        orig_pos = end;
    }

    let tail = &original[orig_pos..];
    if rewritten.get(rew_pos..) != Some(tail) {
        return Err(RewriteError::new(
            R::UnexpectedDiff,
            "byte mismatch or length difference after final span",
        ));
    }
    Ok(())
}
