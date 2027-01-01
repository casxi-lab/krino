//! RFC 8785 (JCS) canonical JSON subset and raw-byte canonical verification.

use std::fmt::Write as _;

use crate::json::{self, JsonValue};
use crate::sha256::{self, Digest};

/// Largest safe integer accepted by krino's JCS subset (`2^53 - 1`).
pub const JCS_MAX_SAFE_INT: i64 = (1i64 << 53) - 1;
/// Smallest safe integer accepted by krino's JCS subset (`-(2^53 - 1)`).
pub const JCS_MIN_SAFE_INT: i64 = -JCS_MAX_SAFE_INT;
/// Maximum permitted JSON container nesting depth for JCS inputs.
pub const MAX_JCS_NESTING_DEPTH: usize = 32;

define_unit_enum!(
    "Machine-readable reason canonical JSON encoding or verification failed.",
    JcsErrorKind {
        InvalidJson => "invalid JSON",
        NonAsciiKey => "non-ASCII object key",
        NonIntegerNumber => "non-integer JSON number",
        NegativeZero => "negative zero JSON number",
        IntegerOutOfRange => "integer out of safe range",
        NotCanonical => "bytes are not in canonical JCS form",
    }
);

use JcsErrorKind as K;

define_error!(
    "Error returned by JCS canonicalization or raw-byte verification.",
    JcsError,
    JcsErrorKind
);

/// Serializes `value` into compact canonical JCS JSON.
pub fn canonicalize_value(value: &JsonValue) -> Result<String, JcsError> {
    let mut out = String::new();
    write_val(value, 0, &mut out)?;
    Ok(out)
}

fn parse_jcs_value(raw: &[u8]) -> Result<JsonValue, JcsError> {
    let text =
        std::str::from_utf8(raw).map_err(|e| JcsError::new(K::InvalidJson, e.to_string()))?;
    json::parse_json(text, MAX_JCS_NESTING_DEPTH)
        .map_err(|e| JcsError::new(K::InvalidJson, e.to_string()))
}

/// Strictly parses `raw`, canonicalizes it, and returns `(canonical, sha256)`.
pub fn canonicalize_json_bytes(raw: &[u8]) -> Result<(String, Digest), JcsError> {
    let canon = canonicalize_value(&parse_jcs_value(raw)?)?;
    Ok((canon.clone(), sha256::sha256(canon.as_bytes())))
}

/// Strictly parses `raw` and requires byte-for-byte equality with canonical JCS.
pub fn verify_canonical_jcs_bytes(raw: &[u8]) -> Result<(JsonValue, Digest), JcsError> {
    if raw.contains(&b'\r') {
        return Err(JcsError::new(K::InvalidJson, "CR (0x0D) is not permitted"));
    }
    let val = parse_jcs_value(raw)?;
    let canon = canonicalize_value(&val)?;
    if raw != canon.as_bytes() {
        return Err(JcsError::new(K::NotCanonical, "raw bytes differ from JCS"));
    }
    Ok((val, sha256::sha256(raw)))
}

fn write_val(val: &JsonValue, depth: usize, out: &mut String) -> Result<(), JcsError> {
    match val {
        JsonValue::Null => out.push_str("null"),
        JsonValue::Bool(b) => out.push_str(if *b { "true" } else { "false" }),
        JsonValue::String(s) => json::write_json_string(out, s),
        JsonValue::Number(raw) => {
            if raw == "-0" {
                return Err(JcsError::new(K::NegativeZero, "negative zero forbidden"));
            }
            if raw.contains(['.', 'e', 'E']) {
                return Err(JcsError::new(K::NonIntegerNumber, "non-integer number"));
            }
            if !json::is_nat_decimal(raw.strip_prefix('-').unwrap_or(raw)) {
                return Err(JcsError::new(K::InvalidJson, "malformed integer"));
            }
            let n: i64 = raw
                .parse()
                .map_err(|_| JcsError::new(K::IntegerOutOfRange, "out of range"))?;
            if !(JCS_MIN_SAFE_INT..=JCS_MAX_SAFE_INT).contains(&n) {
                return Err(JcsError::new(K::IntegerOutOfRange, "out of safe range"));
            }
            let _ = write!(out, "{n}");
        }
        JsonValue::Array(_) | JsonValue::Object(_) if depth >= MAX_JCS_NESTING_DEPTH => {
            return Err(JcsError::new(K::InvalidJson, "depth exceeded"));
        }
        JsonValue::Array(items) => {
            out.push('[');
            for (i, item) in items.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                write_val(item, depth + 1, out)?;
            }
            out.push(']');
        }
        JsonValue::Object(map) => {
            out.push('{');
            for (i, (key, v)) in map.iter().enumerate() {
                if !key.is_ascii() {
                    return Err(JcsError::new(K::NonAsciiKey, "non-ASCII object key"));
                }
                if i > 0 {
                    out.push(',');
                }
                json::write_json_string(out, key);
                out.push(':');
                write_val(v, depth + 1, out)?;
            }
            out.push('}');
        }
    }
    Ok(())
}
