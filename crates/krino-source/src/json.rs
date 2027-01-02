//! Bounded, zero-dependency strict JSON parser and serializer for untrusted
//! language-server and worker frames.
//!
//! Enforces frozen caps: `MAX_JSON_DEPTH = 64`, `MAX_JSON_STRING_BYTES = 1 MiB`,
//! `MAX_LSP_FRAME_BYTES = 16 MiB`, `MAX_JSON_NODES = 262_144`, and rejects
//! duplicate object keys.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::fmt;

/// Frozen upper bound on JSON array/object nesting depth (`64`).
pub const MAX_JSON_DEPTH: usize = 64;

/// Frozen upper bound on a single decoded JSON string in UTF-8 bytes (`1 MiB`).
pub const MAX_JSON_STRING_BYTES: usize = 1024 * 1024;

/// Frozen upper bound on a single LSP JSON-RPC message payload (`16 MiB`).
pub const MAX_LSP_FRAME_BYTES: usize = 16 * 1024 * 1024;

/// Implementation cap on total parsed JSON values per frame (`262_144`).
///
/// Prevents unbounded heap amplification from adversarial compact frames while
/// leaving headroom for large diagnostic and goal payloads (to be calibrated
/// against real goal snapshots when goal decoding is added). Measured peak
/// heap usage on 64-bit macOS aarch64 (excluding up to 16 MiB frame buffer and
/// string contents): `~12.0 MiB` for flat `[0,...]`, `~31.6 MiB` for 63-deep
/// nested arrays, `~83.1 MiB` for flat single-key objects `[{"a":0},...]`, and
/// `~155.9 MiB` for 63-deep single-key object chains (1.48 MiB payload).
pub const MAX_JSON_NODES: usize = 262_144;

const ERROR_PREVIEW_BYTES: usize = 64;

/// Debug-escapes and truncates untrusted text to at most `max_bytes` bytes
/// (plus `"..."` when truncated) for safe inclusion in error messages.
pub fn truncate_for_error_with_limit(raw: &str, max_bytes: usize) -> String {
    let mut out = String::with_capacity(raw.len().min(max_bytes + 3));
    for ch in raw.chars() {
        let mut piece = String::with_capacity(10);
        for ec in ch.escape_debug() {
            piece.push(ec);
        }
        if out.len() + piece.len() > max_bytes {
            out.push_str("...");
            return out;
        }
        out.push_str(&piece);
    }
    out
}

/// Debug-escapes and truncates untrusted text to a safe preview for errors.
pub fn truncate_for_error(raw: &str) -> String {
    truncate_for_error_with_limit(raw, ERROR_PREVIEW_BYTES)
}

/// Size, nesting, and node-count bounds enforced while parsing JSON payloads.
///
/// All fields are clamped to [`Self::DEFAULT`] ceilings at parse time so
/// callers cannot relax frozen untrusted-input bounds.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct JsonLimits {
    pub max_bytes: usize,
    pub max_depth: usize,
    pub max_string_bytes: usize,
    pub max_nodes: usize,
}

impl JsonLimits {
    pub const DEFAULT: Self = Self {
        max_bytes: MAX_LSP_FRAME_BYTES,
        max_depth: MAX_JSON_DEPTH,
        max_string_bytes: MAX_JSON_STRING_BYTES,
        max_nodes: MAX_JSON_NODES,
    };

    /// Clamps every limit to the frozen [`Self::DEFAULT`] upper bound.
    pub const fn clamped(self) -> Self {
        Self {
            max_bytes: if self.max_bytes < Self::DEFAULT.max_bytes {
                self.max_bytes
            } else {
                Self::DEFAULT.max_bytes
            },
            max_depth: if self.max_depth < Self::DEFAULT.max_depth {
                self.max_depth
            } else {
                Self::DEFAULT.max_depth
            },
            max_string_bytes: if self.max_string_bytes < Self::DEFAULT.max_string_bytes {
                self.max_string_bytes
            } else {
                Self::DEFAULT.max_string_bytes
            },
            max_nodes: if self.max_nodes < Self::DEFAULT.max_nodes {
                self.max_nodes
            } else {
                Self::DEFAULT.max_nodes
            },
        }
    }
}

/// Typed error returned by the bounded strict JSON parser.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum JsonError {
    ExceedsMaxBytes { len: usize, max_bytes: usize },
    DepthExceeded { max_depth: usize },
    TooManyNodes { max_nodes: usize },
    StringTooLong { len: usize, max_string_bytes: usize },
    DuplicateKey { key: String },
    InvalidUtf8 { valid_up_to: usize },
    Syntax { offset: usize, message: String },
}

impl fmt::Display for JsonError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::ExceedsMaxBytes { len, max_bytes } => {
                write!(f, "JSON payload length {len} exceeds limit {max_bytes}")
            }
            Self::DepthExceeded { max_depth } => {
                write!(f, "JSON nesting depth exceeds limit {max_depth}")
            }
            Self::TooManyNodes { max_nodes } => {
                write!(f, "JSON node count exceeds limit {max_nodes}")
            }
            Self::StringTooLong {
                len,
                max_string_bytes,
            } => {
                write!(
                    f,
                    "JSON string length {len} exceeds limit {max_string_bytes}"
                )
            }
            Self::DuplicateKey { key } => write!(f, "duplicate JSON object key '{key}'"),
            Self::InvalidUtf8 { valid_up_to } => {
                write!(f, "invalid UTF-8 in JSON at byte {valid_up_to}")
            }
            Self::Syntax { offset, message } => {
                write!(f, "JSON syntax error at byte {offset}: {message}")
            }
        }
    }
}

impl std::error::Error for JsonError {}

/// Strict JSON numeric value preserving signed/unsigned integers and finite floats.
#[derive(Clone, Copy, Debug)]
pub enum JsonNumber {
    Int(i64),
    Uint(u64),
    Float(f64),
}

impl PartialEq for JsonNumber {
    fn eq(&self, other: &Self) -> bool {
        match (*self, *other) {
            (Self::Int(a), Self::Int(b)) => a == b,
            (Self::Uint(a), Self::Uint(b)) => a == b,
            (Self::Int(a), Self::Uint(b)) | (Self::Uint(b), Self::Int(a)) => {
                a >= 0 && (a as u64) == b
            }
            (Self::Float(a), Self::Float(b)) => a == b,
            _ => false,
        }
    }
}

impl JsonNumber {
    pub fn as_i64(&self) -> Option<i64> {
        match *self {
            Self::Int(v) => Some(v),
            Self::Uint(v) => i64::try_from(v).ok(),
            Self::Float(_) => None,
        }
    }

    pub fn as_u64(&self) -> Option<u64> {
        match *self {
            Self::Uint(v) => Some(v),
            Self::Int(v) => u64::try_from(v).ok(),
            Self::Float(_) => None,
        }
    }
}

/// Owned JSON value parsed under [`JsonLimits`].
#[derive(Clone, Debug, PartialEq)]
pub enum JsonValue {
    Null,
    Bool(bool),
    Number(JsonNumber),
    String(String),
    Array(Vec<JsonValue>),
    Object(BTreeMap<String, JsonValue>),
}

impl JsonValue {
    pub const fn int(v: i64) -> Self {
        if v >= 0 {
            Self::Number(JsonNumber::Uint(v as u64))
        } else {
            Self::Number(JsonNumber::Int(v))
        }
    }
    pub const fn uint(v: u64) -> Self {
        Self::Number(JsonNumber::Uint(v))
    }

    pub fn as_bool(&self) -> Option<bool> {
        match self {
            Self::Bool(b) => Some(*b),
            _ => None,
        }
    }

    pub fn as_i64(&self) -> Option<i64> {
        match self {
            Self::Number(n) => n.as_i64(),
            _ => None,
        }
    }

    pub fn as_u64(&self) -> Option<u64> {
        match self {
            Self::Number(n) => n.as_u64(),
            _ => None,
        }
    }

    pub fn as_str(&self) -> Option<&str> {
        match self {
            Self::String(s) => Some(s),
            _ => None,
        }
    }

    pub fn as_array(&self) -> Option<&[Self]> {
        match self {
            Self::Array(a) => Some(a),
            _ => None,
        }
    }

    pub fn as_object(&self) -> Option<&BTreeMap<String, Self>> {
        match self {
            Self::Object(o) => Some(o),
            _ => None,
        }
    }

    pub fn get(&self, key: &str) -> Option<&Self> {
        self.as_object().and_then(|o| o.get(key))
    }

    /// Serializes this value into compact RFC 8259 JSON without a trailing newline.
    pub fn to_json_string(&self) -> String {
        let mut out = String::new();
        self.write_json(&mut out);
        out
    }

    fn write_json(&self, out: &mut String) {
        match self {
            Self::Null => out.push_str("null"),
            Self::Bool(b) => out.push_str(if *b { "true" } else { "false" }),
            Self::Number(JsonNumber::Int(n)) => out.push_str(&n.to_string()),
            Self::Number(JsonNumber::Uint(n)) => out.push_str(&n.to_string()),
            Self::Number(JsonNumber::Float(n)) => {
                if n.is_finite() {
                    out.push_str(&n.to_string());
                } else {
                    out.push_str("null");
                }
            }
            Self::String(s) => write_escaped_string(s, out),
            Self::Array(items) => {
                out.push('[');
                for (i, v) in items.iter().enumerate() {
                    if i > 0 {
                        out.push(',');
                    }
                    v.write_json(out);
                }
                out.push(']');
            }
            Self::Object(map) => {
                out.push('{');
                for (i, (k, v)) in map.iter().enumerate() {
                    if i > 0 {
                        out.push(',');
                    }
                    write_escaped_string(k, out);
                    out.push(':');
                    v.write_json(out);
                }
                out.push('}');
            }
        }
    }
}

fn write_escaped_string(s: &str, out: &mut String) {
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\x08' => out.push_str("\\b"),
            '\x0c' => out.push_str("\\f"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => out.push_str(&format!("\\u{:04x}", c as u32)),
            c => out.push(c),
        }
    }
    out.push('"');
}

pub fn parse_json_bytes(bytes: &[u8]) -> Result<JsonValue, JsonError> {
    parse_json_bytes_with_limits(bytes, JsonLimits::DEFAULT)
}

pub fn parse_json_bytes_with_limits(
    bytes: &[u8],
    limits: JsonLimits,
) -> Result<JsonValue, JsonError> {
    let limits = limits.clamped();
    if bytes.len() > limits.max_bytes {
        return Err(JsonError::ExceedsMaxBytes {
            len: bytes.len(),
            max_bytes: limits.max_bytes,
        });
    }
    let src = std::str::from_utf8(bytes).map_err(|e| JsonError::InvalidUtf8 {
        valid_up_to: e.valid_up_to(),
    })?;
    let mut p = Parser {
        src,
        bytes: src.as_bytes(),
        pos: 0,
        nodes: 0,
        limits,
    };
    p.skip_ws();
    let val = p.parse_value(0)?;
    p.skip_ws();
    if p.pos != p.bytes.len() {
        return Err(p.err("trailing tokens after JSON value"));
    }
    Ok(val)
}

struct Parser<'a> {
    src: &'a str,
    bytes: &'a [u8],
    pos: usize,
    nodes: usize,
    limits: JsonLimits,
}

impl<'a> Parser<'a> {
    fn err(&self, msg: impl Into<String>) -> JsonError {
        JsonError::Syntax {
            offset: self.pos,
            message: msg.into(),
        }
    }
    fn peek(&self) -> Option<u8> {
        self.bytes.get(self.pos).copied()
    }
    fn skip_ws(&mut self) {
        while matches!(self.peek(), Some(b' ' | b'\t' | b'\r' | b'\n')) {
            self.pos += 1;
        }
    }
    fn expect_lit(&mut self, lit: &[u8]) -> Result<(), JsonError> {
        if self.bytes[self.pos..].starts_with(lit) {
            self.pos += lit.len();
            Ok(())
        } else {
            Err(self.err("invalid JSON literal"))
        }
    }

    fn parse_value(&mut self, depth: usize) -> Result<JsonValue, JsonError> {
        self.skip_ws();
        self.nodes = self.nodes.saturating_add(1);
        if self.nodes > self.limits.max_nodes {
            return Err(JsonError::TooManyNodes {
                max_nodes: self.limits.max_nodes,
            });
        }
        match self
            .peek()
            .ok_or_else(|| self.err("unexpected end of JSON"))?
        {
            b'n' => {
                self.expect_lit(b"null")?;
                Ok(JsonValue::Null)
            }
            b't' => {
                self.expect_lit(b"true")?;
                Ok(JsonValue::Bool(true))
            }
            b'f' => {
                self.expect_lit(b"false")?;
                Ok(JsonValue::Bool(false))
            }
            b'"' => self.parse_string().map(JsonValue::String),
            b'[' => self.parse_array(depth),
            b'{' => self.parse_object(depth),
            b'-' | b'0'..=b'9' => self.parse_number().map(JsonValue::Number),
            b => Err(self.err(format!("unexpected byte 0x{b:02x}"))),
        }
    }

    fn parse_array(&mut self, depth: usize) -> Result<JsonValue, JsonError> {
        let next = depth + 1;
        if next > self.limits.max_depth {
            return Err(JsonError::DepthExceeded {
                max_depth: self.limits.max_depth,
            });
        }
        self.pos += 1;
        self.skip_ws();
        let mut items = Vec::new();
        if self.peek() == Some(b']') {
            self.pos += 1;
            return Ok(JsonValue::Array(items));
        }
        loop {
            items.push(self.parse_value(next)?);
            self.skip_ws();
            match self.peek() {
                Some(b',') => self.pos += 1,
                Some(b']') => {
                    self.pos += 1;
                    return Ok(JsonValue::Array(items));
                }
                _ => return Err(self.err("expected ',' or ']' in array")),
            }
        }
    }

    fn parse_object(&mut self, depth: usize) -> Result<JsonValue, JsonError> {
        let next = depth + 1;
        if next > self.limits.max_depth {
            return Err(JsonError::DepthExceeded {
                max_depth: self.limits.max_depth,
            });
        }
        self.pos += 1;
        self.skip_ws();
        let mut map = BTreeMap::new();
        if self.peek() == Some(b'}') {
            self.pos += 1;
            return Ok(JsonValue::Object(map));
        }
        loop {
            self.skip_ws();
            if self.peek() != Some(b'"') {
                return Err(self.err("expected string key in object"));
            }
            let key = self.parse_string()?;
            self.skip_ws();
            if self.peek() != Some(b':') {
                return Err(self.err("expected ':' after object key"));
            }
            self.pos += 1;
            let val = self.parse_value(next)?;
            if map.insert(key.clone(), val).is_some() {
                return Err(JsonError::DuplicateKey {
                    key: truncate_for_error(&key),
                });
            }
            self.skip_ws();
            match self.peek() {
                Some(b',') => self.pos += 1,
                Some(b'}') => {
                    self.pos += 1;
                    return Ok(JsonValue::Object(map));
                }
                _ => return Err(self.err("expected ',' or '}' in object")),
            }
        }
    }

    fn push_bounded(&self, out: &mut String, s: &str) -> Result<(), JsonError> {
        let len = out.len().saturating_add(s.len());
        if len > self.limits.max_string_bytes {
            return Err(JsonError::StringTooLong {
                len,
                max_string_bytes: self.limits.max_string_bytes,
            });
        }
        out.push_str(s);
        Ok(())
    }

    fn parse_string(&mut self) -> Result<String, JsonError> {
        self.pos += 1;
        let mut out = String::new();
        while self.pos < self.bytes.len() {
            match self.bytes[self.pos] {
                b'"' => {
                    self.pos += 1;
                    return Ok(out);
                }
                b'\\' => {
                    self.pos += 1;
                    let esc = self.peek().ok_or_else(|| self.err("unterminated escape"))?;
                    self.pos += 1;
                    let ch = match esc {
                        b'"' => '"',
                        b'\\' => '\\',
                        b'/' => '/',
                        b'b' => '\x08',
                        b'f' => '\x0c',
                        b'n' => '\n',
                        b'r' => '\r',
                        b't' => '\t',
                        b'u' => self.parse_unicode_escape()?,
                        _ => return Err(self.err("invalid string escape")),
                    };
                    let mut buf = [0u8; 4];
                    self.push_bounded(&mut out, ch.encode_utf8(&mut buf))?;
                }
                0x00..=0x1F => return Err(self.err("unescaped control character in string")),
                _ => {
                    let start = self.pos;
                    while self.pos < self.bytes.len()
                        && !matches!(self.bytes[self.pos], b'"' | b'\\' | 0x00..=0x1F)
                    {
                        self.pos += 1;
                    }
                    self.push_bounded(&mut out, &self.src[start..self.pos])?;
                }
            }
        }
        Err(self.err("unterminated JSON string"))
    }

    fn parse_unicode_escape(&mut self) -> Result<char, JsonError> {
        let code = self.parse_hex4()?;
        if (0xD800..=0xDBFF).contains(&code) {
            if !self.bytes[self.pos..].starts_with(b"\\u") {
                return Err(self.err("unpaired high surrogate"));
            }
            self.pos += 2;
            let low = self.parse_hex4()?;
            if !(0xDC00..=0xDFFF).contains(&low) {
                return Err(self.err("invalid low surrogate"));
            }
            let scalar = 0x10000 + (((u32::from(code) - 0xD800) << 10) | (u32::from(low) - 0xDC00));
            char::from_u32(scalar).ok_or_else(|| self.err("invalid surrogate scalar"))
        } else if (0xDC00..=0xDFFF).contains(&code) {
            Err(self.err("unpaired low surrogate"))
        } else {
            char::from_u32(u32::from(code)).ok_or_else(|| self.err("invalid unicode scalar"))
        }
    }

    /// Decodes 4 ASCII hex digits directly from `self.bytes` without slicing
    /// `self.src` across arbitrary byte offsets (safe on multi-byte UTF-8 input).
    fn parse_hex4(&mut self) -> Result<u16, JsonError> {
        let Some(slice) = self.bytes.get(self.pos..self.pos + 4) else {
            return Err(self.err("incomplete \\uXXXX escape"));
        };
        let mut acc: u16 = 0;
        for &b in slice {
            let nibble = match b {
                b'0'..=b'9' => u16::from(b - b'0'),
                b'a'..=b'f' => u16::from(b - b'a' + 10),
                b'A'..=b'F' => u16::from(b - b'A' + 10),
                _ => return Err(self.err("non-hex digit in \\uXXXX escape")),
            };
            acc = (acc << 4) | nibble;
        }
        self.pos += 4;
        Ok(acc)
    }

    fn parse_number(&mut self) -> Result<JsonNumber, JsonError> {
        let start = self.pos;
        let neg = if self.peek() == Some(b'-') {
            self.pos += 1;
            true
        } else {
            false
        };
        match self.peek() {
            Some(b'0') => {
                self.pos += 1;
                if matches!(self.peek(), Some(b'0'..=b'9')) {
                    return Err(self.err("leading zero in JSON number"));
                }
            }
            Some(b'1'..=b'9') => {
                while matches!(self.peek(), Some(b'0'..=b'9')) {
                    self.pos += 1;
                }
            }
            _ => return Err(self.err("invalid JSON number")),
        }
        let mut is_float = false;
        if self.peek() == Some(b'.') {
            is_float = true;
            self.pos += 1;
            if !matches!(self.peek(), Some(b'0'..=b'9')) {
                return Err(self.err("expected digit after decimal point"));
            }
            while matches!(self.peek(), Some(b'0'..=b'9')) {
                self.pos += 1;
            }
        }
        if matches!(self.peek(), Some(b'e' | b'E')) {
            is_float = true;
            self.pos += 1;
            if matches!(self.peek(), Some(b'+' | b'-')) {
                self.pos += 1;
            }
            if !matches!(self.peek(), Some(b'0'..=b'9')) {
                return Err(self.err("expected digit in exponent"));
            }
            while matches!(self.peek(), Some(b'0'..=b'9')) {
                self.pos += 1;
            }
        }
        let slice = &self.src[start..self.pos];
        if !is_float {
            if neg {
                if let Ok(v) = slice.parse::<i64>() {
                    return Ok(JsonNumber::Int(v));
                }
            } else if let Ok(v) = slice.parse::<u64>() {
                return Ok(JsonNumber::Uint(v));
            }
        }
        let f = slice
            .parse::<f64>()
            .map_err(|_| self.err("out-of-range JSON number"))?;
        if !f.is_finite() {
            return Err(self.err("non-finite JSON number"));
        }
        Ok(JsonNumber::Float(f))
    }
}
