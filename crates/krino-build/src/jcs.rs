//! RFC 8785 (JCS) canonical JSON serialization, strict JCS parsing, and
//! lenient JSON parsing for external tool diagnostics (`lean --json`).

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::error::Error;
use std::fmt::{self, Write as _};

use crate::sha256::sha256_hex;

pub const MAX_SAFE_INT: i64 = (1_i64 << 53) - 1;
pub const MIN_SAFE_INT: i64 = -MAX_SAFE_INT;
const MAX_JSON_DEPTH: usize = 128;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum JsonValue {
    Null,
    Bool(bool),
    Int(i64),
    String(String),
    Array(Vec<JsonValue>),
    Object(BTreeMap<String, JsonValue>),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LenientJson {
    Null,
    Bool(bool),
    Number(String),
    String(String),
    Array(Vec<LenientJson>),
    Object(BTreeMap<String, LenientJson>),
}

macro_rules! lget {
    ($name:ident, $pat:pat => $ret:ty : $body:expr) => {
        pub fn $name(&self) -> Option<$ret> {
            match self {
                $pat => $body,
                _ => None,
            }
        }
    };
}

impl LenientJson {
    lget!(as_array, Self::Array(v) => &[LenientJson] : Some(v.as_slice()));
    lget!(as_str, Self::String(v) => &str : Some(v.as_str()));
    lget!(as_bool, Self::Bool(v) => bool : Some(*v));
    lget!(as_u64, Self::Number(v) => u64 : v.parse().ok());
    pub fn get(&self, key: &str) -> Option<&LenientJson> {
        match self {
            Self::Object(m) => m.get(key),
            _ => None,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum JcsError {
    NonAsciiKey(String),
    NonIntegerNumber,
    IntegerOutOfSafeRange,
    DuplicateKey(String),
    InvalidJson(String),
}

impl fmt::Display for JcsError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::NonAsciiKey(k) => write!(f, "non-ascii key {k:?}"),
            Self::NonIntegerNumber => f.write_str("non-integer JSON number"),
            Self::IntegerOutOfSafeRange => f.write_str("integer outside safe range"),
            Self::DuplicateKey(k) => write!(f, "duplicate key {k:?}"),
            Self::InvalidJson(msg) => write!(f, "invalid JSON: {msg}"),
        }
    }
}

impl Error for JcsError {}

pub fn canonicalize_jcs(value: &JsonValue) -> Result<Vec<u8>, JcsError> {
    let mut out = String::new();
    write_canonical(value, &mut out)?;
    Ok(out.into_bytes())
}

pub fn jcs_sha256_hex(value: &JsonValue) -> Result<String, JcsError> {
    Ok(sha256_hex(&canonicalize_jcs(value)?))
}

fn write_canonical(value: &JsonValue, out: &mut String) -> Result<(), JcsError> {
    use JsonValue as J;
    match value {
        J::Null => out.push_str("null"),
        J::Bool(b) => out.push_str(if *b { "true" } else { "false" }),
        J::Int(n) if (MIN_SAFE_INT..=MAX_SAFE_INT).contains(n) => {
            let _ = write!(out, "{n}");
        }
        J::Int(_) => return Err(JcsError::IntegerOutOfSafeRange),
        J::String(s) => write_str(s, out),
        J::Array(xs) => {
            out.push('[');
            for (i, x) in xs.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                write_canonical(x, out)?;
            }
            out.push(']');
        }
        J::Object(m) => {
            out.push('{');
            for (i, (k, v)) in m.iter().enumerate() {
                if !k.is_ascii() {
                    return Err(JcsError::NonAsciiKey(k.clone()));
                }
                if i > 0 {
                    out.push(',');
                }
                write_str(k, out);
                out.push(':');
                write_canonical(v, out)?;
            }
            out.push('}');
        }
    }
    Ok(())
}

fn write_str(text: &str, out: &mut String) {
    const ESC: [&str; 7] = ["\\\"", "\\\\", "\\b", "\\f", "\\n", "\\r", "\\t"];
    out.push('"');
    for ch in text.chars() {
        if let Some(i) = "\"\\\x08\x0c\n\r\t".find(ch) {
            out.push_str(ESC[i]);
        } else if (ch as u32) < 0x20 {
            let _ = write!(out, "\\u{:04x}", ch as u32);
        } else {
            out.push(ch);
        }
    }
    out.push('"');
}

pub fn parse_strict_jcs_json(input: &str) -> Result<JsonValue, JcsError> {
    parse_root(input, true).and_then(to_strict)
}

pub fn parse_json_lenient(input: &str) -> Result<LenientJson, JcsError> {
    parse_root(input, false)
}

/// Parses JSON into [`LenientJson`] while rejecting duplicate object keys.
pub fn parse_json_lenient_unique_keys(input: &str) -> Result<LenientJson, JcsError> {
    parse_root(input, true)
}

fn to_strict(val: LenientJson) -> Result<JsonValue, JcsError> {
    use {JsonValue as J, LenientJson as L};
    let safe = i128::from(MIN_SAFE_INT)..=i128::from(MAX_SAFE_INT);
    match val {
        L::Null => Ok(J::Null),
        L::Bool(b) => Ok(J::Bool(b)),
        L::String(s) => Ok(J::String(s)),
        L::Number(r) if r.contains(['.', 'e', 'E']) => Err(JcsError::NonIntegerNumber),
        L::Number(r) => r
            .parse::<i128>()
            .ok()
            .filter(|n| safe.contains(n))
            .map(|n| J::Int(n as i64))
            .ok_or(JcsError::IntegerOutOfSafeRange),
        L::Array(xs) => Ok(J::Array(
            xs.into_iter().map(to_strict).collect::<Result<_, _>>()?,
        )),
        L::Object(m) => {
            let mut out = BTreeMap::new();
            for (k, v) in m {
                if !k.is_ascii() {
                    return Err(JcsError::NonAsciiKey(k));
                }
                out.insert(k, to_strict(v)?);
            }
            Ok(J::Object(out))
        }
    }
}

fn parse_root(s: &str, strict: bool) -> Result<LenientJson, JcsError> {
    let mut p = Parser { s, pos: 0, strict };
    let val = p.val(0)?;
    p.ws();
    (p.pos == p.s.len())
        .then_some(val)
        .ok_or_else(|| p.err("trailing"))
}

struct Parser<'a> {
    s: &'a str,
    pos: usize,
    strict: bool,
}

impl Parser<'_> {
    fn err(&self, m: &str) -> JcsError {
        JcsError::InvalidJson(format!("{m} at {}", self.pos))
    }
    fn peek(&self) -> Option<u8> {
        self.s.as_bytes().get(self.pos).copied()
    }
    fn ws(&mut self) {
        while matches!(self.peek(), Some(b' ' | b'\t' | b'\n' | b'\r')) {
            self.pos += 1;
        }
    }
    fn eat(&mut self, lit: &[u8]) -> Result<(), JcsError> {
        if self.s.as_bytes().get(self.pos..self.pos + lit.len()) != Some(lit) {
            return Err(self.err("token"));
        }
        self.pos += lit.len();
        Ok(())
    }
    fn digits(&mut self, req: bool) -> Result<(), JcsError> {
        let start = self.pos;
        while self.peek().is_some_and(|b| b.is_ascii_digit()) {
            self.pos += 1;
        }
        if req && self.pos == start {
            return Err(self.err("digit"));
        }
        Ok(())
    }
    fn val(&mut self, d: usize) -> Result<LenientJson, JcsError> {
        use LenientJson as L;
        if d > MAX_JSON_DEPTH {
            return Err(self.err("depth"));
        }
        self.ws();
        match self.peek() {
            Some(b'n') => self.eat(b"null").map(|()| L::Null),
            Some(b't') => self.eat(b"true").map(|()| L::Bool(true)),
            Some(b'f') => self.eat(b"false").map(|()| L::Bool(false)),
            Some(b'"') => self.str_lit().map(L::String),
            Some(b'[') => self.coll(d, b']', false),
            Some(b'{') => self.coll(d, b'}', true),
            Some(b'-' | b'0'..=b'9') => self.num().map(L::Number),
            _ => Err(self.err("token")),
        }
    }
    fn coll(&mut self, d: usize, close: u8, obj: bool) -> Result<LenientJson, JcsError> {
        use LenientJson as L;
        self.pos += 1;
        let (mut arr, mut map, mut first) = (Vec::new(), BTreeMap::new(), true);
        loop {
            self.ws();
            if self.peek() == Some(close) {
                self.pos += 1;
                return Ok(if obj { L::Object(map) } else { L::Array(arr) });
            }
            if !first {
                self.eat(b",")?;
                self.ws();
            }
            first = false;
            if obj {
                if self.peek() != Some(b'"') {
                    return Err(self.err("key"));
                }
                let k = self.str_lit()?;
                self.ws();
                self.eat(b":")?;
                let v = self.val(d + 1)?;
                if map.insert(k.clone(), v).is_some() && self.strict {
                    return Err(JcsError::DuplicateKey(k));
                }
            } else {
                arr.push(self.val(d + 1)?);
            }
        }
    }
    fn num(&mut self) -> Result<String, JcsError> {
        let start = self.pos;
        self.pos += usize::from(self.peek() == Some(b'-'));
        match self.peek() {
            Some(b'0') => self.pos += 1,
            Some(b'1'..=b'9') => self.digits(false)?,
            _ => return Err(self.err("number")),
        }
        if self.peek() == Some(b'.') {
            self.pos += 1;
            self.digits(true)?;
        }
        if matches!(self.peek(), Some(b'e' | b'E')) {
            self.pos += 1;
            self.pos += usize::from(matches!(self.peek(), Some(b'+' | b'-')));
            self.digits(true)?;
        }
        Ok(self.s[start..self.pos].to_owned())
    }
    fn str_lit(&mut self) -> Result<String, JcsError> {
        self.pos += 1;
        let mut out = String::new();
        while let Some(b) = self.peek() {
            match b {
                b'"' => {
                    self.pos += 1;
                    return Ok(out);
                }
                b'\\' => {
                    self.pos += 1;
                    let e = self.peek().ok_or_else(|| self.err("escape"))?;
                    self.pos += 1;
                    if e == b'u' {
                        out.push(self.uesc()?);
                    } else if let Some(i) = b"\"\\/bfnrt".iter().position(|&k| k == e) {
                        out.push(b"\"\\/\x08\x0c\n\r\t"[i] as char);
                    } else {
                        return Err(self.err("escape"));
                    }
                }
                0x00..=0x1F => return Err(self.err("control")),
                _ => {
                    let ch = self.s[self.pos..].chars().next().expect("utf8");
                    out.push(ch);
                    self.pos += ch.len_utf8();
                }
            }
        }
        Err(self.err("unterminated"))
    }
    fn hex4(&mut self) -> Result<u16, JcsError> {
        let bytes = self
            .s
            .as_bytes()
            .get(self.pos..self.pos + 4)
            .ok_or_else(|| self.err("short \\u"))?;
        let mut val = 0u16;
        for &b in bytes {
            let d = match b {
                b'0'..=b'9' => b - b'0',
                b'a'..=b'f' => b - b'a' + 10,
                b'A'..=b'F' => b - b'A' + 10,
                _ => return Err(self.err("hex")),
            };
            val = (val << 4) | u16::from(d);
        }
        self.pos += 4;
        Ok(val)
    }
    fn uesc(&mut self) -> Result<char, JcsError> {
        let u = self.hex4()?;
        let ch = if (0xD800..=0xDBFF).contains(&u) {
            self.eat(b"\\u")?;
            char::decode_utf16([u, self.hex4()?])
                .next()
                .and_then(Result::ok)
        } else {
            char::from_u32(u32::from(u))
        };
        ch.ok_or_else(|| self.err("surrogate"))
    }
}
