//! Strict zero-dependency RFC 8259 JSON parser and string serializer.

use std::collections::BTreeMap;
use std::collections::btree_map::Entry;
use std::fmt::Write as _;

/// Parsed RFC 8259 JSON value preserving raw validated number lexemes.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum JsonValue {
    Null,
    Bool(bool),
    Number(String),
    String(String),
    Array(Vec<JsonValue>),
    Object(BTreeMap<String, JsonValue>),
}

define_unit_enum!(
    "Machine-readable reason a JSON input was rejected.",
    JsonErrorKind {
        MalformedJson => "malformed JSON",
        InvalidEscape => "invalid JSON string escape",
        LoneSurrogate => "unpaired UTF-16 surrogate",
        NestingTooDeep => "JSON nesting depth exceeded",
        TrailingContent => "trailing content after JSON value",
        DuplicateKey => "duplicate JSON object key",
    }
);

use JsonErrorKind as J;

define_error!(
    "Error returned when strict RFC 8259 JSON parsing fails.",
    JsonError,
    JsonErrorKind
);

/// Parses single-line JSON allowing only horizontal whitespace (`0x20`, `0x09`).
pub fn parse_json_line(input: &str, max_depth: usize) -> Result<JsonValue, JsonError> {
    parse_with_ws(input, max_depth, false)
}

/// Parses RFC 8259 JSON allowing standard JSON whitespace (`0x20`, `0x09`, `0x0A`, `0x0D`).
pub fn parse_json(input: &str, max_depth: usize) -> Result<JsonValue, JsonError> {
    parse_with_ws(input, max_depth, true)
}

/// Writes `s` as an RFC 8259 / RFC 8785 (JCS) JSON string literal.
pub(crate) fn write_json_string(out: &mut String, s: &str) {
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\u{0008}' => out.push_str("\\b"),
            '\u{000C}' => out.push_str("\\f"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => {
                let _ = write!(out, "\\u{:04x}", c as u32);
            }
            c => out.push(c),
        }
    }
    out.push('"');
}

/// Strict typed extractor over a JSON object map.
pub(crate) struct JsonObj(pub(crate) BTreeMap<String, JsonValue>);

macro_rules! json_getter {
    ($fn:ident, $var:ident, $ty:ty) => {
        pub(crate) fn $fn(&mut self, k: &str) -> Option<$ty> {
            match self.0.remove(k)? {
                JsonValue::$var(v) => Some(v),
                _ => None,
            }
        }
    };
}

impl JsonObj {
    pub(crate) fn exact(val: JsonValue, keys: &str) -> Option<Self> {
        let JsonValue::Object(map) = val else {
            return None;
        };
        let n = keys.split(' ').count();
        (map.len() == n && map.keys().all(|k| keys.split(' ').any(|r| r == k))).then_some(Self(map))
    }
    pub(crate) fn take(&mut self, k: &str) -> Option<JsonValue> {
        self.0.remove(k)
    }
    pub(crate) fn obj(&mut self, k: &str, keys: &str) -> Option<Self> {
        Self::exact(self.0.remove(k)?, keys)
    }
    pub(crate) fn u64(&mut self, k: &str) -> Option<u64> {
        parse_u64_value(self.0.remove(k)?)
    }
    json_getter!(str, String, String);
    json_getter!(bool, Bool, bool);
    json_getter!(arr, Array, Vec<JsonValue>);
}

pub(crate) fn is_nat_decimal(s: &str) -> bool {
    match s.as_bytes() {
        [b'0'] => true,
        [b'1'..=b'9', rest @ ..] => rest.iter().all(u8::is_ascii_digit),
        _ => false,
    }
}

pub(crate) fn parse_u64_value(val: JsonValue) -> Option<u64> {
    if let JsonValue::Number(raw) = val
        && is_nat_decimal(&raw)
    {
        raw.parse().ok()
    } else {
        None
    }
}

struct Parser<'a> {
    input: &'a str,
    bytes: &'a [u8],
    pos: usize,
    depth: usize,
    max_depth: usize,
    allow_nl: bool,
}

fn parse_with_ws(input: &str, max_depth: usize, allow_nl: bool) -> Result<JsonValue, JsonError> {
    let mut p = Parser {
        input,
        bytes: input.as_bytes(),
        pos: 0,
        depth: 0,
        max_depth,
        allow_nl,
    };
    p.skip_ws();
    let val = p.parse_value()?;
    p.skip_ws();
    if p.pos < p.bytes.len() {
        return Err(JsonError::new(J::TrailingContent, "trailing content"));
    }
    Ok(val)
}

impl Parser<'_> {
    fn peek(&self) -> Option<u8> {
        self.bytes.get(self.pos).copied()
    }
    fn err(&self, k: J, m: &str) -> JsonError {
        JsonError::new(k, format!("{m} at {}", self.pos))
    }
    fn skip_ws(&mut self) {
        while self.peek().is_some_and(|b| {
            matches!(b, b' ' | b'\t') || (self.allow_nl && matches!(b, b'\n' | b'\r'))
        }) {
            self.pos += 1;
        }
    }
    fn parse_list(
        &mut self,
        close: u8,
        mut item: impl FnMut(&mut Self) -> Result<(), JsonError>,
    ) -> Result<(), JsonError> {
        if self.depth >= self.max_depth {
            return Err(self.err(J::NestingTooDeep, "depth exceeded"));
        }
        self.depth += 1;
        self.pos += 1;
        self.skip_ws();
        if self.peek() != Some(close) {
            loop {
                item(self)?;
                self.skip_ws();
                match self.peek() {
                    Some(b',') => {
                        self.pos += 1;
                        self.skip_ws();
                    }
                    Some(b) if b == close => break,
                    _ => return Err(self.err(J::MalformedJson, "expected delimiter")),
                }
            }
        }
        self.pos += 1;
        self.depth -= 1;
        Ok(())
    }
    fn parse_value(&mut self) -> Result<JsonValue, JsonError> {
        let lit = |p: &mut Self, b: &[u8], v: JsonValue| {
            if p.bytes[p.pos..].starts_with(b) {
                p.pos += b.len();
                Ok(v)
            } else {
                Err(p.err(J::MalformedJson, "invalid literal"))
            }
        };
        match self.peek() {
            Some(b'{') => self.parse_object(),
            Some(b'[') => {
                let mut items = Vec::new();
                self.parse_list(b']', |p| {
                    items.push(p.parse_value()?);
                    Ok(())
                })?;
                Ok(JsonValue::Array(items))
            }
            Some(b'"') => self.parse_string().map(JsonValue::String),
            Some(b't') => lit(self, b"true", JsonValue::Bool(true)),
            Some(b'f') => lit(self, b"false", JsonValue::Bool(false)),
            Some(b'n') => lit(self, b"null", JsonValue::Null),
            Some(b'-' | b'0'..=b'9') => self.parse_number(),
            _ => Err(self.err(J::MalformedJson, "unexpected token")),
        }
    }
    fn eat_digits(&mut self) -> Result<(), JsonError> {
        let start = self.pos;
        while self.peek().is_some_and(|b| b.is_ascii_digit()) {
            self.pos += 1;
        }
        (self.pos > start)
            .then_some(())
            .ok_or_else(|| self.err(J::MalformedJson, "expected digit"))
    }
    fn parse_number(&mut self) -> Result<JsonValue, JsonError> {
        let start = self.pos;
        self.pos += usize::from(self.peek() == Some(b'-'));
        match self.peek() {
            Some(b'0') => {
                self.pos += 1;
                if self.peek().is_some_and(|b| b.is_ascii_digit()) {
                    return Err(self.err(J::MalformedJson, "leading zero"));
                }
            }
            Some(b'1'..=b'9') => self.eat_digits()?,
            _ => return Err(self.err(J::MalformedJson, "invalid number")),
        }
        if self.peek() == Some(b'.') {
            self.pos += 1;
            self.eat_digits()?;
        }
        if matches!(self.peek(), Some(b'e' | b'E')) {
            self.pos += 1;
            self.pos += usize::from(matches!(self.peek(), Some(b'+' | b'-')));
            self.eat_digits()?;
        }
        Ok(JsonValue::Number(self.input[start..self.pos].to_string()))
    }
    fn parse_object(&mut self) -> Result<JsonValue, JsonError> {
        let mut map = BTreeMap::new();
        self.parse_list(b'}', |p| {
            if p.peek() != Some(b'"') {
                return Err(p.err(J::MalformedJson, "expected key"));
            }
            let key = p.parse_string()?;
            p.skip_ws();
            if p.peek() != Some(b':') {
                return Err(p.err(J::MalformedJson, "expected ':'"));
            }
            p.pos += 1;
            p.skip_ws();
            let val = p.parse_value()?;
            match map.entry(key) {
                Entry::Occupied(_) => Err(p.err(J::DuplicateKey, "duplicate key")),
                Entry::Vacant(v) => {
                    v.insert(val);
                    Ok(())
                }
            }
        })?;
        Ok(JsonValue::Object(map))
    }
    fn parse_string(&mut self) -> Result<String, JsonError> {
        self.pos += 1;
        let (mut out, mut start) = (String::new(), self.pos);
        while let Some(b) = self.peek() {
            match b {
                b'"' => {
                    out.push_str(&self.input[start..self.pos]);
                    self.pos += 1;
                    return Ok(out);
                }
                b'\\' => {
                    out.push_str(&self.input[start..self.pos]);
                    self.pos += 1;
                    out.push(self.parse_escape()?);
                    start = self.pos;
                }
                0x00..=0x1F => return Err(self.err(J::MalformedJson, "unescaped control byte")),
                _ => self.pos += 1,
            }
        }
        Err(self.err(J::MalformedJson, "unterminated string"))
    }
    fn parse_escape(&mut self) -> Result<char, JsonError> {
        let esc = self
            .peek()
            .ok_or_else(|| self.err(J::MalformedJson, "eof"))?;
        self.pos += 1;
        let ch = match esc {
            b'"' => '"',
            b'\\' => '\\',
            b'/' => '/',
            b'b' => '\u{0008}',
            b'f' => '\u{000C}',
            b'n' => '\n',
            b'r' => '\r',
            b't' => '\t',
            b'u' => {
                let u = self.hex4()?;
                let code = match u {
                    0xD800..=0xDBFF => {
                        if !self.bytes[self.pos..].starts_with(b"\\u") {
                            return Err(self.err(J::LoneSurrogate, "unpaired high surrogate"));
                        }
                        self.pos += 2;
                        let lo = self.hex4()?;
                        if !(0xDC00..=0xDFFF).contains(&lo) {
                            return Err(self.err(J::LoneSurrogate, "non-low surrogate"));
                        }
                        0x10000 + ((u32::from(u) - 0xD800) << 10) + (u32::from(lo) - 0xDC00)
                    }
                    0xDC00..=0xDFFF => {
                        return Err(self.err(J::LoneSurrogate, "unpaired low surrogate"));
                    }
                    _ => u32::from(u),
                };
                return char::from_u32(code)
                    .ok_or_else(|| self.err(J::InvalidEscape, "bad unicode"));
            }
            _ => return Err(self.err(J::InvalidEscape, "invalid escape")),
        };
        Ok(ch)
    }
    fn hex4(&mut self) -> Result<u16, JsonError> {
        let s = self
            .input
            .get(self.pos..self.pos + 4)
            .filter(|s| s.bytes().all(|b| b.is_ascii_hexdigit()))
            .ok_or_else(|| self.err(J::InvalidEscape, "invalid \\u escape"))?;
        self.pos += 4;
        Ok(u16::from_str_radix(s, 16).expect("4 ASCII hex digits"))
    }
}
