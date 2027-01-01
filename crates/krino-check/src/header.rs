//! Strict first-line export header parser and whitelist verifier.
//!
//! Export files begin with a single newline-terminated UTF-8 JSON object line:
//!
//! ```json
//! {"meta":{"exporter":{"name":"lean4export","version":"..."},"format":{"version":"..."},"lean":{"version":"...","githash":"..."}}}
//! ```
//!
//! Neither proof checker validates this header line on its own. This module
//! reads at most [`MAX_HEADER_LINE_BYTES`] bytes up to the first `\n` (leaving
//! any buffered reader positioned at the first byte of line 2), parses the line
//! with a strict zero-dependency RFC 8259 JSON parser, rejects duplicate,
//! missing, or unknown keys and wrong types, and verifies exact byte-for-byte
//! equality against [`crate::whitelist`].

use std::collections::BTreeMap;
use std::collections::btree_map::Entry;
use std::error::Error;
use std::fmt;
use std::io::{self, BufRead};

use crate::whitelist::{ExportHeader, HeaderField};

/// Maximum permitted byte length of the first header line, including its
/// terminating `\n`.
pub const MAX_HEADER_LINE_BYTES: usize = 4096;

/// Maximum permitted JSON container nesting depth while parsing the header.
pub const MAX_HEADER_NESTING_DEPTH: usize = 8;

macro_rules! define_header_error_kinds {
    (
        unit: [ $( $variant:ident => ($label:literal, $is_parse:literal), )+ ],
        fields: [ $( $field:ident, )+ ],
    ) => {
        /// Machine-readable reason an export header was rejected.
        #[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
        pub enum HeaderErrorKind {
            $( $variant, )+
            WhitelistMismatch(HeaderField),
        }

        impl fmt::Display for HeaderErrorKind {
            fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                match self {
                    $( HeaderErrorKind::$variant => f.write_str($label), )+
                    HeaderErrorKind::WhitelistMismatch(field) => {
                        write!(f, "whitelist mismatch for {field}")
                    }
                }
            }
        }

        impl HeaderErrorKind {
            /// Returns `true` for parse, schema, and whitelist rejections produced
            /// from in-memory bytes (every rejection kind except
            /// [`HeaderErrorKind::IoError`]).
            pub const fn is_parse_rejection(self) -> bool {
                match self {
                    $( HeaderErrorKind::$variant => $is_parse, )+
                    HeaderErrorKind::WhitelistMismatch(
                        $( HeaderField::$field )|+,
                    ) => true,
                }
            }
        }

        /// Every header rejection kind, including I/O failures.
        pub const ALL_REJECTION_KINDS: &[HeaderErrorKind] = &[
            $( HeaderErrorKind::$variant, )+
            $( HeaderErrorKind::WhitelistMismatch(HeaderField::$field), )+
        ];
    };
}

define_header_error_kinds! {
    unit: [
        IoError => ("io error", false),
        EmptyInput => ("empty input", true),
        LineTooLong => ("header line too long", true),
        MissingNewline => ("missing trailing newline", true),
        CarriageReturn => ("carriage return in header line", true),
        InvalidUtf8 => ("invalid UTF-8", true),
        EmptyLine => ("empty header line", true),
        MalformedJson => ("malformed JSON", true),
        InvalidEscape => ("invalid JSON string escape", true),
        LoneSurrogate => ("unpaired UTF-16 surrogate", true),
        NestingTooDeep => ("JSON nesting depth exceeded", true),
        TrailingContent => ("trailing content after JSON object", true),
        NotAnObject => ("expected JSON object", true),
        DuplicateKey => ("duplicate JSON object key", true),
        UnknownKey => ("unknown JSON object key", true),
        MissingKey => ("missing required JSON object key", true),
        InvalidFieldType => ("expected JSON string field", true),
    ],
    fields: [
        ExporterName,
        ExporterVersion,
        FormatVersion,
        LeanVersion,
        LeanGithash,
    ],
}

/// Error returned when reading, parsing, or verifying an export header fails.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HeaderError {
    kind: HeaderErrorKind,
    message: String,
}

impl HeaderError {
    fn new(kind: HeaderErrorKind, message: impl Into<String>) -> Self {
        Self {
            kind,
            message: message.into(),
        }
    }

    /// Returns the structured rejection kind.
    pub fn kind(&self) -> HeaderErrorKind {
        self.kind
    }

    /// Returns the human-readable diagnostic detail.
    pub fn message(&self) -> &str {
        &self.message
    }
}

impl fmt::Display for HeaderError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.kind, self.message)
    }
}

impl Error for HeaderError {}

/// Reads the first line from `reader` into a fixed-capacity
/// [`MAX_HEADER_LINE_BYTES`]-byte buffer (which never reallocates), parses it
/// strictly, and verifies all five fields against the compiled whitelist.
///
/// On success, `reader` is positioned at byte 0 of the second line.
pub fn read_and_verify_header<R: BufRead>(reader: &mut R) -> Result<ExportHeader, HeaderError> {
    let line = read_bounded_first_line(reader)?;
    verify_raw_header_line(&line)
}

/// Parses and verifies the first line of `bytes` against the compiled
/// whitelist.
///
/// `bytes` must begin with a newline-terminated header line of at most
/// [`MAX_HEADER_LINE_BYTES`] bytes (including `\n`). Any bytes after the first
/// `\n` are ignored.
pub fn parse_and_verify_header_line(mut bytes: &[u8]) -> Result<ExportHeader, HeaderError> {
    read_and_verify_header(&mut bytes)
}

/// Reads at most [`MAX_HEADER_LINE_BYTES`] bytes up to and including the first
/// `b'\n'` into a line buffer with fixed capacity [`MAX_HEADER_LINE_BYTES`]
/// that never reallocates.
fn read_bounded_first_line<R: BufRead>(reader: &mut R) -> Result<Vec<u8>, HeaderError> {
    let io_err = |err| {
        HeaderError::new(
            HeaderErrorKind::IoError,
            format!("failed to read export header: {err}"),
        )
    };
    let missing_nl = || {
        HeaderError::new(
            HeaderErrorKind::MissingNewline,
            "export header reached EOF without a trailing newline",
        )
    };
    let too_long = || {
        HeaderError::new(
            HeaderErrorKind::LineTooLong,
            format!("export header line exceeds {MAX_HEADER_LINE_BYTES} bytes"),
        )
    };
    let mut line = Vec::with_capacity(MAX_HEADER_LINE_BYTES);
    loop {
        let available = match reader.fill_buf() {
            Ok(buf) => buf,
            Err(err) if err.kind() == io::ErrorKind::Interrupted => continue,
            Err(err) => return Err(io_err(err)),
        };
        if available.is_empty() {
            return Err(if line.is_empty() {
                HeaderError::new(HeaderErrorKind::EmptyInput, "export input is empty")
            } else {
                missing_nl()
            });
        }

        let remaining = MAX_HEADER_LINE_BYTES - line.len();
        let inspect_len = available.len().min(remaining);
        if let Some(pos) = available[..inspect_len].iter().position(|&b| b == b'\n') {
            let take = pos + 1;
            line.extend_from_slice(&available[..take]);
            reader.consume(take);
            return Ok(line);
        }
        if available.len() > remaining {
            return Err(too_long());
        }

        line.extend_from_slice(available);
        let taken = available.len();
        reader.consume(taken);
        if line.len() == MAX_HEADER_LINE_BYTES {
            loop {
                match reader.fill_buf() {
                    Ok([]) => return Err(missing_nl()),
                    Ok(_) => return Err(too_long()),
                    Err(err) if err.kind() == io::ErrorKind::Interrupted => continue,
                    Err(err) => return Err(io_err(err)),
                }
            }
        }
    }
}

/// Validates a single raw line ending in `b'\n'`.
fn verify_raw_header_line(line: &[u8]) -> Result<ExportHeader, HeaderError> {
    let body = &line[..line.len() - 1];
    if body.contains(&b'\r') {
        return Err(HeaderError::new(
            HeaderErrorKind::CarriageReturn,
            "carriage return (0x0D) is not permitted in the export header line",
        ));
    }
    let text = std::str::from_utf8(body).map_err(|err| {
        HeaderError::new(
            HeaderErrorKind::InvalidUtf8,
            format!("export header is not valid UTF-8: {err}"),
        )
    })?;
    if text.bytes().all(|b| b == b' ' || b == b'\t') {
        return Err(HeaderError::new(
            HeaderErrorKind::EmptyLine,
            "export header line is blank",
        ));
    }

    let value = parse_json_line(text)?;
    let header = extract_header(value)?;
    if let Some(field) = header.first_mismatch() {
        return Err(HeaderError::new(
            HeaderErrorKind::WhitelistMismatch(field),
            format!(
                "{field} is {:?}, expected {:?}",
                header.field(field),
                field.expected()
            ),
        ));
    }
    Ok(header)
}

#[derive(Debug)]
enum JsonValue {
    Null,
    Bool,
    Number,
    String(String),
    Array,
    Object(BTreeMap<String, JsonValue>),
}

struct Parser<'a> {
    input: &'a str,
    bytes: &'a [u8],
    pos: usize,
    depth: usize,
}

fn parse_json_line(input: &str) -> Result<JsonValue, HeaderError> {
    let mut parser = Parser {
        input,
        bytes: input.as_bytes(),
        pos: 0,
        depth: 0,
    };
    parser.skip_ws();
    let value = parser.parse_value()?;
    parser.skip_ws();
    if parser.pos < parser.bytes.len() {
        return Err(HeaderError::new(
            HeaderErrorKind::TrailingContent,
            format!("unexpected trailing content at byte {}", parser.pos),
        ));
    }
    Ok(value)
}

impl Parser<'_> {
    fn peek(&self) -> Option<u8> {
        self.bytes.get(self.pos).copied()
    }

    fn skip_ws(&mut self) {
        while matches!(self.peek(), Some(b' ' | b'\t')) {
            self.pos += 1;
        }
    }

    fn malformed(&self, msg: &str) -> HeaderError {
        HeaderError::new(
            HeaderErrorKind::MalformedJson,
            format!("{msg} at byte {}", self.pos),
        )
    }

    fn enter_container(&mut self) -> Result<(), HeaderError> {
        if self.depth >= MAX_HEADER_NESTING_DEPTH {
            return Err(HeaderError::new(
                HeaderErrorKind::NestingTooDeep,
                format!("JSON nesting depth exceeds {MAX_HEADER_NESTING_DEPTH}"),
            ));
        }
        self.depth += 1;
        self.pos += 1;
        self.skip_ws();
        Ok(())
    }

    fn expect_byte(&mut self, expected: u8) -> Result<(), HeaderError> {
        if self.peek() == Some(expected) {
            self.pos += 1;
            Ok(())
        } else {
            Err(HeaderError::new(
                HeaderErrorKind::MalformedJson,
                format!("expected {:?} at byte {}", char::from(expected), self.pos),
            ))
        }
    }

    fn parse_value(&mut self) -> Result<JsonValue, HeaderError> {
        match self.peek() {
            Some(b'{') => self.parse_object(),
            Some(b'[') => self.parse_array(),
            Some(b'"') => self.parse_string().map(JsonValue::String),
            Some(b't') => self.parse_literal(b"true", JsonValue::Bool),
            Some(b'f') => self.parse_literal(b"false", JsonValue::Bool),
            Some(b'n') => self.parse_literal(b"null", JsonValue::Null),
            Some(b'-' | b'0'..=b'9') => self.parse_number(),
            Some(_) => Err(self.malformed("unexpected byte")),
            None => Err(self.malformed("unexpected end of JSON value")),
        }
    }

    fn parse_literal(
        &mut self,
        literal: &[u8],
        value: JsonValue,
    ) -> Result<JsonValue, HeaderError> {
        if self.bytes[self.pos..].starts_with(literal) {
            self.pos += literal.len();
            Ok(value)
        } else {
            Err(self.malformed("invalid JSON literal"))
        }
    }

    fn parse_number(&mut self) -> Result<JsonValue, HeaderError> {
        if self.peek() == Some(b'-') {
            self.pos += 1;
        }
        match self.peek() {
            Some(b'0') => {
                self.pos += 1;
                if self.peek().is_some_and(|b| b.is_ascii_digit()) {
                    return Err(self.malformed("leading zero in JSON number"));
                }
            }
            Some(b'1'..=b'9') => {
                self.pos += 1;
                while self.peek().is_some_and(|b| b.is_ascii_digit()) {
                    self.pos += 1;
                }
            }
            _ => return Err(self.malformed("invalid JSON number")),
        }
        if self.peek() == Some(b'.') {
            self.pos += 1;
            if !self.peek().is_some_and(|b| b.is_ascii_digit()) {
                return Err(self.malformed("missing fractional digits in JSON number"));
            }
            while self.peek().is_some_and(|b| b.is_ascii_digit()) {
                self.pos += 1;
            }
        }
        if matches!(self.peek(), Some(b'e' | b'E')) {
            self.pos += 1;
            if matches!(self.peek(), Some(b'+' | b'-')) {
                self.pos += 1;
            }
            if !self.peek().is_some_and(|b| b.is_ascii_digit()) {
                return Err(self.malformed("missing exponent digits in JSON number"));
            }
            while self.peek().is_some_and(|b| b.is_ascii_digit()) {
                self.pos += 1;
            }
        }
        Ok(JsonValue::Number)
    }

    fn parse_array(&mut self) -> Result<JsonValue, HeaderError> {
        self.enter_container()?;
        if self.peek() == Some(b']') {
            self.pos += 1;
            self.depth -= 1;
            return Ok(JsonValue::Array);
        }
        loop {
            let _ = self.parse_value()?;
            self.skip_ws();
            match self.peek() {
                Some(b',') => {
                    self.pos += 1;
                    self.skip_ws();
                }
                Some(b']') => {
                    self.pos += 1;
                    self.depth -= 1;
                    return Ok(JsonValue::Array);
                }
                _ => return Err(self.malformed("expected ',' or ']' in JSON array")),
            }
        }
    }

    fn parse_object(&mut self) -> Result<JsonValue, HeaderError> {
        self.enter_container()?;
        let mut entries = BTreeMap::new();
        if self.peek() == Some(b'}') {
            self.pos += 1;
            self.depth -= 1;
            return Ok(JsonValue::Object(entries));
        }
        loop {
            if self.peek() != Some(b'"') {
                return Err(self.malformed("expected JSON object key string"));
            }
            let key = self.parse_string()?;
            self.skip_ws();
            self.expect_byte(b':')?;
            self.skip_ws();
            let value = self.parse_value()?;
            match entries.entry(key) {
                Entry::Occupied(occupied) => {
                    return Err(HeaderError::new(
                        HeaderErrorKind::DuplicateKey,
                        format!("duplicate JSON object key {:?}", occupied.key()),
                    ));
                }
                Entry::Vacant(vacant) => {
                    vacant.insert(value);
                }
            }
            self.skip_ws();
            match self.peek() {
                Some(b',') => {
                    self.pos += 1;
                    self.skip_ws();
                }
                Some(b'}') => {
                    self.pos += 1;
                    self.depth -= 1;
                    return Ok(JsonValue::Object(entries));
                }
                _ => return Err(self.malformed("expected ',' or '}' in JSON object")),
            }
        }
    }

    fn parse_string(&mut self) -> Result<String, HeaderError> {
        self.expect_byte(b'"')?;
        let mut out = String::new();
        let mut chunk_start = self.pos;
        while let Some(byte) = self.peek() {
            match byte {
                b'"' => {
                    out.push_str(&self.input[chunk_start..self.pos]);
                    self.pos += 1;
                    return Ok(out);
                }
                b'\\' => {
                    out.push_str(&self.input[chunk_start..self.pos]);
                    self.pos += 1;
                    let decoded = self.parse_escape()?;
                    out.push(decoded);
                    chunk_start = self.pos;
                }
                0x00..=0x1F => {
                    return Err(HeaderError::new(
                        HeaderErrorKind::MalformedJson,
                        format!(
                            "unescaped control character 0x{byte:02x} in JSON string at byte {}",
                            self.pos
                        ),
                    ));
                }
                _ => {
                    self.pos += 1;
                }
            }
        }
        Err(HeaderError::new(
            HeaderErrorKind::MalformedJson,
            "unterminated JSON string",
        ))
    }

    fn parse_escape(&mut self) -> Result<char, HeaderError> {
        let Some(esc) = self.peek() else {
            return Err(HeaderError::new(
                HeaderErrorKind::MalformedJson,
                "unterminated JSON string escape",
            ));
        };
        self.pos += 1;
        match esc {
            b'"' => Ok('"'),
            b'\\' => Ok('\\'),
            b'/' => Ok('/'),
            b'b' => Ok('\u{0008}'),
            b'f' => Ok('\u{000C}'),
            b'n' => Ok('\n'),
            b'r' => Ok('\r'),
            b't' => Ok('\t'),
            b'u' => self.parse_unicode_escape(),
            _ => Err(HeaderError::new(
                HeaderErrorKind::InvalidEscape,
                format!(
                    "invalid JSON escape {:?} at byte {}",
                    char::from(esc),
                    self.pos - 1
                ),
            )),
        }
    }

    fn parse_unicode_escape(&mut self) -> Result<char, HeaderError> {
        let unit = self.parse_hex4()?;
        if (0xD800..=0xDBFF).contains(&unit) {
            if !self.bytes[self.pos..].starts_with(b"\\u") {
                return Err(HeaderError::new(
                    HeaderErrorKind::LoneSurrogate,
                    format!("unpaired high UTF-16 surrogate \\u{unit:04X}"),
                ));
            }
            self.pos += 2;
            let low = self.parse_hex4()?;
            if !(0xDC00..=0xDFFF).contains(&low) {
                return Err(HeaderError::new(
                    HeaderErrorKind::LoneSurrogate,
                    format!(
                        "high UTF-16 surrogate \\u{unit:04X} followed by non-low unit \\u{low:04X}"
                    ),
                ));
            }
            let scalar = 0x10000 + ((u32::from(unit) - 0xD800) << 10) + (u32::from(low) - 0xDC00);
            char::from_u32(scalar).ok_or_else(|| {
                HeaderError::new(
                    HeaderErrorKind::LoneSurrogate,
                    format!("invalid UTF-16 surrogate pair \\u{unit:04X}\\u{low:04X}"),
                )
            })
        } else if (0xDC00..=0xDFFF).contains(&unit) {
            Err(HeaderError::new(
                HeaderErrorKind::LoneSurrogate,
                format!("unpaired low UTF-16 surrogate \\u{unit:04X}"),
            ))
        } else {
            char::from_u32(u32::from(unit)).ok_or_else(|| {
                HeaderError::new(
                    HeaderErrorKind::InvalidEscape,
                    format!("invalid Unicode escape \\u{unit:04X}"),
                )
            })
        }
    }

    fn parse_hex4(&mut self) -> Result<u16, HeaderError> {
        let Some(slice) = self.bytes.get(self.pos..self.pos + 4) else {
            return Err(HeaderError::new(
                HeaderErrorKind::InvalidEscape,
                format!("incomplete \\uXXXX escape at byte {}", self.pos),
            ));
        };
        let mut value: u16 = 0;
        for &byte in slice {
            let digit = match byte {
                b'0'..=b'9' => u16::from(byte - b'0'),
                b'a'..=b'f' => u16::from(byte - b'a' + 10),
                b'A'..=b'F' => u16::from(byte - b'A' + 10),
                _ => {
                    return Err(HeaderError::new(
                        HeaderErrorKind::InvalidEscape,
                        format!(
                            "non-hexadecimal digit in \\uXXXX escape at byte {}",
                            self.pos
                        ),
                    ));
                }
            };
            value = (value << 4) | digit;
        }
        self.pos += 4;
        Ok(value)
    }
}

fn expect_object(
    value: JsonValue,
    context: &str,
    allowed_keys: &[&str],
) -> Result<BTreeMap<String, JsonValue>, HeaderError> {
    let JsonValue::Object(map) = value else {
        return Err(HeaderError::new(
            HeaderErrorKind::NotAnObject,
            format!("{context} must be a JSON object"),
        ));
    };
    for key in map.keys() {
        if !allowed_keys.contains(&key.as_str()) {
            return Err(HeaderError::new(
                HeaderErrorKind::UnknownKey,
                format!("unexpected key {key:?} in {context}"),
            ));
        }
    }
    Ok(map)
}

fn take_required(
    map: &mut BTreeMap<String, JsonValue>,
    key: &str,
    context: &str,
) -> Result<JsonValue, HeaderError> {
    map.remove(key).ok_or_else(|| {
        HeaderError::new(
            HeaderErrorKind::MissingKey,
            format!("missing required key {key:?} in {context}"),
        )
    })
}

fn take_required_string(
    map: &mut BTreeMap<String, JsonValue>,
    key: &str,
    context: &str,
) -> Result<String, HeaderError> {
    match take_required(map, key, context)? {
        JsonValue::String(s) => Ok(s),
        _ => Err(HeaderError::new(
            HeaderErrorKind::InvalidFieldType,
            format!("{context}.{key} must be a JSON string"),
        )),
    }
}

fn extract_header(root: JsonValue) -> Result<ExportHeader, HeaderError> {
    let mut root_obj = expect_object(root, "header", &["meta"])?;
    let meta_val = take_required(&mut root_obj, "meta", "header")?;
    let mut meta_obj = expect_object(meta_val, "meta", &["exporter", "format", "lean"])?;

    let exporter_val = take_required(&mut meta_obj, "exporter", "meta")?;
    let mut exporter_obj = expect_object(exporter_val, "meta.exporter", &["name", "version"])?;
    let exporter_name = take_required_string(&mut exporter_obj, "name", "meta.exporter")?;
    let exporter_version = take_required_string(&mut exporter_obj, "version", "meta.exporter")?;

    let format_val = take_required(&mut meta_obj, "format", "meta")?;
    let mut format_obj = expect_object(format_val, "meta.format", &["version"])?;
    let format_version = take_required_string(&mut format_obj, "version", "meta.format")?;

    let lean_val = take_required(&mut meta_obj, "lean", "meta")?;
    let mut lean_obj = expect_object(lean_val, "meta.lean", &["version", "githash"])?;
    let lean_version = take_required_string(&mut lean_obj, "version", "meta.lean")?;
    let lean_githash = take_required_string(&mut lean_obj, "githash", "meta.lean")?;

    Ok(ExportHeader {
        exporter_name,
        exporter_version,
        format_version,
        lean_version,
        lean_githash,
    })
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeSet;
    use std::io::{BufReader, Cursor, Read};

    use super::*;
    use crate::whitelist::{
        EXPORTER_NAME, EXPORTER_VERSION, FORMAT_VERSION, LEAN_GITHASH, LEAN_VERSION,
    };

    fn canonical_header() -> String {
        format!(
            "{{\"meta\":{{\"exporter\":{{\"name\":\"{EXPORTER_NAME}\",\"version\":\"{EXPORTER_VERSION}\"}},\
             \"format\":{{\"version\":\"{FORMAT_VERSION}\"}},\
             \"lean\":{{\"version\":\"{LEAN_VERSION}\",\"githash\":\"{LEAN_GITHASH}\"}}}}}}\n"
        )
    }

    struct FailingReader;

    impl Read for FailingReader {
        fn read(&mut self, _buf: &mut [u8]) -> io::Result<usize> {
            Err(io::Error::other("simulated read failure"))
        }
    }

    enum ReadStep {
        Bytes(Vec<u8>),
        Interrupted,
        Error,
    }

    struct ScriptedReader {
        steps: Vec<ReadStep>,
        index: usize,
    }

    impl ScriptedReader {
        fn new(steps: Vec<ReadStep>) -> Self {
            Self { steps, index: 0 }
        }
    }

    impl Read for ScriptedReader {
        fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
            while self.index < self.steps.len() {
                match &mut self.steps[self.index] {
                    ReadStep::Bytes(chunk) => {
                        if chunk.is_empty() {
                            self.index += 1;
                            continue;
                        }
                        let n = buf.len().min(chunk.len());
                        buf[..n].copy_from_slice(&chunk[..n]);
                        chunk.drain(..n);
                        if chunk.is_empty() {
                            self.index += 1;
                        }
                        return Ok(n);
                    }
                    ReadStep::Interrupted => {
                        self.index += 1;
                        return Err(io::Error::new(io::ErrorKind::Interrupted, "interrupted"));
                    }
                    ReadStep::Error => {
                        self.index += 1;
                        return Err(io::Error::other("scripted read error"));
                    }
                }
            }
            Ok(0)
        }
    }

    #[test]
    fn accepts_canonical_reordered_escaped_and_multiline_headers() {
        let canonical = canonical_header();
        let parsed = parse_and_verify_header_line(canonical.as_bytes()).unwrap();
        assert_eq!(parsed, ExportHeader::expected());

        // Reordered keys, valid RFC 8259 horizontal whitespace, and \uXXXX escapes
        // decoding to the exact whitelisted values.
        let reordered = format!(
            " \t {{ \"meta\" : {{ \
             \"lean\" : {{ \"githash\" : \"{LEAN_GITHASH}\" , \"version\" : \"4.\\u00337.1\" }} , \
             \"format\" : {{ \"version\" : \"{FORMAT_VERSION}\" }} , \
             \"exporter\" : {{ \"version\" : \"{EXPORTER_VERSION}\" , \"name\" : \"\\u006cean4export\" }} \
             }} }} \t \n"
        );
        assert_eq!(
            parse_and_verify_header_line(reordered.as_bytes()).unwrap(),
            ExportHeader::expected()
        );

        // Multi-line stream stops cleanly after line 1 and leaves line 2 untouched.
        let body = "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"Nat\"}}\n";
        let full = format!("{canonical}{body}");
        let mut reader = BufReader::with_capacity(13, Cursor::new(full.as_bytes()));
        let header = read_and_verify_header(&mut reader).unwrap();
        assert_eq!(header, ExportHeader::expected());
        let mut rest = String::new();
        reader.read_to_string(&mut rest).unwrap();
        assert_eq!(rest, body);
    }

    #[test]
    fn accepts_exact_4096_byte_header_and_rejects_4097_bytes() {
        assert_eq!(MAX_HEADER_LINE_BYTES, 4096);
        assert_eq!(MAX_HEADER_NESTING_DEPTH, 8);

        let base = canonical_header();
        assert!(base.len() < 4096);

        let exact_pad = 4096 - base.len();
        let exact = format!("{}{base}", " ".repeat(exact_pad));
        assert_eq!(exact.len(), 4096);
        assert_eq!(
            parse_and_verify_header_line(exact.as_bytes()).unwrap(),
            ExportHeader::expected()
        );
        // Also verify with a tiny BufReader capacity to exercise multi-chunk boundary handling.
        let mut chunked = BufReader::with_capacity(7, Cursor::new(exact.as_bytes()));
        assert_eq!(
            read_and_verify_header(&mut chunked).unwrap(),
            ExportHeader::expected()
        );

        let over = format!(" {exact}");
        assert_eq!(over.len(), 4097);
        assert_eq!(
            parse_and_verify_header_line(over.as_bytes())
                .unwrap_err()
                .kind(),
            HeaderErrorKind::LineTooLong
        );
        let mut chunked_over = BufReader::with_capacity(7, Cursor::new(over.as_bytes()));
        assert_eq!(
            read_and_verify_header(&mut chunked_over)
                .unwrap_err()
                .kind(),
            HeaderErrorKind::LineTooLong
        );
        for cap in [MAX_HEADER_LINE_BYTES, 1] {
            let mut bounded_over = BufReader::with_capacity(cap, Cursor::new(over.as_bytes()));
            assert_eq!(
                read_and_verify_header(&mut bounded_over)
                    .unwrap_err()
                    .kind(),
                HeaderErrorKind::LineTooLong,
                "BufReader capacity {cap} on 4097-byte input"
            );
        }

        // Exactly 4096 bytes without a newline is MissingNewline, not LineTooLong.
        let exact_no_nl = " ".repeat(4096);
        assert_eq!(
            parse_and_verify_header_line(exact_no_nl.as_bytes())
                .unwrap_err()
                .kind(),
            HeaderErrorKind::MissingNewline
        );
    }

    #[test]
    fn handles_interrupted_and_io_errors_at_start_mid_line_and_cap_boundary() {
        let valid = canonical_header().into_bytes();
        let mid = 20;

        // (a) Before first chunk: Interrupted retries and succeeds; Error fails IoError.
        let mut before_ok = BufReader::new(ScriptedReader::new(vec![
            ReadStep::Interrupted,
            ReadStep::Bytes(valid.clone()),
        ]));
        assert_eq!(
            read_and_verify_header(&mut before_ok).unwrap(),
            ExportHeader::expected()
        );
        let mut before_err = BufReader::new(ScriptedReader::new(vec![
            ReadStep::Error,
            ReadStep::Bytes(valid.clone()),
        ]));
        assert_eq!(
            read_and_verify_header(&mut before_err).unwrap_err().kind(),
            HeaderErrorKind::IoError
        );

        // (b) Mid-line: Interrupted retries and succeeds; Error fails IoError.
        let mut mid_ok = BufReader::new(ScriptedReader::new(vec![
            ReadStep::Bytes(valid[..mid].to_vec()),
            ReadStep::Interrupted,
            ReadStep::Bytes(valid[mid..].to_vec()),
        ]));
        assert_eq!(
            read_and_verify_header(&mut mid_ok).unwrap(),
            ExportHeader::expected()
        );
        let mut mid_err = BufReader::new(ScriptedReader::new(vec![
            ReadStep::Bytes(valid[..mid].to_vec()),
            ReadStep::Error,
            ReadStep::Bytes(valid[mid..].to_vec()),
        ]));
        assert_eq!(
            read_and_verify_header(&mut mid_err).unwrap_err().kind(),
            HeaderErrorKind::IoError
        );

        // (c) At byte 4096 while probing byte 4097: Interrupted retries cleanly,
        // non-Interrupted returns IoError.
        let full_4096 = vec![b' '; MAX_HEADER_LINE_BYTES];
        let mut cap_too_long = BufReader::with_capacity(
            MAX_HEADER_LINE_BYTES,
            ScriptedReader::new(vec![
                ReadStep::Bytes(full_4096.clone()),
                ReadStep::Interrupted,
                ReadStep::Bytes(b"\n".to_vec()),
            ]),
        );
        assert_eq!(
            read_and_verify_header(&mut cap_too_long)
                .unwrap_err()
                .kind(),
            HeaderErrorKind::LineTooLong
        );
        let mut cap_missing_nl = BufReader::with_capacity(
            MAX_HEADER_LINE_BYTES,
            ScriptedReader::new(vec![
                ReadStep::Bytes(full_4096.clone()),
                ReadStep::Interrupted,
            ]),
        );
        assert_eq!(
            read_and_verify_header(&mut cap_missing_nl)
                .unwrap_err()
                .kind(),
            HeaderErrorKind::MissingNewline
        );
        let mut cap_io_err = BufReader::with_capacity(
            MAX_HEADER_LINE_BYTES,
            ScriptedReader::new(vec![ReadStep::Bytes(full_4096), ReadStep::Error]),
        );
        assert_eq!(
            read_and_verify_header(&mut cap_io_err).unwrap_err().kind(),
            HeaderErrorKind::IoError
        );
    }

    #[test]
    fn enforces_exact_nesting_limit_and_decrements_depth_for_siblings() {
        // Exact depth 8 is accepted by the JSON parser and rejected only by schema.
        assert_eq!(
            parse_and_verify_header_line(b"[[[[[[[[]]]]]]]]\n")
                .unwrap_err()
                .kind(),
            HeaderErrorKind::NotAnObject
        );

        // Nine sibling containers inside a top-level object exercise all four
        // `self.depth -= 1` paths without hitting `NestingTooDeep`.
        for siblings in [
            b"{\"a\":[],\"b\":[],\"c\":[],\"d\":[],\"e\":[],\"f\":[],\"g\":[],\"h\":[],\"i\":[]}\n"
                .as_slice(),
            b"{\"a\":{},\"b\":{},\"c\":{},\"d\":{},\"e\":{},\"f\":{},\"g\":{},\"h\":{},\"i\":{}}\n"
                .as_slice(),
            b"{\"a\":[1],\"b\":[1],\"c\":[1],\"d\":[1],\"e\":[1],\"f\":[1],\"g\":[1],\"h\":[1],\"i\":[1]}\n"
                .as_slice(),
            b"{\"a\":{\"k\":1},\"b\":{\"k\":1},\"c\":{\"k\":1},\"d\":{\"k\":1},\"e\":{\"k\":1},\"f\":{\"k\":1},\"g\":{\"k\":1},\"h\":{\"k\":1},\"i\":{\"k\":1}}\n"
                .as_slice(),
        ] {
            assert_eq!(
                parse_and_verify_header_line(siblings).unwrap_err().kind(),
                HeaderErrorKind::UnknownKey,
                "siblings should not trigger NestingTooDeep: {:?}",
                String::from_utf8_lossy(siblings)
            );
        }
    }

    #[test]
    fn decodes_escapes_and_surrogates_and_rejects_every_unescaped_control_byte() {
        let decode_str = |raw: &str| match parse_json_line(raw).unwrap() {
            JsonValue::String(s) => s,
            other => panic!("expected JSON string for {raw:?}, got {other:?}"),
        };

        // All eight RFC 8259 short escape sequences.
        for (raw, expected) in [
            (r#""\"""#, "\""),
            (r#""\\""#, "\\"),
            (r#""\/""#, "/"),
            (r#""\b""#, "\u{0008}"),
            (r#""\f""#, "\u{000C}"),
            (r#""\n""#, "\n"),
            (r#""\r""#, "\r"),
            (r#""\t""#, "\t"),
        ] {
            assert_eq!(decode_str(raw), expected, "for escape {raw}");
        }

        // Valid UTF-16 surrogate pairs, including both endpoints of the
        // supplementary planes.
        assert_eq!(decode_str(r#""\uD83D\uDE00""#), "\u{1F600}");
        assert_eq!(decode_str(r#""\uD800\uDC00""#), "\u{10000}");
        assert_eq!(decode_str(r#""\uDBFF\uDFFF""#), "\u{10FFFF}");

        // Every raw ASCII control byte 0x00..=0x1F (except LF and CR) inside a
        // JSON string must be rejected as MalformedJson.
        for byte in 0x00u8..=0x1Fu8 {
            if byte == b'\n' || byte == b'\r' {
                continue;
            }
            let input = format!("\"{}\"", char::from(byte));
            let err = parse_json_line(&input).unwrap_err();
            assert_eq!(
                err.kind(),
                HeaderErrorKind::MalformedJson,
                "unescaped control byte 0x{byte:02x} must fail"
            );
        }
    }

    #[test]
    fn rejection_kind_table_has_no_duplicates() {
        let mut seen = BTreeSet::new();
        for &kind in ALL_REJECTION_KINDS {
            assert!(seen.insert(kind), "duplicate rejection kind {kind:?}");
        }
        assert!(!HeaderErrorKind::IoError.is_parse_rejection());
        assert_eq!(
            ALL_REJECTION_KINDS
                .iter()
                .filter(|kind| kind.is_parse_rejection())
                .count(),
            ALL_REJECTION_KINDS.len() - 1
        );
    }

    #[test]
    fn rejects_every_error_kind_deterministically() {
        let valid = canonical_header();
        let mut covered: BTreeSet<HeaderErrorKind> = BTreeSet::new();

        // IoError via FailingReader.
        let mut failing = BufReader::new(FailingReader);
        let io_err = read_and_verify_header(&mut failing).unwrap_err();
        assert_eq!(io_err.kind(), HeaderErrorKind::IoError);
        covered.insert(io_err.kind());

        let mut check_err = |input: &[u8], expected: HeaderErrorKind| {
            let err = parse_and_verify_header_line(input).unwrap_err();
            assert_eq!(
                err.kind(),
                expected,
                "for input {:?}",
                String::from_utf8_lossy(input)
            );
            covered.insert(err.kind());
        };

        // EmptyInput
        check_err(b"", HeaderErrorKind::EmptyInput);

        // LineTooLong
        let too_long = format!("{}{valid}", " ".repeat(MAX_HEADER_LINE_BYTES));
        check_err(too_long.as_bytes(), HeaderErrorKind::LineTooLong);

        // MissingNewline
        check_err(
            valid.trim_end_matches('\n').as_bytes(),
            HeaderErrorKind::MissingNewline,
        );

        // CarriageReturn
        let crlf = format!("{}\r\n", valid.trim_end_matches('\n'));
        check_err(crlf.as_bytes(), HeaderErrorKind::CarriageReturn);

        // InvalidUtf8
        check_err(b"\xff\xfe\n", HeaderErrorKind::InvalidUtf8);

        // EmptyLine
        check_err(b"\n", HeaderErrorKind::EmptyLine);
        check_err(b" \t  \n", HeaderErrorKind::EmptyLine);

        // MalformedJson (trailing comma, unescaped control char, BOM, bad number,
        // unclosed string, and single-character syntax mutations of a valid header)
        check_err(b"{\"meta\":{},}\n", HeaderErrorKind::MalformedJson);
        check_err(b"{\"meta\":\"\x01\"}\n", HeaderErrorKind::MalformedJson);
        check_err(
            format!("\u{FEFF}{valid}").as_bytes(),
            HeaderErrorKind::MalformedJson,
        );
        check_err(b"01\n", HeaderErrorKind::MalformedJson);
        check_err(b"-01\n", HeaderErrorKind::MalformedJson);
        check_err(b"{\"meta\":01}\n", HeaderErrorKind::MalformedJson);
        check_err(b"{\"meta\":1.}\n", HeaderErrorKind::MalformedJson);
        check_err(b"{\"meta\":1e}\n", HeaderErrorKind::MalformedJson);
        check_err(b"{\"meta\":[1,]}\n", HeaderErrorKind::MalformedJson);
        check_err(
            b"{\"meta\":\"unterminated}\n",
            HeaderErrorKind::MalformedJson,
        );
        check_err(
            valid.replacen("\"meta\":", "\"meta\"", 1).as_bytes(),
            HeaderErrorKind::MalformedJson,
        );
        check_err(
            valid.replacen("\"meta\":", "\"meta\"X", 1).as_bytes(),
            HeaderErrorKind::MalformedJson,
        );
        check_err(
            valid.replacen(",\"format\"", "\"format\"", 1).as_bytes(),
            HeaderErrorKind::MalformedJson,
        );
        check_err(
            valid
                .replacen(
                    &format!("\"version\":\"{EXPORTER_VERSION}\"}}"),
                    &format!("\"version\":\"{EXPORTER_VERSION}\"]"),
                    1,
                )
                .as_bytes(),
            HeaderErrorKind::MalformedJson,
        );

        // InvalidEscape
        check_err(b"{\"meta\":\"\\x20\"}\n", HeaderErrorKind::InvalidEscape);
        check_err(b"{\"meta\":\"\\u123G\"}\n", HeaderErrorKind::InvalidEscape);
        check_err(b"{\"meta\":\"\\u12\"}\n", HeaderErrorKind::InvalidEscape);

        // LoneSurrogate (lone high, lone low, reversed low+high, high + non-low)
        check_err(b"{\"meta\":\"\\uD800\"}\n", HeaderErrorKind::LoneSurrogate);
        check_err(b"{\"meta\":\"\\uDC00\"}\n", HeaderErrorKind::LoneSurrogate);
        check_err(
            b"{\"meta\":\"\\uDC00\\uD800\"}\n",
            HeaderErrorKind::LoneSurrogate,
        );
        check_err(
            b"{\"meta\":\"\\uD800\\u0041\"}\n",
            HeaderErrorKind::LoneSurrogate,
        );
        // Valid surrogate pair decodes cleanly and is rejected only by schema/whitelist.
        check_err(
            valid.replace(EXPORTER_NAME, "\\uD83D\\uDE00").as_bytes(),
            HeaderErrorKind::WhitelistMismatch(HeaderField::ExporterName),
        );

        // NestingTooDeep (depth 9 arrays and objects)
        check_err(b"[[[[[[[[[0]]]]]]]]]\n", HeaderErrorKind::NestingTooDeep);
        check_err(
            b"{\"a\":{\"a\":{\"a\":{\"a\":{\"a\":{\"a\":{\"a\":{\"a\":{}}}}}}}}}\n",
            HeaderErrorKind::NestingTooDeep,
        );

        // TrailingContent
        let trailing = format!("{} {{}}\n", valid.trim_end_matches('\n'));
        check_err(trailing.as_bytes(), HeaderErrorKind::TrailingContent);

        // NotAnObject (root and nested)
        check_err(b"[]\n", HeaderErrorKind::NotAnObject);
        check_err(b"\"meta\"\n", HeaderErrorKind::NotAnObject);
        check_err(b"{\"meta\":[]}\n", HeaderErrorKind::NotAnObject);
        check_err(
            valid
                .replace(
                    &format!("{{\"version\":\"{FORMAT_VERSION}\"}}"),
                    "\"3.1.0\"",
                )
                .as_bytes(),
            HeaderErrorKind::NotAnObject,
        );

        // DuplicateKey (literal and Unicode-escaped duplicate key)
        check_err(
            valid
                .replace(
                    &format!("\"format\":{{\"version\":\"{FORMAT_VERSION}\"}}"),
                    &format!(
                        "\"format\":{{\"version\":\"{FORMAT_VERSION}\",\"ver\\u0073ion\":\"{FORMAT_VERSION}\"}}"
                    ),
                )
                .as_bytes(),
            HeaderErrorKind::DuplicateKey,
        );

        // UnknownKey (non-meta body line and extra key inside meta)
        check_err(
            b"{\"in\":1,\"str\":{\"pre\":0,\"str\":\"Nat\"}}\n",
            HeaderErrorKind::UnknownKey,
        );
        check_err(
            valid
                .replace(
                    &format!("\"format\":{{\"version\":\"{FORMAT_VERSION}\"}}"),
                    &format!("\"format\":{{\"version\":\"{FORMAT_VERSION}\",\"extra\":\"x\"}}"),
                )
                .as_bytes(),
            HeaderErrorKind::UnknownKey,
        );

        // MissingKey
        check_err(b"{}\n", HeaderErrorKind::MissingKey);
        check_err(b"{\"meta\":{}}\n", HeaderErrorKind::MissingKey);
        check_err(
            valid
                .replace(&format!(",\"githash\":\"{LEAN_GITHASH}\""), "")
                .as_bytes(),
            HeaderErrorKind::MissingKey,
        );

        // InvalidFieldType (numeric float, integer, bool, null, array, object)
        for bad_val in ["3.1", "3", "true", "null", "[]", "{}"] {
            check_err(
                valid
                    .replace(
                        &format!("\"format\":{{\"version\":\"{FORMAT_VERSION}\"}}"),
                        &format!("\"format\":{{\"version\":{bad_val}}}"),
                    )
                    .as_bytes(),
                HeaderErrorKind::InvalidFieldType,
            );
        }

        // WhitelistMismatch for every one of the 5 fields (exact match, no trimming/major-compat)
        check_err(
            valid
                .replace(
                    &format!("\"name\":\"{EXPORTER_NAME}\""),
                    &format!("\"name\":\" {EXPORTER_NAME}\""),
                )
                .as_bytes(),
            HeaderErrorKind::WhitelistMismatch(HeaderField::ExporterName),
        );
        check_err(
            valid
                .replace(
                    &format!(
                        "\"exporter\":{{\"name\":\"{EXPORTER_NAME}\",\"version\":\"{EXPORTER_VERSION}\"}}"
                    ),
                    &format!(
                        "\"exporter\":{{\"name\":\"{EXPORTER_NAME}\",\"version\":\"3.2.0\"}}"
                    ),
                )
                .as_bytes(),
            HeaderErrorKind::WhitelistMismatch(HeaderField::ExporterVersion),
        );
        check_err(
            valid
                .replace(
                    &format!("\"format\":{{\"version\":\"{FORMAT_VERSION}\"}}"),
                    "\"format\":{\"version\":\"3.2.0\"}",
                )
                .as_bytes(),
            HeaderErrorKind::WhitelistMismatch(HeaderField::FormatVersion),
        );
        check_err(
            valid
                .replace(
                    &format!("\"version\":\"{LEAN_VERSION}\""),
                    "\"version\":\"4.37.2\"",
                )
                .as_bytes(),
            HeaderErrorKind::WhitelistMismatch(HeaderField::LeanVersion),
        );
        let bad_hash = format!("0{}", &LEAN_GITHASH[1..]);
        check_err(
            valid.replace(LEAN_GITHASH, &bad_hash).as_bytes(),
            HeaderErrorKind::WhitelistMismatch(HeaderField::LeanGithash),
        );

        for &kind in ALL_REJECTION_KINDS {
            assert!(
                covered.contains(&kind),
                "missing rejection coverage for {kind:?}"
            );
        }
        assert_eq!(covered.len(), ALL_REJECTION_KINDS.len());
    }

    #[test]
    fn rejects_additional_syntax_schema_and_prefix_mutations() {
        let valid = canonical_header();
        let trimmed = valid.trim_end_matches('\n');
        let inner_meta = trimmed
            .strip_prefix('{')
            .and_then(|s| s.strip_suffix('}'))
            .unwrap();
        let mutate = |from: &str, to: &str| -> Vec<u8> {
            assert_eq!(valid.matches(from).count(), 1, "pattern {from:?}");
            valid.replacen(from, to, 1).into_bytes()
        };

        let cases: Vec<(Vec<u8>, HeaderErrorKind)> = vec![
            // Structural syntax mutations of a valid header.
            (
                format!("{}\n", trimmed.strip_suffix('}').unwrap()).into_bytes(),
                HeaderErrorKind::MalformedJson,
            ),
            (
                mutate(",\"format\"", ",,\"format\""),
                HeaderErrorKind::MalformedJson,
            ),
            (
                mutate(",\"format\"", ";\"format\""),
                HeaderErrorKind::MalformedJson,
            ),
            (
                mutate("{\"meta\"", "{,\"meta\""),
                HeaderErrorKind::MalformedJson,
            ),
            (
                mutate("{\"meta\"", "{\x0b\"meta\""),
                HeaderErrorKind::MalformedJson,
            ),
            (
                mutate("{\"meta\"", "{\x0c\"meta\""),
                HeaderErrorKind::MalformedJson,
            ),
            (
                format!("{trimmed}}}\n").into_bytes(),
                HeaderErrorKind::TrailingContent,
            ),
            (
                format!("{trimmed},\n").into_bytes(),
                HeaderErrorKind::TrailingContent,
            ),
            // No-prefix-matching suffix negatives across all five pinned fields.
            (
                mutate(
                    &format!("\"name\":\"{EXPORTER_NAME}\""),
                    &format!("\"name\":\"{EXPORTER_NAME}-x\""),
                ),
                HeaderErrorKind::WhitelistMismatch(HeaderField::ExporterName),
            ),
            (
                mutate(
                    &format!(
                        "\"exporter\":{{\"name\":\"{EXPORTER_NAME}\",\"version\":\"{EXPORTER_VERSION}\"}}"
                    ),
                    &format!(
                        "\"exporter\":{{\"name\":\"{EXPORTER_NAME}\",\"version\":\"{EXPORTER_VERSION}-rc1\"}}"
                    ),
                ),
                HeaderErrorKind::WhitelistMismatch(HeaderField::ExporterVersion),
            ),
            (
                mutate(
                    &format!("\"format\":{{\"version\":\"{FORMAT_VERSION}\"}}"),
                    &format!("\"format\":{{\"version\":\"{FORMAT_VERSION}-rc1\"}}"),
                ),
                HeaderErrorKind::WhitelistMismatch(HeaderField::FormatVersion),
            ),
            (
                mutate(
                    &format!("\"version\":\"{LEAN_VERSION}\""),
                    &format!("\"version\":\"{LEAN_VERSION}-rc1\""),
                ),
                HeaderErrorKind::WhitelistMismatch(HeaderField::LeanVersion),
            ),
            (
                mutate(
                    &format!("\"githash\":\"{LEAN_GITHASH}\""),
                    &format!("\"githash\":\"{LEAN_GITHASH}0\""),
                ),
                HeaderErrorKind::WhitelistMismatch(HeaderField::LeanGithash),
            ),
            // Unknown keys inside nested exporter and lean objects.
            (
                mutate(
                    &format!("\"name\":\"{EXPORTER_NAME}\""),
                    &format!("\"name\":\"{EXPORTER_NAME}\",\"extra\":\"x\""),
                ),
                HeaderErrorKind::UnknownKey,
            ),
            (
                mutate(
                    &format!("\"githash\":\"{LEAN_GITHASH}\""),
                    &format!("\"githash\":\"{LEAN_GITHASH}\",\"extra\":\"x\""),
                ),
                HeaderErrorKind::UnknownKey,
            ),
            // Duplicate keys at root and inside meta.
            (
                format!("{{{inner_meta},\"meta\":{{}}}}\n").into_bytes(),
                HeaderErrorKind::DuplicateKey,
            ),
            (
                mutate(
                    &format!("\"format\":{{\"version\":\"{FORMAT_VERSION}\"}}"),
                    &format!(
                        "\"format\":{{\"version\":\"{FORMAT_VERSION}\"}},\"format\":{{\"version\":\"{FORMAT_VERSION}\"}}"
                    ),
                ),
                HeaderErrorKind::DuplicateKey,
            ),
            // Lowercase non-hex digit in \uXXXX escape.
            (
                mutate(
                    &format!("\"format\":{{\"version\":\"{FORMAT_VERSION}\"}}"),
                    "\"format\":{\"version\":\"3.1.\\u003g\"}",
                ),
                HeaderErrorKind::InvalidEscape,
            ),
            // General JSON parser corner cases (array syntax, literals, numbers, surrogates).
            (b"[1 2]\n".to_vec(), HeaderErrorKind::MalformedJson),
            (b"[1}\n".to_vec(), HeaderErrorKind::MalformedJson),
            (b"[1\n".to_vec(), HeaderErrorKind::MalformedJson),
            (b"tru\n".to_vec(), HeaderErrorKind::MalformedJson),
            (b"-\n".to_vec(), HeaderErrorKind::MalformedJson),
            (b"{\"meta\":1E5}\n".to_vec(), HeaderErrorKind::NotAnObject),
            (
                b"{\"meta\":\"\\uDFFF\"}\n".to_vec(),
                HeaderErrorKind::LoneSurrogate,
            ),
            (
                b"{\"meta\":\"\\uD800\\uE000\"}\n".to_vec(),
                HeaderErrorKind::LoneSurrogate,
            ),
            (
                b"{\"meta\":\"\\uD800\\uDBFF\"}\n".to_vec(),
                HeaderErrorKind::LoneSurrogate,
            ),
        ];

        for (input, expected) in cases {
            let err = parse_and_verify_header_line(&input).unwrap_err();
            assert_eq!(
                err.kind(),
                expected,
                "for input {:?}",
                String::from_utf8_lossy(&input)
            );
        }
    }
}
