//! Strict first-line export header parser and whitelist verifier.
//!
//! Reads at most [`MAX_HEADER_LINE_BYTES`] bytes up to the first `\n` (leaving
//! buffered readers at line 2), parses single-line RFC 8259 JSON strictly, and
//! verifies all five metadata fields against [`crate::whitelist`].

use std::collections::BTreeMap;
use std::fmt;
use std::io::{self, BufRead};

use crate::json::{self, JsonError, JsonErrorKind, JsonValue};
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

define_error!(
    "Error returned when reading, parsing, or verifying an export header fails.",
    HeaderError,
    HeaderErrorKind
);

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

pub(crate) enum LineError {
    Io(io::Error),
    TooLong,
    MissingNewline,
}

pub(crate) fn read_bounded_line<R: BufRead>(
    reader: &mut R,
    max_bytes: usize,
    buf: &mut Vec<u8>,
) -> Result<bool, LineError> {
    buf.clear();
    loop {
        let avail = match reader.fill_buf() {
            Ok(b) => b,
            Err(e) if e.kind() == io::ErrorKind::Interrupted => continue,
            Err(e) => return Err(LineError::Io(e)),
        };
        if avail.is_empty() {
            return if buf.is_empty() {
                Ok(false)
            } else {
                Err(LineError::MissingNewline)
            };
        }
        let rem = max_bytes.saturating_sub(buf.len());
        if rem == 0 {
            return Err(LineError::TooLong);
        }
        if let Some(pos) = avail[..avail.len().min(rem)]
            .iter()
            .position(|&b| b == b'\n')
        {
            buf.extend_from_slice(&avail[..=pos]);
            reader.consume(pos + 1);
            return Ok(true);
        }
        if avail.len() > rem {
            return Err(LineError::TooLong);
        }
        let n = avail.len();
        buf.extend_from_slice(avail);
        reader.consume(n);
    }
}

fn read_bounded_first_line<R: BufRead>(reader: &mut R) -> Result<Vec<u8>, HeaderError> {
    use HeaderErrorKind as H;
    let mut line = Vec::with_capacity(MAX_HEADER_LINE_BYTES);
    match read_bounded_line(reader, MAX_HEADER_LINE_BYTES, &mut line) {
        Ok(true) => Ok(line),
        Ok(false) => Err(HeaderError::new(H::EmptyInput, "export input is empty")),
        Err(LineError::Io(e)) => Err(HeaderError::new(H::IoError, format!("read failed: {e}"))),
        Err(LineError::MissingNewline) => Err(HeaderError::new(H::MissingNewline, "missing '\\n'")),
        Err(LineError::TooLong) => Err(HeaderError::new(
            H::LineTooLong,
            format!("header exceeds {MAX_HEADER_LINE_BYTES} bytes"),
        )),
    }
}

fn verify_raw_header_line(line: &[u8]) -> Result<ExportHeader, HeaderError> {
    use HeaderErrorKind as H;
    let body = &line[..line.len() - 1];
    if body.contains(&b'\r') {
        return Err(HeaderError::new(H::CarriageReturn, "CR is not permitted"));
    }
    let text = std::str::from_utf8(body)
        .map_err(|e| HeaderError::new(H::InvalidUtf8, format!("invalid UTF-8: {e}")))?;
    if text.bytes().all(|b| b == b' ' || b == b'\t') {
        return Err(HeaderError::new(
            H::EmptyLine,
            "export header line is blank",
        ));
    }
    let value = parse_json_line(text)?;
    let header = extract_header(value)?;
    if let Some(field) = header.first_mismatch() {
        let msg = format!(
            "{field} is {:?}, expected {:?}",
            header.field(field),
            field.expected()
        );
        return Err(HeaderError::new(H::WhitelistMismatch(field), msg));
    }
    Ok(header)
}

fn parse_json_line(input: &str) -> Result<JsonValue, HeaderError> {
    json::parse_json_line(input, MAX_HEADER_NESTING_DEPTH).map_err(map_json_error)
}

fn map_json_error(err: JsonError) -> HeaderError {
    use HeaderErrorKind as H;
    let kind = match err.kind() {
        JsonErrorKind::MalformedJson => H::MalformedJson,
        JsonErrorKind::InvalidEscape => H::InvalidEscape,
        JsonErrorKind::LoneSurrogate => H::LoneSurrogate,
        JsonErrorKind::NestingTooDeep => H::NestingTooDeep,
        JsonErrorKind::TrailingContent => H::TrailingContent,
        JsonErrorKind::DuplicateKey => H::DuplicateKey,
    };
    HeaderError::new(kind, err.message())
}

fn expect_obj(
    val: JsonValue,
    ctx: &str,
    allowed: &[&str],
) -> Result<BTreeMap<String, JsonValue>, HeaderError> {
    use HeaderErrorKind as H;
    let JsonValue::Object(map) = val else {
        return Err(HeaderError::new(
            H::NotAnObject,
            format!("{ctx} not object"),
        ));
    };
    if let Some(k) = map.keys().find(|k| !allowed.contains(&k.as_str())) {
        return Err(HeaderError::new(
            H::UnknownKey,
            format!("unknown {k:?} in {ctx}"),
        ));
    }
    Ok(map)
}

fn take_req(
    map: &mut BTreeMap<String, JsonValue>,
    key: &str,
    ctx: &str,
) -> Result<JsonValue, HeaderError> {
    map.remove(key).ok_or_else(|| {
        HeaderError::new(
            HeaderErrorKind::MissingKey,
            format!("missing {key:?} in {ctx}"),
        )
    })
}

fn take_obj(
    map: &mut BTreeMap<String, JsonValue>,
    key: &str,
    ctx: &str,
    allowed: &[&str],
) -> Result<BTreeMap<String, JsonValue>, HeaderError> {
    expect_obj(take_req(map, key, ctx)?, key, allowed)
}

fn take_str(
    map: &mut BTreeMap<String, JsonValue>,
    key: &str,
    ctx: &str,
) -> Result<String, HeaderError> {
    match take_req(map, key, ctx)? {
        JsonValue::String(s) => Ok(s),
        _ => Err(HeaderError::new(
            HeaderErrorKind::InvalidFieldType,
            format!("{ctx}.{key} not string"),
        )),
    }
}

fn extract_header(root: JsonValue) -> Result<ExportHeader, HeaderError> {
    let mut r = expect_obj(root, "header", &["meta"])?;
    let mut m = take_obj(&mut r, "meta", "header", &["exporter", "format", "lean"])?;
    let mut exp = take_obj(&mut m, "exporter", "meta", &["name", "version"])?;
    let exporter_name = take_str(&mut exp, "name", "meta.exporter")?;
    let exporter_version = take_str(&mut exp, "version", "meta.exporter")?;
    let mut fmt = take_obj(&mut m, "format", "meta", &["version"])?;
    let format_version = take_str(&mut fmt, "version", "meta.format")?;
    let mut lean = take_obj(&mut m, "lean", "meta", &["version", "githash"])?;
    let lean_version = take_str(&mut lean, "version", "meta.lean")?;
    let lean_githash = take_str(&mut lean, "githash", "meta.lean")?;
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
