#![forbid(unsafe_code)]

//! Deterministic fixed-seed fuzz tests for the export first-line header parser
//! and whitelist verifier.

use std::collections::BTreeMap;

use krino_check::header::{
    ALL_REJECTION_KINDS, HeaderErrorKind, MAX_HEADER_LINE_BYTES, parse_and_verify_header_line,
};
use krino_check::whitelist::{
    EXPORTER_NAME, EXPORTER_VERSION, ExportHeader, FORMAT_VERSION, LEAN_GITHASH, LEAN_VERSION,
};

const HEADER_FUZZ_SEED: u64 = 0x4B52_494E_4F5F_4844;
const HEADER_FUZZ_ITERATIONS: usize = 16_384;

struct SplitMix64 {
    state: u64,
}

impl SplitMix64 {
    fn new(seed: u64) -> Self {
        Self { state: seed }
    }

    fn next_u64(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.state;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    fn next_usize(&mut self, bound: usize) -> usize {
        (self.next_u64() as usize) % bound
    }

    fn next_byte(&mut self) -> u8 {
        self.next_u64() as u8
    }
}

fn valid_header_template(variant: usize, pad_spaces: usize, trailing_tab: bool) -> Vec<u8> {
    let pad = " ".repeat(pad_spaces);
    let tab = if trailing_tab { "\t" } else { "" };
    let line = match variant {
        0 => format!(
            "{pad}{{\"meta\":{{\"exporter\":{{\"name\":\"{EXPORTER_NAME}\",\"version\":\"{EXPORTER_VERSION}\"}},\
             \"format\":{{\"version\":\"{FORMAT_VERSION}\"}},\
             \"lean\":{{\"version\":\"{LEAN_VERSION}\",\"githash\":\"{LEAN_GITHASH}\"}}}}}}{tab}\n"
        ),
        1 => format!(
            "{{\"meta\":{{\"lean\":{{\"githash\":\"{LEAN_GITHASH}\",\"version\":\"{LEAN_VERSION}\"}},\
             \"format\":{{\"version\":\"{FORMAT_VERSION}\"}},\
             \"exporter\":{{\"version\":\"{EXPORTER_VERSION}\",\"name\":\"{EXPORTER_NAME}\"}}}}}}\n"
        ),
        2 => format!(
            "{{\"meta\":{{\"exporter\":{{\"name\":\"\\u006cean4export\",\"version\":\"{EXPORTER_VERSION}\"}},\
             \"format\":{{\"version\":\"3.\\u0031.0\"}},\
             \"lean\":{{\"version\":\"{LEAN_VERSION}\",\"githash\":\"{LEAN_GITHASH}\"}}}}}}\n\
             {{\"in\":1,\"str\":{{\"pre\":0,\"str\":\"Nat\"}}}}\n"
        ),
        _ => {
            let base = format!(
                "{{\"meta\":{{\"exporter\":{{\"name\":\"{EXPORTER_NAME}\",\"version\":\"{EXPORTER_VERSION}\"}},\
                 \"format\":{{\"version\":\"{FORMAT_VERSION}\"}},\
                 \"lean\":{{\"version\":\"{LEAN_VERSION}\",\"githash\":\"{LEAN_GITHASH}\"}}}}}}\n"
            );
            let max_pad = MAX_HEADER_LINE_BYTES - base.len();
            let spaces = pad_spaces.min(max_pad);
            format!("{}{base}", " ".repeat(spaces))
        }
    };
    line.into_bytes()
}

fn valid_header(rng: &mut SplitMix64) -> Vec<u8> {
    let variant = rng.next_usize(4);
    let pad_spaces = match variant {
        0 => rng.next_usize(16),
        3 => rng.next_usize(MAX_HEADER_LINE_BYTES),
        _ => 0,
    };
    let trailing_tab = rng.next_usize(2) == 0;
    valid_header_template(variant, pad_spaces, trailing_tab)
}

/// Independent check (without calling `krino_check`) that any accepted sample
/// matches one of the exact whitelisted header templates after stripping
/// horizontal JSON whitespace outside string quotes and lowercasing `\uXXXX`
/// hex digits inside string quotes.
fn assert_independent_valid_header(sample: &[u8]) {
    let nl_pos = sample
        .iter()
        .position(|&b| b == b'\n')
        .expect("accepted header must contain a terminating newline");
    assert!(
        nl_pos + 1 <= MAX_HEADER_LINE_BYTES,
        "accepted header exceeds {MAX_HEADER_LINE_BYTES} bytes"
    );
    let raw_line = &sample[..nl_pos];
    assert!(
        !raw_line.contains(&b'\r'),
        "accepted header must not contain CR"
    );
    let text = std::str::from_utf8(raw_line).expect("accepted header must be valid UTF-8");

    let bytes = text.as_bytes();
    let mut normalized = Vec::with_capacity(bytes.len());
    let mut in_string = false;
    let mut i = 0;
    while i < bytes.len() {
        let b = bytes[i];
        if !in_string {
            if b == b' ' || b == b'\t' {
                i += 1;
                continue;
            }
            if b == b'"' {
                in_string = true;
            }
            normalized.push(b);
            i += 1;
        } else if b == b'\\' {
            assert!(i + 1 < bytes.len(), "dangling escape inside string");
            let next = bytes[i + 1];
            normalized.push(b'\\');
            normalized.push(next);
            i += 2;
            if next == b'u' {
                assert!(i + 4 <= bytes.len(), "truncated \\uXXXX escape");
                for &hex in &bytes[i..i + 4] {
                    assert!(
                        hex.is_ascii_hexdigit(),
                        "non-hex digit in \\uXXXX escape: {hex:#x}"
                    );
                    normalized.push(hex.to_ascii_lowercase());
                }
                i += 4;
            }
        } else {
            if b == b'"' {
                in_string = false;
            }
            normalized.push(b);
            i += 1;
        }
    }
    assert!(!in_string, "accepted header left JSON string unclosed");

    let compact = std::str::from_utf8(&normalized).expect("normalized header is valid UTF-8");
    let expected_templates = [
        format!(
            "{{\"meta\":{{\"exporter\":{{\"name\":\"{EXPORTER_NAME}\",\"version\":\"{EXPORTER_VERSION}\"}},\
             \"format\":{{\"version\":\"{FORMAT_VERSION}\"}},\
             \"lean\":{{\"version\":\"{LEAN_VERSION}\",\"githash\":\"{LEAN_GITHASH}\"}}}}}}"
        ),
        format!(
            "{{\"meta\":{{\"lean\":{{\"githash\":\"{LEAN_GITHASH}\",\"version\":\"{LEAN_VERSION}\"}},\
             \"format\":{{\"version\":\"{FORMAT_VERSION}\"}},\
             \"exporter\":{{\"version\":\"{EXPORTER_VERSION}\",\"name\":\"{EXPORTER_NAME}\"}}}}}}"
        ),
        format!(
            "{{\"meta\":{{\"exporter\":{{\"name\":\"\\u006cean4export\",\"version\":\"{EXPORTER_VERSION}\"}},\
             \"format\":{{\"version\":\"3.\\u0031.0\"}},\
             \"lean\":{{\"version\":\"{LEAN_VERSION}\",\"githash\":\"{LEAN_GITHASH}\"}}}}}}"
        ),
    ];
    assert!(
        expected_templates.iter().any(|tpl| tpl == compact),
        "accepted sample does not match any independent valid template: {compact:?}"
    );
}

fn random_bytes(rng: &mut SplitMix64) -> Vec<u8> {
    let len = match rng.next_usize(5) {
        0 => 0,
        1 => rng.next_usize(64),
        2 => rng.next_usize(512),
        3 => MAX_HEADER_LINE_BYTES + rng.next_usize(128),
        _ => rng.next_usize(MAX_HEADER_LINE_BYTES + 1),
    };
    let mut bytes = Vec::with_capacity(len);
    for _ in 0..len {
        bytes.push(rng.next_byte());
    }
    bytes
}

fn mutate_valid_bytes(rng: &mut SplitMix64) -> Vec<u8> {
    let mut bytes = valid_header(rng);
    match rng.next_usize(9) {
        0 => {
            // Truncate to a random non-empty prefix (often stripping '\n').
            let cut = rng.next_usize(bytes.len());
            bytes.truncate(cut);
        }
        1 => {
            // Strip the first newline and everything after it.
            if let Some(pos) = bytes.iter().position(|&b| b == b'\n') {
                bytes.truncate(pos);
            }
        }
        2 => {
            // Insert CR before first LF (CRLF).
            if let Some(pos) = bytes.iter().position(|&b| b == b'\n') {
                bytes.insert(pos, b'\r');
            }
        }
        3 => {
            // Inject invalid UTF-8 bytes before first LF.
            let pos = rng.next_usize(bytes.len().clamp(1, 64));
            bytes.insert(pos, 0xFF);
        }
        4 => {
            // Pad past MAX_HEADER_LINE_BYTES.
            let extra = MAX_HEADER_LINE_BYTES + 1 + rng.next_usize(64);
            let mut padded = vec![b' '; extra];
            padded.extend_from_slice(&bytes);
            bytes = padded;
        }
        5 => {
            // Append trailing token before LF.
            if let Some(pos) = bytes.iter().position(|&b| b == b'\n') {
                bytes.splice(pos..pos, b" {}".iter().copied());
            }
        }
        6 => {
            // Flip 1..=4 random bytes in the first line.
            let line_len = bytes
                .iter()
                .position(|&b| b == b'\n')
                .unwrap_or(bytes.len())
                .max(1);
            let flips = 1 + rng.next_usize(4);
            for _ in 0..flips {
                let idx = rng.next_usize(line_len);
                bytes[idx] ^= 1u8 << rng.next_usize(8);
            }
        }
        7 => {
            // Splice random bytes inside the first line.
            let line_len = bytes
                .iter()
                .position(|&b| b == b'\n')
                .unwrap_or(bytes.len())
                .max(1);
            let at = rng.next_usize(line_len);
            let count = 1 + rng.next_usize(16);
            let insert: Vec<u8> = (0..count).map(|_| rng.next_byte()).collect();
            bytes.splice(at..at, insert);
        }
        _ => {
            // Keep untouched valid header to exercise acceptance invariant too.
        }
    }
    bytes
}

fn structured_mutation(rng: &mut SplitMix64) -> Vec<u8> {
    let base = format!(
        "{{\"meta\":{{\"exporter\":{{\"name\":\"{EXPORTER_NAME}\",\"version\":\"{EXPORTER_VERSION}\"}},\
         \"format\":{{\"version\":\"{FORMAT_VERSION}\"}},\
         \"lean\":{{\"version\":\"{LEAN_VERSION}\",\"githash\":\"{LEAN_GITHASH}\"}}}}}}\n"
    );
    match rng.next_usize(23) {
        0 => Vec::new(),
        1 => {
            let spaces = " ".repeat(MAX_HEADER_LINE_BYTES + 1 + rng.next_usize(32));
            format!("{spaces}\n").into_bytes()
        }
        2 => base.trim_end_matches('\n').as_bytes().to_vec(),
        3 => format!("{}\r\n", base.trim_end_matches('\n')).into_bytes(),
        4 => vec![b'{', 0xC0, 0xAF, b'}', b'\n'],
        5 => {
            let ws = if rng.next_usize(2) == 0 { "" } else { " \t  " };
            format!("{ws}\n").into_bytes()
        }
        6 => match rng.next_usize(5) {
            0 => b"{\"meta\":{},}\n".to_vec(),
            1 => b"{\"meta\":\"\x07\"}\n".to_vec(),
            2 => b"{\"meta\":01}\n".to_vec(),
            3 => format!("\u{FEFF}{base}").into_bytes(),
            _ => b"{'meta':{}}\n".to_vec(),
        },
        7 => match rng.next_usize(4) {
            0 => b"{\"meta\":\"\\x41\"}\n".to_vec(),
            1 => b"{\"meta\":\"\\q\"}\n".to_vec(),
            2 => b"{\"meta\":\"\\u123Z\"}\n".to_vec(),
            _ => b"{\"meta\":\"\\u12\"}\n".to_vec(),
        },
        8 => match rng.next_usize(4) {
            0 => b"{\"meta\":\"\\uD800\"}\n".to_vec(),
            1 => b"{\"meta\":\"\\uDC00\"}\n".to_vec(),
            2 => b"{\"meta\":\"\\uDC00\\uD800\"}\n".to_vec(),
            _ => b"{\"meta\":\"\\uD83D\\u0041\"}\n".to_vec(),
        },
        9 => {
            let depth = 9 + rng.next_usize(8);
            if rng.next_usize(2) == 0 {
                format!("{}0{}\n", "[".repeat(depth), "]".repeat(depth)).into_bytes()
            } else {
                format!("{}0{}\n", "{\"a\":".repeat(depth), "}".repeat(depth)).into_bytes()
            }
        }
        10 => format!("{} 1\n", base.trim_end_matches('\n')).into_bytes(),
        11 => match rng.next_usize(5) {
            0 => b"[]\n".to_vec(),
            1 => b"42\n".to_vec(),
            2 => b"{\"meta\":null}\n".to_vec(),
            3 => base
                .replace(
                    &format!("\"format\":{{\"version\":\"{FORMAT_VERSION}\"}}"),
                    "\"format\":\"3.1.0\"",
                )
                .into_bytes(),
            _ => base
                .replace(
                    &format!("\"lean\":{{\"version\":\"{LEAN_VERSION}\",\"githash\":\"{LEAN_GITHASH}\"}}"),
                    "\"lean\":true",
                )
                .into_bytes(),
        },
        12 => match rng.next_usize(2) {
            0 => base
                .replace(
                    &format!("\"format\":{{\"version\":\"{FORMAT_VERSION}\"}}"),
                    &format!("\"format\":{{\"version\":\"{FORMAT_VERSION}\",\"version\":\"{FORMAT_VERSION}\"}}"),
                )
                .into_bytes(),
            _ => base
                .replace(
                    &format!("\"format\":{{\"version\":\"{FORMAT_VERSION}\"}}"),
                    &format!("\"format\":{{\"version\":\"{FORMAT_VERSION}\",\"ver\\u0073ion\":\"{FORMAT_VERSION}\"}}"),
                )
                .into_bytes(),
        },
        13 => match rng.next_usize(3) {
            0 => b"{\"in\":1,\"str\":{\"pre\":0,\"str\":\"Nat\"}}\n".to_vec(),
            1 => base
                .replace(
                    &format!("\"format\":{{\"version\":\"{FORMAT_VERSION}\"}}"),
                    &format!("\"format\":{{\"version\":\"{FORMAT_VERSION}\",\"x\":\"1\"}}"),
                )
                .into_bytes(),
            _ => base
                .replace("\"meta\":{", "\"meta\":{\"extra\":{},")
                .into_bytes(),
        },
        14 => match rng.next_usize(4) {
            0 => b"{}\n".to_vec(),
            1 => b"{\"meta\":{}}\n".to_vec(),
            2 => base
                .replace(&format!(",\"version\":\"{EXPORTER_VERSION}\""), "")
                .into_bytes(),
            _ => base
                .replace(&format!(",\"githash\":\"{LEAN_GITHASH}\""), "")
                .into_bytes(),
        },
        15 => {
            let bad_values = ["3.1", "3", "true", "false", "null", "[]", "{}"];
            let bad = bad_values[rng.next_usize(bad_values.len())];
            match rng.next_usize(5) {
                0 => base
                    .replace(
                        &format!("\"name\":\"{EXPORTER_NAME}\""),
                        &format!("\"name\":{bad}"),
                    )
                    .into_bytes(),
                1 => base
                    .replace(
                        &format!("\"exporter\":{{\"name\":\"{EXPORTER_NAME}\",\"version\":\"{EXPORTER_VERSION}\"}}"),
                        &format!("\"exporter\":{{\"name\":\"{EXPORTER_NAME}\",\"version\":{bad}}}"),
                    )
                    .into_bytes(),
                2 => base
                    .replace(
                        &format!("\"format\":{{\"version\":\"{FORMAT_VERSION}\"}}"),
                        &format!("\"format\":{{\"version\":{bad}}}"),
                    )
                    .into_bytes(),
                3 => base
                    .replace(
                        &format!("\"version\":\"{LEAN_VERSION}\""),
                        &format!("\"version\":{bad}"),
                    )
                    .into_bytes(),
                _ => base
                    .replace(
                        &format!("\"githash\":\"{LEAN_GITHASH}\""),
                        &format!("\"githash\":{bad}"),
                    )
                    .into_bytes(),
            }
        }
        // Whitelist mismatches across all five pinned fields.
        16 => base
            .replace(
                &format!("\"name\":\"{EXPORTER_NAME}\""),
                "\"name\":\"other-exporter\"",
            )
            .into_bytes(),
        17 => base
            .replace(
                &format!("\"exporter\":{{\"name\":\"{EXPORTER_NAME}\",\"version\":\"{EXPORTER_VERSION}\"}}"),
                &format!("\"exporter\":{{\"name\":\"{EXPORTER_NAME}\",\"version\":\"3.0.0\"}}"),
            )
            .into_bytes(),
        18 => base
            .replace(
                &format!("\"format\":{{\"version\":\"{FORMAT_VERSION}\"}}"),
                "\"format\":{\"version\":\"3.2.0\"}",
            )
            .into_bytes(),
        19 => base
            .replace(
                &format!("\"version\":\"{LEAN_VERSION}\""),
                "\"version\":\"4.37.0\"",
            )
            .into_bytes(),
        20 => {
            let flipped = format!("f{}", &LEAN_GITHASH[1..]);
            base.replace(LEAN_GITHASH, &flipped).into_bytes()
        }
        21 => valid_header(rng),
        _ => mutate_valid_bytes(rng),
    }
}

#[test]
fn all_valid_header_templates_are_accepted() {
    let expected = ExportHeader::expected();
    for (variant, pad_spaces, trailing_tab) in [
        (0, 0, false),
        (0, 7, true),
        (1, 0, false),
        (2, 0, false),
        (3, 0, false),
        (3, MAX_HEADER_LINE_BYTES, false),
    ] {
        let sample = valid_header_template(variant, pad_spaces, trailing_tab);
        assert_independent_valid_header(&sample);
        assert_eq!(
            parse_and_verify_header_line(&sample).unwrap(),
            expected,
            "untouched valid_header template variant {variant} must be accepted"
        );
    }
}

#[test]
fn deterministic_header_fuzz_covers_all_parse_rejection_kinds() {
    let mut rng = SplitMix64::new(HEADER_FUZZ_SEED);
    let expected = ExportHeader::expected();
    let mut accepted = 0usize;
    let mut hits: BTreeMap<HeaderErrorKind, usize> = BTreeMap::new();

    for _ in 0..HEADER_FUZZ_ITERATIONS {
        let sample = match rng.next_usize(10) {
            0..=1 => random_bytes(&mut rng),
            2..=4 => mutate_valid_bytes(&mut rng),
            _ => structured_mutation(&mut rng),
        };
        match parse_and_verify_header_line(&sample) {
            Ok(header) => {
                assert_independent_valid_header(&sample);
                assert_eq!(header, expected);
                accepted += 1;
            }
            Err(err) => {
                assert_ne!(err.kind(), HeaderErrorKind::IoError);
                *hits.entry(err.kind()).or_insert(0) += 1;
            }
        }
    }

    assert!(accepted > 0, "expected at least one accepted valid sample");
    for kind in ALL_REJECTION_KINDS
        .iter()
        .copied()
        .filter(|k| k.is_parse_rejection())
    {
        let count = hits.get(&kind).copied().unwrap_or(0);
        assert!(
            count >= 1,
            "deterministic fuzzing failed to hit rejection kind {kind:?}"
        );
    }
}
