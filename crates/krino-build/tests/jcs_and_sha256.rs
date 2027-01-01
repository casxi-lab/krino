//! Golden vector tests for RFC 8785 (JCS) canonical JSON and pure-Rust SHA-256.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::fs;
use std::path::Path;

use krino_build::{
    FileHashError, JcsError, JsonValue, LenientJson, MAX_SAFE_INT, MIN_SAFE_INT, Sha256,
    canonicalize_jcs, jcs_sha256_hex, parse_json_lenient, parse_strict_jcs_json, sha256_hex,
    sha256_regular_file_bounded,
};
use krino_job::HandoffDir;

/// Advances `i` past a JSON string literal starting at `bytes[i] == b'"'`,
/// returning the index immediately after the closing quote.
fn skip_json_string(bytes: &[u8], mut i: usize) -> usize {
    assert_eq!(bytes[i], b'"');
    i += 1;
    while i < bytes.len() {
        match bytes[i] {
            b'\\' => i += 2,
            b'"' => return i + 1,
            _ => i += 1,
        }
    }
    panic!("unterminated JSON string in test vector fixture");
}

/// Advances `i` past a single JSON value starting at `bytes[i]`, returning the
/// index immediately after that value.
fn skip_json_value(bytes: &[u8], mut i: usize) -> usize {
    match bytes[i] {
        b'"' => skip_json_string(bytes, i),
        b'{' | b'[' => {
            let mut depth = 0usize;
            while i < bytes.len() {
                match bytes[i] {
                    b'"' => i = skip_json_string(bytes, i),
                    b'{' | b'[' => {
                        depth += 1;
                        i += 1;
                    }
                    b'}' | b']' => {
                        depth -= 1;
                        i += 1;
                        if depth == 0 {
                            return i;
                        }
                    }
                    _ => i += 1,
                }
            }
            panic!("unterminated JSON container in test vector fixture");
        }
        _ => {
            while i < bytes.len()
                && !matches!(bytes[i], b',' | b'}' | b']' | b' ' | b'\t' | b'\r' | b'\n')
            {
                i += 1;
            }
            i
        }
    }
}

/// Independently slices every raw `"value": <json>` substring directly from the
/// top-level JSON array in `canonical-json.json` without parsing into a sorted
/// map, preserving original unsorted object key order, whitespace, and escapes.
fn extract_raw_value_slices(doc: &str) -> Vec<&str> {
    let bytes = doc.as_bytes();
    let mut out = Vec::new();
    let mut i = 0usize;
    let mut depth = 0usize;
    while i < bytes.len() {
        match bytes[i] {
            b'{' | b'[' => {
                depth += 1;
                i += 1;
            }
            b'}' | b']' => {
                depth -= 1;
                i += 1;
            }
            b'"' => {
                let end = skip_json_string(bytes, i);
                let is_value_key = depth == 2 && &doc[i..end] == "\"value\"";
                i = end;
                if is_value_key {
                    while i < bytes.len() && bytes[i].is_ascii_whitespace() {
                        i += 1;
                    }
                    if bytes.get(i) == Some(&b':') {
                        i += 1;
                        while i < bytes.len() && bytes[i].is_ascii_whitespace() {
                            i += 1;
                        }
                        let val_end = skip_json_value(bytes, i);
                        out.push(&doc[i..val_end]);
                        i = val_end;
                    }
                }
            }
            _ => i += 1,
        }
    }
    out
}

#[test]
fn canonical_json_golden_vectors_match_bytes_sha256_and_errors() {
    let vector_path =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../test-vectors/canonical-json.json");
    let raw = fs::read_to_string(&vector_path).expect("read canonical-json.json");
    let raw_values = extract_raw_value_slices(&raw);
    let root = parse_json_lenient(&raw).expect("parse golden vectors metadata");
    let cases = root.as_array().expect("top-level JSON array");
    assert_eq!(cases.len(), 12, "expected 12 golden vectors");
    assert_eq!(
        raw_values.len(),
        cases.len(),
        "raw value slice count must match vector count"
    );

    // Verify raw slice preserves original unsorted key order from canonical-json.json.
    let first_raw = raw_values[0];
    assert!(
        first_raw.find("\"9\"").expect("\"9\"") < first_raw.find("\"10\"").expect("\"10\""),
        "raw slice must preserve unsorted key order: {first_raw}"
    );
    assert!(
        first_raw.find("\"b\"").expect("\"b\"") < first_raw.find("\"a\"").expect("\"a\""),
        "raw slice must preserve unsorted key order: {first_raw}"
    );

    let mut valid_count = 0usize;
    let mut error_count = 0usize;

    for (case, raw_value) in cases.iter().zip(raw_values.iter()) {
        let name = case
            .get("name")
            .and_then(LenientJson::as_str)
            .expect("vector name");

        let is_error = case
            .get("error")
            .and_then(LenientJson::as_bool)
            .unwrap_or(false);
        if is_error {
            error_count += 1;
            let reason = case
                .get("reason")
                .and_then(LenientJson::as_str)
                .expect("error reason");
            let err = match parse_strict_jcs_json(raw_value) {
                Err(e) => e,
                Ok(v) => panic!("vector '{name}' must be rejected, got {v:?}"),
            };
            match reason {
                "non-ascii key" => assert!(
                    matches!(err, JcsError::NonAsciiKey(_)),
                    "vector '{name}' expected NonAsciiKey, got {err:?}"
                ),
                "non-integer number" => assert_eq!(
                    err,
                    JcsError::NonIntegerNumber,
                    "vector '{name}' expected NonIntegerNumber"
                ),
                "integer out of safe range" => assert_eq!(
                    err,
                    JcsError::IntegerOutOfSafeRange,
                    "vector '{name}' expected IntegerOutOfSafeRange"
                ),
                other => panic!("unexpected vector reason '{other}' in '{name}'"),
            }
        } else {
            valid_count += 1;
            let expected_jcs = case
                .get("jcs")
                .and_then(LenientJson::as_str)
                .expect("expected jcs");
            let expected_sha = case
                .get("sha256")
                .and_then(LenientJson::as_str)
                .expect("expected sha256");

            let parsed = parse_strict_jcs_json(raw_value)
                .unwrap_or_else(|e| panic!("vector '{name}' must parse: {e}"));
            let jcs_bytes = canonicalize_jcs(&parsed)
                .unwrap_or_else(|e| panic!("vector '{name}' must canonicalize: {e}"));
            assert_eq!(
                String::from_utf8(jcs_bytes).expect("utf-8 jcs"),
                expected_jcs,
                "JCS mismatch for '{name}'"
            );
            let digest = jcs_sha256_hex(&parsed).expect("digest");
            assert_eq!(digest, expected_sha, "SHA-256 mismatch for '{name}'");
        }
    }

    assert_eq!(valid_count, 7);
    assert_eq!(error_count, 5);
}

#[test]
fn serializer_rejects_direct_invalid_values_and_strict_parser_negative_cases() {
    let mut bad_key = BTreeMap::new();
    bad_key.insert("é".to_owned(), JsonValue::Int(1));
    assert_eq!(
        canonicalize_jcs(&JsonValue::Object(bad_key)),
        Err(JcsError::NonAsciiKey("é".to_owned()))
    );
    assert_eq!(
        canonicalize_jcs(&JsonValue::Int(MAX_SAFE_INT + 1)),
        Err(JcsError::IntegerOutOfSafeRange)
    );
    assert_eq!(
        canonicalize_jcs(&JsonValue::Int(MIN_SAFE_INT - 1)),
        Err(JcsError::IntegerOutOfSafeRange)
    );
    assert_eq!(
        parse_strict_jcs_json(r#"{"a":1,"a":2}"#),
        Err(JcsError::DuplicateKey("a".to_owned()))
    );

    let parsed = parse_strict_jcs_json(r#"{"s":"\uD834\uDD1E"}"#).expect("surrogate pair");
    let jcs = String::from_utf8(canonicalize_jcs(&parsed).expect("jcs")).expect("utf-8");
    assert_eq!(jcs, "{\"s\":\"𝄞\"}");

    // Independent negative parser cases.
    assert!(matches!(
        parse_strict_jcs_json(r#"{"a":1,}"#),
        Err(JcsError::InvalidJson(_))
    ));
    assert!(matches!(
        parse_strict_jcs_json("\"a\x01b\""),
        Err(JcsError::InvalidJson(_))
    ));
    assert!(matches!(
        parse_strict_jcs_json(r#""\uD800""#),
        Err(JcsError::InvalidJson(_))
    ));
    assert!(matches!(
        parse_strict_jcs_json(r#""\uDC00""#),
        Err(JcsError::InvalidJson(_))
    ));
    for bad_u in [r#""\u+041""#, r#""\u-041""#, r#""\u004g""#, r#""\u041""#] {
        assert!(
            matches!(parse_strict_jcs_json(bad_u), Err(JcsError::InvalidJson(_))),
            "strict parser must reject {bad_u}"
        );
        assert!(
            matches!(parse_json_lenient(bad_u), Err(JcsError::InvalidJson(_))),
            "lenient parser must reject {bad_u}"
        );
    }
    assert_eq!(
        parse_strict_jcs_json("1.0"),
        Err(JcsError::NonIntegerNumber)
    );
    assert_eq!(
        parse_strict_jcs_json("1e2"),
        Err(JcsError::NonIntegerNumber)
    );
    assert!(matches!(
        parse_strict_jcs_json("01"),
        Err(JcsError::InvalidJson(_))
    ));
    let deep = format!("{}{}", "[".repeat(130), "]".repeat(130));
    assert!(matches!(
        parse_strict_jcs_json(&deep),
        Err(JcsError::InvalidJson(_))
    ));
    assert!(matches!(
        parse_strict_jcs_json("{} true"),
        Err(JcsError::InvalidJson(_))
    ));
}

#[test]
fn sha256_nist_vectors_streaming_and_bounded_file_checks() {
    assert_eq!(
        sha256_hex(b""),
        "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
    );
    assert_eq!(
        sha256_hex(b"abc"),
        "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
    );
    assert_eq!(
        sha256_hex(b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq"),
        "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"
    );
    assert_eq!(
        sha256_hex(
            b"abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmnhijklmnoijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu"
        ),
        "cf5b16a778af8380036ce59e7b0492370b249b11e8f07a51afac45037afee9d1"
    );
    assert_eq!(
        sha256_hex(&[b'a'; 55]),
        "9f4390f8d30c2dd92ec9f095b65e2b9ae9b0a925a5258e241c9f1e910f734318"
    );
    assert_eq!(
        sha256_hex(&[b'a'; 56]),
        "b35439a4ac6f0948b6d6f9e3c6af0f5f590ce20f1bde7090ef7970686ec6738a"
    );
    let mut million = Sha256::new();
    for _ in 0..1000 {
        million.update(&[b'a'; 1000]);
    }
    assert_eq!(
        million.finalize_hex(),
        "cdc76e5c9914fb9281a1c7e284d73e67f1809a48a497200e046d39ccc7112cd0"
    );

    let payload: Vec<u8> = (0..10_000u32).map(|i| (i % 251) as u8).collect();
    let expected = sha256_hex(&payload);
    for chunk_size in [1usize, 7, 63, 64, 65, 128, 1024] {
        let mut hasher = Sha256::new();
        for chunk in payload.chunks(chunk_size) {
            hasher.update(chunk);
        }
        assert_eq!(
            hasher.finalize_hex(),
            expected,
            "chunk size {chunk_size} mismatch"
        );
    }

    let mut dir = HandoffDir::new("sha256-bounded").expect("handoff dir");
    let file_path = dir.path().join("sample.bin");
    fs::write(&file_path, b"krino-hash-payload").expect("write file");

    let (len, digest) =
        sha256_regular_file_bounded(&file_path, 18).expect("exact limit must succeed");
    assert_eq!(len, 18);
    assert_eq!(digest, sha256_hex(b"krino-hash-payload"));

    assert!(matches!(
        sha256_regular_file_bounded(&file_path, 17),
        Err(FileHashError::TooLarge {
            actual: 18,
            limit: 17,
            ..
        })
    ));
    assert!(matches!(
        sha256_regular_file_bounded(dir.path(), 1024),
        Err(FileHashError::NotRegularFile(_))
    ));

    #[cfg(unix)]
    {
        let link_path = dir.path().join("sample.link");
        std::os::unix::fs::symlink(&file_path, &link_path).expect("symlink");
        assert!(matches!(
            sha256_regular_file_bounded(&link_path, 1024),
            Err(FileHashError::NotRegularFile(_))
        ));
    }

    dir.cleanup().expect("cleanup");
}
