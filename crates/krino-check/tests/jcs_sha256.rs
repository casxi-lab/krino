#![forbid(unsafe_code)]

//! Tests for FIPS 180-4 SHA-256 and RFC 8785 (JCS) canonical JSON subset,
//! including the checked-in cross-crate golden vector suite.

use std::collections::BTreeSet;
use std::fs;
use std::path::Path;

use krino_check::jcs::{
    JCS_MAX_SAFE_INT, JCS_MIN_SAFE_INT, JcsErrorKind, canonicalize_json_bytes, canonicalize_value,
    verify_canonical_jcs_bytes,
};
use krino_check::json::{JsonValue, parse_json};
use krino_check::sha256::{Digest, DigestParseError, Sha256, sha256};

const GOLDEN_VECTORS_SHA256: &str =
    "5957c9823a985522ad3cf05ac130e3abb38cf217fde78dcabbc65c5673f36a73";

#[test]
fn sha256_matches_nist_fips_180_4_vectors_and_streaming_chunks() {
    let vectors: &[(&[u8], &str)] = &[
        (
            b"",
            "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855",
        ),
        (
            b"abc",
            "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad",
        ),
        (
            b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq",
            "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1",
        ),
        (
            b"abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmnhijklmno\
              ijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu",
            "cf5b16a778af8380036ce59e7b0492370b249b11e8f07a51afac45037afee9d1",
        ),
    ];
    for &(input, expected_hex) in vectors {
        let digest = sha256(input);
        assert_eq!(digest.to_hex(), expected_hex);
        assert_eq!(format!("{digest}"), expected_hex);
        assert_eq!(Digest::from_hex(expected_hex).unwrap(), digest);

        // Streaming chunk equivalence across block-boundary-sensitive sizes.
        for chunk_size in [1, 3, 7, 55, 56, 57, 63, 64, 65, 128] {
            let mut hasher = Sha256::new();
            for chunk in input.chunks(chunk_size) {
                hasher.update(chunk);
            }
            assert_eq!(hasher.finalize(), digest, "chunk size {chunk_size}");
        }
    }

    // One million 'a' bytes (NIST FIPS 180-4 long message vector).
    let mut million = Sha256::new();
    let block = [b'a'; 1000];
    for _ in 0..1000 {
        million.update(&block);
    }
    assert_eq!(
        million.finalize().to_hex(),
        "cdc76e5c9914fb9281a1c7e284d73e67f1809a48a497200e046d39ccc7112cd0"
    );

    // Padding-boundary known-answer vectors for repeated 'a' (55, 56, 64 bytes).
    let boundary_vectors: &[(&[u8], &str)] = &[
        (
            &[b'a'; 55],
            "9f4390f8d30c2dd92ec9f095b65e2b9ae9b0a925a5258e241c9f1e910f734318",
        ),
        (
            &[b'a'; 56],
            "b35439a4ac6f0948b6d6f9e3c6af0f5f590ce20f1bde7090ef7970686ec6738a",
        ),
        (
            &[b'a'; 64],
            "ffe054fe7ae0cb6dc65c3af9b61d5209f439851db43d0ba5997337df154668eb",
        ),
    ];
    for &(input, expected_hex) in boundary_vectors {
        assert_eq!(sha256(input).to_hex(), expected_hex, "len={}", input.len());
    }
}

#[test]
fn digest_from_hex_enforces_exact_64_lowercase_hex_digits() {
    let valid = "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef";
    let d = Digest::from_hex(valid).unwrap();
    assert_eq!(d.to_hex(), valid);
    assert_eq!(Digest::new(*d.as_bytes()), d);

    assert_eq!(
        Digest::from_hex(&valid[..63]),
        Err(DigestParseError::InvalidLength(63))
    );
    assert_eq!(
        Digest::from_hex(&format!("{valid}0")),
        Err(DigestParseError::InvalidLength(65))
    );
    let upper = valid.replace('a', "A");
    assert_eq!(
        Digest::from_hex(&upper),
        Err(DigestParseError::InvalidHexByte {
            index: 10,
            byte: b'A',
        })
    );
    let non_hex = valid.replace('f', "g");
    assert_eq!(
        Digest::from_hex(&non_hex),
        Err(DigestParseError::InvalidHexByte {
            index: 15,
            byte: b'g',
        })
    );
}

#[test]
fn shared_jcs_golden_vectors_match_byte_for_byte() {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("../test-vectors/canonical-json.json");
    let raw =
        fs::read(&path).unwrap_or_else(|err| panic!("failed to read {}: {err}", path.display()));
    assert_eq!(
        sha256(&raw).to_hex(),
        GOLDEN_VECTORS_SHA256,
        "shared canonical-json.json SHA-256 drifted"
    );

    let text = std::str::from_utf8(&raw).expect("golden vectors are UTF-8");
    let JsonValue::Array(cases) = parse_json(text, 32).expect("parse golden vectors") else {
        panic!("golden vectors root must be JSON array");
    };
    assert_eq!(cases.len(), 12);

    let mut valid_count = 0usize;
    let mut invalid_count = 0usize;
    for case in cases {
        let JsonValue::Object(mut obj) = case else {
            panic!("vector entry must be object");
        };
        let JsonValue::String(name) = obj.remove("name").unwrap() else {
            panic!("vector name must be string");
        };
        let value = obj.remove("value").unwrap();
        if matches!(obj.get("error"), Some(JsonValue::Bool(true))) {
            invalid_count += 1;
            let JsonValue::String(reason) = obj.remove("reason").unwrap() else {
                panic!("invalid vector {name:?} missing reason");
            };
            let expected_kind = match reason.as_str() {
                "non-ascii key" => JcsErrorKind::NonAsciiKey,
                "non-integer number" => JcsErrorKind::NonIntegerNumber,
                "integer out of safe range" => JcsErrorKind::IntegerOutOfRange,
                other => panic!("unexpected vector reason {other:?}"),
            };
            let err = canonicalize_value(&value).unwrap_err();
            assert_eq!(err.kind(), expected_kind, "vector {name:?}");
        } else {
            valid_count += 1;
            let JsonValue::String(expected_jcs) = obj.remove("jcs").unwrap() else {
                panic!("valid vector {name:?} missing jcs");
            };
            let JsonValue::String(expected_sha) = obj.remove("sha256").unwrap() else {
                panic!("valid vector {name:?} missing sha256");
            };
            let actual_jcs = canonicalize_value(&value)
                .unwrap_or_else(|err| panic!("vector {name:?} failed: {err}"));
            assert_eq!(actual_jcs, expected_jcs, "jcs mismatch for {name:?}");
            assert_eq!(
                sha256(actual_jcs.as_bytes()).to_hex(),
                expected_sha,
                "sha256 mismatch for {name:?}"
            );

            let (canon2, digest2) = canonicalize_json_bytes(expected_jcs.as_bytes()).unwrap();
            assert_eq!(canon2, expected_jcs);
            assert_eq!(digest2.to_hex(), expected_sha);

            let (verified_val, verified_digest) =
                verify_canonical_jcs_bytes(expected_jcs.as_bytes()).unwrap();
            assert_eq!(verified_val, value, "round-trip value for {name:?}");
            assert_eq!(verified_digest.to_hex(), expected_sha);
        }
    }
    assert_eq!(valid_count, 7);
    assert_eq!(invalid_count, 5);
}

#[test]
fn verify_canonical_jcs_bytes_rejects_every_non_canonical_form() {
    assert_eq!(JCS_MAX_SAFE_INT, 9_007_199_254_740_991);
    assert_eq!(JCS_MIN_SAFE_INT, -9_007_199_254_740_991);

    let cases: &[(&[u8], JcsErrorKind)] = &[
        // Duplicate keys (literal and Unicode-escaped).
        (br#"{"a":1,"a":1}"#, JcsErrorKind::InvalidJson),
        (br#"{"a":1,"\u0061":1}"#, JcsErrorKind::InvalidJson),
        // Unsorted keys.
        (br#"{"b":1,"a":2}"#, JcsErrorKind::NotCanonical),
        // Extra whitespace and trailing LF.
        (br#"{"a": 1}"#, JcsErrorKind::NotCanonical),
        (br#" {"a":1}"#, JcsErrorKind::NotCanonical),
        (br#"{"a":1} "#, JcsErrorKind::NotCanonical),
        (b"{\"a\":1}\n", JcsErrorKind::NotCanonical),
        // Unnecessary string/key escapes.
        (br#"{"\u0061":1}"#, JcsErrorKind::NotCanonical),
        (br#"{"a":"\u0061"}"#, JcsErrorKind::NotCanonical),
        (br#"{"a":"\/"}"#, JcsErrorKind::NotCanonical),
        (br#"{"a":"\u000A"}"#, JcsErrorKind::NotCanonical),
        (br#"{"a":"\u001F"}"#, JcsErrorKind::NotCanonical),
        // Disallowed numbers.
        (br#"{"a":1.0}"#, JcsErrorKind::NonIntegerNumber),
        (br#"{"a":1e2}"#, JcsErrorKind::NonIntegerNumber),
        (br#"{"a":1E0}"#, JcsErrorKind::NonIntegerNumber),
        (br#"{"a":-0}"#, JcsErrorKind::NegativeZero),
        (
            br#"{"a":9007199254740992}"#,
            JcsErrorKind::IntegerOutOfRange,
        ),
        (
            br#"{"a":-9007199254740992}"#,
            JcsErrorKind::IntegerOutOfRange,
        ),
        (
            br#"{"a":99999999999999999999999999}"#,
            JcsErrorKind::IntegerOutOfRange,
        ),
        // Non-ASCII object keys.
        ("{\"é\":1}".as_bytes(), JcsErrorKind::NonAsciiKey),
        // Framing, encoding, BOM, CR, trailing tokens, escapes, surrogates.
        (b"{\"a\":1}\r\n", JcsErrorKind::InvalidJson),
        (b"\xEF\xBB\xBF{\"a\":1}", JcsErrorKind::InvalidJson),
        (b"\xff\xfe", JcsErrorKind::InvalidJson),
        (br#"{"a":1}{}"#, JcsErrorKind::InvalidJson),
        (br#"{"a":"\uD800"}"#, JcsErrorKind::InvalidJson),
        (br#"{"a":"\x41"}"#, JcsErrorKind::InvalidJson),
    ];

    let mut hit = BTreeSet::new();
    for &(input, expected) in cases {
        let err = verify_canonical_jcs_bytes(input).unwrap_err();
        assert_eq!(
            err.kind(),
            expected,
            "for input {:?}",
            String::from_utf8_lossy(input)
        );
        hit.insert(err.kind());
    }

    // Direct canonicalize_value negatives: malformed leading-zero number & depth-33 nesting.
    let err_num = canonicalize_value(&JsonValue::Number("01".into())).unwrap_err();
    assert_eq!(err_num.kind(), JcsErrorKind::InvalidJson);
    hit.insert(err_num.kind());

    let mut nested = JsonValue::Null;
    for _ in 0..33 {
        nested = JsonValue::Array(vec![nested]);
    }
    let err_depth = canonicalize_value(&nested).unwrap_err();
    assert_eq!(err_depth.kind(), JcsErrorKind::InvalidJson);
    hit.insert(err_depth.kind());

    // Depth > 32 rejected via raw bytes; exact depth 32 accepted.
    let too_deep = format!("{}0{}", "[".repeat(33), "]".repeat(33));
    assert_eq!(
        verify_canonical_jcs_bytes(too_deep.as_bytes())
            .unwrap_err()
            .kind(),
        JcsErrorKind::InvalidJson
    );
    let exact_deep = format!("{}0{}", "[".repeat(32), "]".repeat(32));
    assert!(verify_canonical_jcs_bytes(exact_deep.as_bytes()).is_ok());

    let all_kinds = BTreeSet::from([
        JcsErrorKind::InvalidJson,
        JcsErrorKind::NonAsciiKey,
        JcsErrorKind::NonIntegerNumber,
        JcsErrorKind::NegativeZero,
        JcsErrorKind::IntegerOutOfRange,
        JcsErrorKind::NotCanonical,
    ]);
    assert_eq!(hit, all_kinds, "every JcsErrorKind variant must be covered");

    // canonicalize_json_bytes normalizes unsorted keys and extra whitespace.
    let (canon, digest) =
        canonicalize_json_bytes(b" { \"b\" : 1 , \"a\" : [ 2 , 3 ] } \n").unwrap();
    assert_eq!(canon, "{\"a\":[2,3],\"b\":1}");
    assert_eq!(digest, sha256(b"{\"a\":[2,3],\"b\":1}"));
}
