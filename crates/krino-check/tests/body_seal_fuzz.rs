#![forbid(unsafe_code)]

//! Deterministic fixed-seed fuzz tests for format 3.1.0 export body streaming
//! validation and `krino.seal/0` single-byte tampering, plus pure-safe single-line
//! `JsonValue` memory profiling.

use std::collections::BTreeMap;
use std::fs;
use std::io::{self, BufRead, BufReader, Cursor, Read};
use std::mem::size_of;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use krino_check::export::{
    ALL_EXPORT_ERROR_KINDS, ExportErrorKind, ExportLimits, validate_export_stream,
};
use krino_check::header::HeaderErrorKind;
use krino_check::jcs::JcsErrorKind;
use krino_check::json::{JsonValue, parse_json_line};
use krino_check::seal::{
    MAX_MANIFEST_BYTES, OLEAN_MAGIC, RewriteSpan, SealBundleRequest, SealErrorKind, SealManifest,
    open_for_check, seal_export_bundle,
};
use krino_check::sha256::{Digest, sha256};
use krino_check::whitelist::{
    EXPORTER_NAME, EXPORTER_VERSION, FORMAT_VERSION, LEAN_GITHASH, LEAN_VERSION,
};

const BODY_FUZZ_SEED: u64 = 0x4B52_494E_4F5F_4244;
const BODY_FUZZ_ITERATIONS: usize = 4_096;
const SEAL_FUZZ_SEED: u64 = 0x4B52_494E_4F5F_534C;
const SEAL_FUZZ_RANDOM_ITERATIONS: usize = 256;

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

struct TempDir(PathBuf);

impl TempDir {
    fn new(prefix: &str) -> Self {
        static COUNTER: AtomicU64 = AtomicU64::new(0);
        let pid = std::process::id();
        for _ in 0..1024 {
            let seq = COUNTER.fetch_add(1, Ordering::Relaxed);
            let p = std::env::temp_dir().join(format!("{prefix}-{pid}-{seq}"));
            match fs::create_dir(&p) {
                Ok(()) => return Self(p),
                Err(e) if e.kind() == io::ErrorKind::AlreadyExists => continue,
                Err(e) => panic!("failed to create temp dir {}: {e}", p.display()),
            }
        }
        panic!("failed to allocate unique temp dir");
    }
    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

struct FailingReader {
    prefix: Vec<u8>,
    pos: usize,
}

impl Read for FailingReader {
    fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
        if self.pos < self.prefix.len() {
            let n = (self.prefix.len() - self.pos).min(buf.len());
            buf[..n].copy_from_slice(&self.prefix[self.pos..self.pos + n]);
            self.pos += n;
            Ok(n)
        } else {
            Err(io::Error::other("injected read failure"))
        }
    }
}

impl BufRead for FailingReader {
    fn fill_buf(&mut self) -> io::Result<&[u8]> {
        if self.pos < self.prefix.len() {
            Ok(&self.prefix[self.pos..])
        } else {
            Err(io::Error::other("injected fill_buf failure"))
        }
    }
    fn consume(&mut self, amt: usize) {
        self.pos = (self.pos + amt).min(self.prefix.len());
    }
}

fn pinned_header_line() -> String {
    format!(
        "{{\"meta\":{{\"exporter\":{{\"name\":\"{EXPORTER_NAME}\",\"version\":\"{EXPORTER_VERSION}\"}},\
         \"format\":{{\"version\":\"{FORMAT_VERSION}\"}},\
         \"lean\":{{\"version\":\"{LEAN_VERSION}\",\"githash\":\"{LEAN_GITHASH}\"}}}}}}\n"
    )
}

fn valid_export_template(variant: usize) -> Vec<u8> {
    let hdr = pinned_header_line();
    match variant % 3 {
        0 => format!(
            "{hdr}\
             {{\"in\":1,\"str\":{{\"pre\":0,\"str\":\"T\"}}}}\n\
             {{\"ie\":0,\"sort\":0}}\n\
             {{\"axiom\":{{\"name\":1,\"levelParams\":[],\"type\":0,\"isUnsafe\":false}}}}\n"
        )
        .into_bytes(),
        1 => format!(
            "{hdr}\
             {{\"in\":1,\"str\":{{\"pre\":0,\"str\":\"Nat\"}}}}\n\
             {{\"in\":2,\"str\":{{\"pre\":0,\"str\":\"T\"}}}}\n\
             {{\"ie\":0,\"sort\":0}}\n\
             {{\"ie\":1,\"const\":{{\"name\":1,\"us\":[]}}}}\n\
             {{\"ie\":2,\"natVal\":\"7\"}}\n\
             {{\"axiom\":{{\"name\":1,\"levelParams\":[],\"type\":0,\"isUnsafe\":false}}}}\n\
             {{\"def\":{{\"name\":2,\"levelParams\":[],\"type\":1,\"value\":2,\"hints\":\"opaque\",\"safety\":\"safe\",\"all\":[2]}}}}\n"
        )
        .into_bytes(),
        _ => format!(
            "{hdr}\
             {{\"in\":1,\"str\":{{\"pre\":0,\"str\":\"P\"}}}}\n\
             {{\"in\":2,\"str\":{{\"pre\":0,\"str\":\"T\"}}}}\n\
             {{\"il\":1,\"succ\":0}}\n\
             {{\"ie\":0,\"sort\":1}}\n\
             {{\"ie\":1,\"const\":{{\"name\":1,\"us\":[]}}}}\n\
             {{\"axiom\":{{\"name\":1,\"levelParams\":[],\"type\":0,\"isUnsafe\":false}}}}\n\
             {{\"thm\":{{\"name\":2,\"levelParams\":[],\"type\":1,\"value\":1,\"all\":[2]}}}}\n"
        )
        .into_bytes(),
    }
}

fn assert_independent_export_framing(raw: &[u8], expected_lines: u64, expected_bytes: u64) {
    assert_eq!(raw.len() as u64, expected_bytes);
    assert!(raw.ends_with(b"\n"), "accepted export must end with LF");
    assert!(!raw.contains(&b'\r'), "accepted export must not contain CR");
    let text = std::str::from_utf8(raw).expect("accepted export must be valid UTF-8");
    let lines: Vec<&str> = text.split('\n').collect();
    // Trailing '\n' yields one empty trailing element.
    assert_eq!((lines.len() - 1) as u64, expected_lines);
    assert!(expected_lines >= 2);
    for l in &lines[..lines.len() - 1] {
        assert!(!l.trim().is_empty(), "accepted export contains blank line");
    }
}

fn mutate_export_sample(rng: &mut SplitMix64) -> (Vec<u8>, Vec<&'static str>, ExportLimits) {
    let hdr = pinned_header_line();
    let default_lim = ExportLimits {
        max_line_bytes: 2048,
        max_total_bytes: 8192,
    };
    let mut base = valid_export_template(rng.next_usize(3));
    let bucket = rng.next_usize(24);
    match bucket {
        0 => (base, vec!["T"], default_lim),
        1 => {
            // Completely random bytes (bounded length).
            let len = rng.next_usize(512);
            let bytes = (0..len).map(|_| rng.next_byte()).collect();
            (bytes, vec!["T"], default_lim)
        }
        2 => {
            // Random single or multi-byte flip in body.
            let nl = base.iter().position(|&b| b == b'\n').unwrap_or(0);
            if nl + 1 < base.len() {
                let flips = 1 + rng.next_usize(3);
                for _ in 0..flips {
                    let pos = nl + 1 + rng.next_usize(base.len() - nl - 1);
                    base[pos] ^= 1u8 << rng.next_usize(8);
                }
            }
            (base, vec!["T"], default_lim)
        }
        3 => {
            // Truncate at random position.
            let cut = rng.next_usize(base.len().max(1));
            base.truncate(cut);
            (base, vec!["T"], default_lim)
        }
        4 => (base, vec![], default_lim),
        5 => (base, vec!["Bad\x07Name"], default_lim),
        6 => (base, vec!["T", "T"], default_lim),
        7 => (
            base,
            vec!["T"],
            ExportLimits {
                max_line_bytes: 2048,
                max_total_bytes: (hdr.len() + 10) as u64,
            },
        ),
        8 => {
            let long_line = format!(
                "{hdr}{{\"in\":1,\"str\":{{\"pre\":0,\"str\":\"{}\"}}}}\n",
                "a".repeat(256)
            );
            (
                long_line.into_bytes(),
                vec!["T"],
                ExportLimits {
                    max_line_bytes: 128,
                    max_total_bytes: 8192,
                },
            )
        }
        9 => {
            base.pop(); // strip trailing LF
            (base, vec!["T"], default_lim)
        }
        10 => {
            let nl = base.iter().position(|&b| b == b'\n').unwrap();
            base.insert(nl + 2, b'\r');
            (base, vec!["T"], default_lim)
        }
        11 => {
            let nl = base.iter().position(|&b| b == b'\n').unwrap();
            base.insert(nl + 2, 0xFF);
            (base, vec!["T"], default_lim)
        }
        12 => {
            let s = format!("{hdr}   \n");
            (s.into_bytes(), vec!["T"], default_lim)
        }
        13 => {
            let s = format!("{hdr}{{not json}}\n");
            (s.into_bytes(), vec!["T"], default_lim)
        }
        14 => {
            let s = format!("{hdr}{{\"in\":1,\"str\":{{\"pre\":0,\"str\":\"\\q\"}}}}\n");
            (s.into_bytes(), vec!["T"], default_lim)
        }
        15 => {
            let s = format!("{hdr}{{\"in\":1,\"str\":{{\"pre\":0,\"str\":\"\\uD800\"}}}}\n");
            (s.into_bytes(), vec!["T"], default_lim)
        }
        16 => {
            let deep = format!("{hdr}{}{}\n", "[".repeat(40), "]".repeat(40));
            (deep.into_bytes(), vec!["T"], default_lim)
        }
        17 => {
            let s = format!("{hdr}{{\"in\":1,\"str\":{{\"pre\":0,\"str\":\"T\"}}}} {{}}\n");
            (s.into_bytes(), vec!["T"], default_lim)
        }
        18 => {
            let s = format!("{hdr}[1,2,3]\n");
            (s.into_bytes(), vec!["T"], default_lim)
        }
        19 => {
            let s = format!("{hdr}{{\"in\":1,\"in\":1}}\n");
            (s.into_bytes(), vec!["T"], default_lim)
        }
        20 => {
            let s = format!("{hdr}{hdr}");
            (s.into_bytes(), vec!["T"], default_lim)
        }
        21 => {
            let s = format!("{hdr}{{\"unknownRecord\":1}}\n");
            (s.into_bytes(), vec!["T"], default_lim)
        }
        22 => {
            // Structured schema/closure/safety/index/target mutations.
            let sub = rng.next_usize(9);
            let s = match sub {
                0 => format!("{hdr}{{\"in\":1,\"str\":123}}\n"),
                1 => format!(
                    "{hdr}{{\"in\":1,\"str\":{{\"pre\":0,\"str\":\"A\"}}}}\n\
                     {{\"in\":1,\"str\":{{\"pre\":0,\"str\":\"B\"}}}}\n"
                ),
                2 => format!("{hdr}{{\"in\":2,\"str\":{{\"pre\":0,\"str\":\"A\"}}}}\n"),
                3 => format!("{hdr}{{\"ie\":0,\"sort\":99}}\n"),
                4 => {
                    format!("{hdr}{{\"ie\":0,\"sort\":0}}\n{{\"ie\":1,\"mdata\":{{\"expr\":0}}}}\n")
                }
                5 => format!(
                    "{hdr}{{\"in\":1,\"str\":{{\"pre\":0,\"str\":\"T\"}}}}\n\
                     {{\"ie\":0,\"sort\":0}}\n\
                     {{\"axiom\":{{\"name\":1,\"levelParams\":[],\"type\":0,\"isUnsafe\":true}}}}\n"
                ),
                6 => format!(
                    "{hdr}{{\"in\":1,\"str\":{{\"pre\":0,\"str\":\"T\"}}}}\n\
                     {{\"ie\":0,\"sort\":0}}\n\
                     {{\"axiom\":{{\"name\":1,\"levelParams\":[],\"type\":0,\"isUnsafe\":false}}}}\n\
                     {{\"axiom\":{{\"name\":1,\"levelParams\":[],\"type\":0,\"isUnsafe\":false}}}}\n"
                ),
                7 => format!(
                    "{hdr}{{\"in\":1,\"str\":{{\"pre\":0,\"str\":\"U\"}}}}\n\
                     {{\"in\":2,\"str\":{{\"pre\":0,\"str\":\"T\"}}}}\n\
                     {{\"ie\":0,\"const\":{{\"name\":1,\"us\":[]}}}}\n\
                     {{\"axiom\":{{\"name\":2,\"levelParams\":[],\"type\":0,\"isUnsafe\":false}}}}\n"
                ),
                _ => format!("{hdr}{{\"in\":1,\"str\":{{\"pre\":0,\"str\":\"T\"}}}}\n"),
            };
            (s.into_bytes(), vec!["T"], default_lim)
        }
        _ => {
            // Valid export with missing target OR header mutations covering all HeaderErrorKinds.
            let h = rng.next_usize(22);
            if h == 0 {
                return (base, vec!["OtherTarget"], default_lim);
            }
            let bad_hdr = match h {
                1 => Vec::new(),
                2 => format!("{}\n", " ".repeat(4096)).into_bytes(),
                3 => b"{\"meta\":{}}".to_vec(),
                4 => format!("{}\r\n", hdr.trim_end()).into_bytes(),
                5 => vec![0xFF, b'\n'],
                6 => b"   \t\n".to_vec(),
                7 => b"{bad}\n".to_vec(),
                8 => b"{\"meta\":\"\\x\"}\n".to_vec(),
                9 => b"{\"meta\":\"\\uD800\"}\n".to_vec(),
                10 => format!("{}{}\n", "[".repeat(12), "]".repeat(12)).into_bytes(),
                11 => format!("{} {{}}\n", hdr.trim_end()).into_bytes(),
                12 => b"[]\n".to_vec(),
                13 => b"{\"meta\":{},\"meta\":{}}\n".to_vec(),
                14 => b"{\"other\":1}\n".to_vec(),
                15 => b"{\"meta\":{}}\n".to_vec(),
                16 => b"{\"meta\":{\"exporter\":{\"name\":1,\"version\":\"3.1.0\"},\"format\":{\"version\":\"3.1.0\"},\"lean\":{\"version\":\"4.37.1\",\"githash\":\"abc\"}}}\n".to_vec(),
                17 => hdr.replace(EXPORTER_NAME, "wrong").into_bytes(),
                18 => hdr.replace(&format!("\"version\":\"{EXPORTER_VERSION}\""), "\"version\":\"9.9.9\"").into_bytes(),
                19 => hdr.replace("\"format\":{\"version\":\"3.1.0\"}", "\"format\":{\"version\":\"3.2.0\"}").into_bytes(),
                20 => hdr.replace(LEAN_VERSION, "4.0.0").into_bytes(),
                _ => hdr.replace(LEAN_GITHASH, "0000000000000000000000000000000000000000").into_bytes(),
            };
            (bad_hdr, vec!["T"], default_lim)
        }
    }
}

#[test]
fn fuzz_export_body_stream_deterministic_and_hits_all_rejection_kinds() {
    let mut rng = SplitMix64::new(BODY_FUZZ_SEED);
    let mut counts: BTreeMap<ExportErrorKind, usize> = BTreeMap::new();
    let mut accepted = 0usize;

    // Exercise IoError on both line 1 (header) and line 2 (body).
    let mut fail_hdr = FailingReader {
        prefix: Vec::new(),
        pos: 0,
    };
    let e_hdr = validate_export_stream(&mut fail_hdr, &["T"], ExportLimits::default()).unwrap_err();
    assert_eq!(
        e_hdr.kind(),
        ExportErrorKind::InvalidHeader(HeaderErrorKind::IoError)
    );
    *counts.entry(e_hdr.kind()).or_insert(0) += 1;

    let mut fail_body = FailingReader {
        prefix: pinned_header_line().into_bytes(),
        pos: 0,
    };
    let e_body =
        validate_export_stream(&mut fail_body, &["T"], ExportLimits::default()).unwrap_err();
    assert_eq!(e_body.kind(), ExportErrorKind::IoError);
    *counts.entry(e_body.kind()).or_insert(0) += 1;

    for _ in 0..BODY_FUZZ_ITERATIONS {
        let (sample, targets, limits) = mutate_export_sample(&mut rng);
        let mut reader = BufReader::new(Cursor::new(sample.as_slice()));
        match validate_export_stream(&mut reader, &targets, limits) {
            Ok(v) => {
                accepted += 1;
                assert_independent_export_framing(&sample, v.lines, v.bytes);
                assert_eq!(v.sha256, sha256(&sample));
                assert!(v.declaration_count >= 1);
            }
            Err(err) => {
                assert!(!err.to_string().is_empty());
                *counts.entry(err.kind()).or_insert(0) += 1;
            }
        }
    }

    assert!(accepted > 0, "expected valid templates to be accepted");
    for &kind in ALL_EXPORT_ERROR_KINDS {
        let hits = counts.get(&kind).copied().unwrap_or(0);
        assert!(
            hits > 0,
            "export body fuzz never hit rejection kind {kind:?} (counts={counts:?})"
        );
    }
}

fn seal_tag(k: SealErrorKind) -> &'static str {
    match k {
        SealErrorKind::IoError => "IoError",
        SealErrorKind::OleanPathRejected => "OleanPathRejected",
        SealErrorKind::OleanMagicRejected => "OleanMagicRejected",
        SealErrorKind::SymlinkRejected => "SymlinkRejected",
        SealErrorKind::DirectoryRejected => "DirectoryRejected",
        SealErrorKind::NotRegularFile => "NotRegularFile",
        SealErrorKind::ManifestTooLarge => "ManifestTooLarge",
        SealErrorKind::InvalidManifest => "InvalidManifest",
        SealErrorKind::UnsupportedCompression => "UnsupportedCompression",
        SealErrorKind::SealDigestMismatch => "SealDigestMismatch",
        SealErrorKind::ExportMismatch => "ExportMismatch",
        SealErrorKind::InvalidCanonicalJson(_) => "InvalidCanonicalJson",
        SealErrorKind::ExportValidation(_) => "ExportValidation",
    }
}

#[test]
fn fuzz_seal_bundle_single_byte_tampering_and_hits_all_rejection_kinds() {
    let mut rng = SplitMix64::new(SEAL_FUZZ_SEED);
    let tmp = TempDir::new("krino-seal-fuzz");
    let proof_bytes = valid_export_template(0);
    let stmt_bytes = valid_export_template(2);
    let handoff_dir = tmp.path().join("handoff");
    let priv_parent = tmp.path().join("private");
    fs::create_dir(&priv_parent).unwrap();

    let bundle = seal_export_bundle(&SealBundleRequest {
        output_dir: &handoff_dir,
        proof_filename: "proof.ndjson",
        proof_bytes: &proof_bytes,
        statement: Some(("statement.ndjson", &stmt_bytes)),
        targets: &["T"],
        rewrite_spans: Some(vec![RewriteSpan { start: 0, end: 5 }]),
        source_sha256: sha256(b"theorem T : True := trivial\n"),
        exporter_sha256: sha256(b"exporter-binary"),
        compile_job_id: 7,
        limits: ExportLimits::default(),
    })
    .expect("seal valid bundle");

    let mut tag_hits: BTreeMap<&'static str, usize> = BTreeMap::new();

    // 1. Exhaustive single-byte tampering of EVERY byte position in manifest, proof, and statement.
    let files: [(&Path, &[u8]); 3] = [
        (&bundle.manifest_path, &bundle.manifest_bytes),
        (&bundle.proof_path, &proof_bytes),
        (bundle.statement_path.as_deref().unwrap(), &stmt_bytes),
    ];
    let mut total_single_byte_checks = 0usize;
    for (target_path, orig) in files {
        let mut tampered = orig.to_vec();
        for pos in 0..orig.len() {
            let xor = (rng.next_byte() | 1).max(1);
            tampered[pos] ^= xor;
            fs::write(target_path, &tampered).unwrap();
            let err = open_for_check(
                &bundle.manifest_path,
                &handoff_dir,
                &priv_parent,
                bundle.seal_digest,
                ExportLimits::default(),
            )
            .unwrap_err();
            *tag_hits.entry(seal_tag(err.kind())).or_insert(0) += 1;
            tampered[pos] = orig[pos];
            total_single_byte_checks += 1;
        }
        fs::write(target_path, orig).unwrap();
    }
    assert_eq!(
        total_single_byte_checks,
        bundle.manifest_bytes.len() + proof_bytes.len() + stmt_bytes.len()
    );

    // 2. Fixed-seed random truncation, append, and multi-byte mutations + mid-check reverify tampering.
    for _ in 0..SEAL_FUZZ_RANDOM_ITERATIONS {
        let which = rng.next_usize(3);
        let (target_path, orig) = files[which];
        let mut mutated = orig.to_vec();
        match rng.next_usize(3) {
            0 => {
                let cut = rng.next_usize(orig.len());
                mutated.truncate(cut);
            }
            1 => {
                mutated.push(rng.next_byte());
            }
            _ => {
                let flips = 1 + rng.next_usize(4);
                for _ in 0..flips {
                    let pos = rng.next_usize(orig.len());
                    mutated[pos] ^= 1u8 << rng.next_usize(8);
                }
            }
        }
        if mutated == orig {
            mutated[0] ^= 0x01;
        }
        fs::write(target_path, &mutated).unwrap();
        let err = open_for_check(
            &bundle.manifest_path,
            &handoff_dir,
            &priv_parent,
            bundle.seal_digest,
            ExportLimits::default(),
        )
        .unwrap_err();
        *tag_hits.entry(seal_tag(err.kind())).or_insert(0) += 1;
        fs::write(target_path, orig).unwrap();
    }

    // 3. Reverify catches single-byte tamper in private copy (proof, statement, manifest).
    let checked = open_for_check(
        &bundle.manifest_path,
        &handoff_dir,
        &priv_parent,
        bundle.seal_digest,
        ExportLimits::default(),
    )
    .expect("clean open_for_check after restoring files");
    checked.reverify_after_check().unwrap();
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        for p in [
            checked.proof_path().to_path_buf(),
            checked.statement_path().unwrap().to_path_buf(),
            checked.manifest_path().to_path_buf(),
        ] {
            let orig = fs::read(&p).unwrap();
            fs::set_permissions(&p, fs::Permissions::from_mode(0o600)).unwrap();
            let mut bad = orig.clone();
            let pos = rng.next_usize(bad.len());
            bad[pos] ^= 0x01;
            fs::write(&p, &bad).unwrap();
            let err = checked.reverify_after_check().unwrap_err();
            *tag_hits.entry(seal_tag(err.kind())).or_insert(0) += 1;
            fs::write(&p, &orig).unwrap();
            fs::set_permissions(&p, fs::Permissions::from_mode(0o400)).unwrap();
        }
    }
    checked.close().unwrap();

    // 4. Hit all remaining SealErrorKind categories so zero hits fails the test.
    let rec = |e: krino_check::seal::SealError, hits: &mut BTreeMap<&'static str, usize>| {
        *hits.entry(seal_tag(e.kind())).or_insert(0) += 1;
    };
    rec(
        open_for_check(
            &handoff_dir.join("missing.json"),
            &handoff_dir,
            &priv_parent,
            bundle.seal_digest,
            ExportLimits::default(),
        )
        .unwrap_err(),
        &mut tag_hits,
    );
    rec(
        open_for_check(
            &handoff_dir.join("bad.olean"),
            &handoff_dir,
            &priv_parent,
            bundle.seal_digest,
            ExportLimits::default(),
        )
        .unwrap_err(),
        &mut tag_hits,
    );
    let magic_dir = tmp.path().join("magic");
    let mut magic_bytes = OLEAN_MAGIC.to_vec();
    magic_bytes.extend_from_slice(&proof_bytes);
    rec(
        seal_export_bundle(&SealBundleRequest {
            output_dir: &magic_dir,
            proof_filename: "proof.ndjson",
            proof_bytes: &magic_bytes,
            statement: None,
            targets: &["T"],
            rewrite_spans: None,
            source_sha256: Digest::new([0u8; 32]),
            exporter_sha256: Digest::new([1u8; 32]),
            compile_job_id: 1,
            limits: ExportLimits::default(),
        })
        .unwrap_err(),
        &mut tag_hits,
    );
    rec(
        open_for_check(
            &handoff_dir,
            &handoff_dir,
            &priv_parent,
            bundle.seal_digest,
            ExportLimits::default(),
        )
        .unwrap_err(),
        &mut tag_hits,
    );
    let big_path = tmp.path().join("big-manifest.json");
    fs::write(&big_path, vec![b' '; MAX_MANIFEST_BYTES + 1]).unwrap();
    rec(
        open_for_check(
            &big_path,
            &handoff_dir,
            &priv_parent,
            bundle.seal_digest,
            ExportLimits::default(),
        )
        .unwrap_err(),
        &mut tag_hits,
    );
    let bad_schema = br#"{"schema":"wrong"}"#;
    rec(
        SealManifest::from_canonical_json_bytes(bad_schema).unwrap_err(),
        &mut tag_hits,
    );
    let comp_json = String::from_utf8(bundle.manifest_bytes.clone())
        .unwrap()
        .replace("\"compression\":null", "\"compression\":\"zstd\"");
    rec(
        SealManifest::from_canonical_json_bytes(comp_json.as_bytes()).unwrap_err(),
        &mut tag_hits,
    );
    rec(
        open_for_check(
            &bundle.manifest_path,
            &handoff_dir,
            &priv_parent,
            Digest::new([0xAA; 32]),
            ExportLimits::default(),
        )
        .unwrap_err(),
        &mut tag_hits,
    );
    let non_canon = format!(
        " {}",
        String::from_utf8(bundle.manifest_bytes.clone()).unwrap()
    );
    let nc_err = SealManifest::from_canonical_json_bytes(non_canon.as_bytes()).unwrap_err();
    assert!(matches!(
        nc_err.kind(),
        SealErrorKind::InvalidCanonicalJson(JcsErrorKind::NotCanonical)
    ));
    rec(nc_err, &mut tag_hits);
    rec(
        seal_export_bundle(&SealBundleRequest {
            output_dir: &tmp.path().join("bad-export"),
            proof_filename: "proof.ndjson",
            proof_bytes: b"not-a-header\n",
            statement: None,
            targets: &["T"],
            rewrite_spans: None,
            source_sha256: Digest::new([0u8; 32]),
            exporter_sha256: Digest::new([1u8; 32]),
            compile_job_id: 1,
            limits: ExportLimits::default(),
        })
        .unwrap_err(),
        &mut tag_hits,
    );

    #[cfg(unix)]
    {
        use std::os::unix::fs::symlink;
        let link = tmp.path().join("manifest-link.json");
        symlink(&bundle.manifest_path, &link).unwrap();
        rec(
            open_for_check(
                &link,
                &handoff_dir,
                &priv_parent,
                bundle.seal_digest,
                ExportLimits::default(),
            )
            .unwrap_err(),
            &mut tag_hits,
        );
        let fifo = tmp.path().join("manifest.fifo");
        let st = std::process::Command::new("mkfifo")
            .arg(&fifo)
            .status()
            .expect("run mkfifo");
        assert!(st.success());
        rec(
            open_for_check(
                &fifo,
                &handoff_dir,
                &priv_parent,
                bundle.seal_digest,
                ExportLimits::default(),
            )
            .unwrap_err(),
            &mut tag_hits,
        );
    }

    let required_tags: &[&str] = &[
        "IoError",
        "OleanPathRejected",
        "OleanMagicRejected",
        "DirectoryRejected",
        "ManifestTooLarge",
        "InvalidManifest",
        "UnsupportedCompression",
        "SealDigestMismatch",
        "ExportMismatch",
        "InvalidCanonicalJson",
        "ExportValidation",
        #[cfg(unix)]
        "SymlinkRejected",
        #[cfg(unix)]
        "NotRegularFile",
    ];
    for &tag in required_tags {
        assert!(
            tag_hits.get(tag).copied().unwrap_or(0) > 0,
            "seal fuzz never hit {tag} (hits={tag_hits:?})"
        );
    }
}

fn estimate_json_value_bytes(val: &JsonValue) -> usize {
    let mut stack = vec![val];
    let mut total = 0usize;
    while let Some(v) = stack.pop() {
        total += size_of::<JsonValue>();
        match v {
            JsonValue::Null | JsonValue::Bool(_) => {}
            JsonValue::Number(s) | JsonValue::String(s) => {
                total += s.capacity();
            }
            JsonValue::Array(items) => {
                total += items.capacity() * size_of::<JsonValue>();
                for item in items {
                    stack.push(item);
                }
            }
            JsonValue::Object(map) => {
                // Estimate BTreeMap node overhead alongside owned key String capacities.
                for (k, child) in map {
                    total += size_of::<String>() + k.capacity() + 64;
                    stack.push(child);
                }
            }
        }
    }
    total
}

#[test]
fn profile_single_line_json_memory_bound() {
    // 1. Realistic long body line (large string payload ~256 KiB).
    let str_payload = "x".repeat(256 * 1024);
    let long_str_line = format!("{{\"in\":1,\"str\":{{\"pre\":0,\"str\":\"{str_payload}\"}}}}");
    let v_str = parse_json_line(&long_str_line, 32).expect("parse long string line");
    let est_str = estimate_json_value_bytes(&v_str);
    assert!(
        est_str <= long_str_line.len() * 2 + 4096,
        "long string line AST estimate {est_str} exceeded 2x input {}",
        long_str_line.len()
    );

    // 2. Dense small-element array line (~128 KiB of `,0` elements = ~65,536 numbers).
    let mut dense_arr = String::from("{\"a\":[0");
    for _ in 0..65_535 {
        dense_arr.push_str(",0");
    }
    dense_arr.push_str("]}");
    let v_arr = parse_json_line(&dense_arr, 32).expect("parse dense array line");
    let est_arr = estimate_json_value_bytes(&v_arr);
    // Each 2-byte `,0` becomes a `JsonValue::Number(String)` (~32B enum + ~8B heap cap + Vec slot).
    assert!(
        est_arr <= dense_arr.len() * 64,
        "dense array AST estimate {est_arr} exceeded 64x input {}",
        dense_arr.len()
    );
    assert!(
        est_arr >= dense_arr.len() * 8,
        "sanity check: dense array AST estimate {est_arr} unexpectedly small for {}",
        dense_arr.len()
    );

    // 3. Dense object-key line (~64 KiB of short unique keys).
    let mut dense_obj = String::from("{");
    for i in 0..4_096 {
        if i > 0 {
            dense_obj.push(',');
        }
        dense_obj.push_str(&format!("\"k{i:04}\":0"));
    }
    dense_obj.push('}');
    let v_obj = parse_json_line(&dense_obj, 32).expect("parse dense object line");
    let est_obj = estimate_json_value_bytes(&v_obj);
    assert!(
        est_obj <= dense_obj.len() * 32,
        "dense object AST estimate {est_obj} exceeded 32x input {}",
        dense_obj.len()
    );
}
