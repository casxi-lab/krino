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
    ALL_EXPORT_ERROR_KINDS, ExportErrorKind, ExportLimits, parse_export_stream,
    validate_export_stream,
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
const MIN_RANDOM_BODY_SAMPLES: usize = 2_868;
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

fn full_22_kind_template() -> Vec<u8> {
    let hdr = pinned_header_line();
    let lines = [
        hdr.trim_end(),
        r#"{"in":1,"str":{"pre":0,"str":"u"}}"#,
        r#"{"in":2,"str":{"pre":0,"str":"Nat"}}"#,
        r#"{"in":3,"str":{"pre":2,"str":"zero"}}"#,
        r#"{"in":4,"str":{"pre":2,"str":"rec"}}"#,
        r#"{"in":5,"str":{"pre":0,"str":"Char"}}"#,
        r#"{"in":6,"str":{"pre":5,"str":"ofNat"}}"#,
        r#"{"in":7,"str":{"pre":0,"str":"String"}}"#,
        r#"{"in":8,"str":{"pre":7,"str":"ofList"}}"#,
        r#"{"in":9,"str":{"pre":0,"str":"Quot"}}"#,
        r#"{"in":10,"str":{"pre":9,"str":"mk"}}"#,
        r#"{"in":11,"str":{"pre":9,"str":"lift"}}"#,
        r#"{"in":12,"str":{"pre":9,"str":"ind"}}"#,
        r#"{"in":13,"str":{"pre":0,"str":"Ax"}}"#,
        r#"{"in":14,"str":{"pre":0,"str":"Def1"}}"#,
        r#"{"in":15,"str":{"pre":0,"str":"Def2"}}"#,
        r#"{"in":16,"str":{"pre":0,"str":"Def3"}}"#,
        r#"{"in":17,"str":{"pre":0,"str":"Opq"}}"#,
        r#"{"in":18,"str":{"pre":0,"str":"_private"}}"#,
        r#"{"in":19,"str":{"pre":18,"str":"M"}}"#,
        r#"{"in":20,"num":{"pre":19,"i":0}}"#,
        r#"{"in":21,"str":{"pre":20,"str":"Thm"}}"#,
        r#"{"in":22,"str":{"pre":0,"str":"Box"}}"#,
        r#"{"in":23,"str":{"pre":22,"str":"mk"}}"#,
        r#"{"il":1,"succ":0}"#,
        r#"{"il":2,"param":1}"#,
        r#"{"il":3,"max":[1,2]}"#,
        r#"{"il":4,"imax":[0,2]}"#,
        r#"{"ie":0,"sort":0}"#,
        r#"{"ie":1,"sort":1}"#,
        r#"{"ie":2,"bvar":0}"#,
        r#"{"ie":3,"const":{"name":2,"us":[]}}"#,
        r#"{"ie":4,"const":{"name":3,"us":[]}}"#,
        r#"{"ie":5,"app":{"fn":3,"arg":4}}"#,
        r#"{"ie":6,"lam":{"name":0,"type":0,"body":2,"binderInfo":"default"}}"#,
        r#"{"ie":7,"forallE":{"name":1,"type":1,"body":0,"binderInfo":"implicit"}}"#,
        r#"{"ie":8,"forallE":{"name":0,"type":0,"body":0,"binderInfo":"strictImplicit"}}"#,
        r#"{"ie":9,"lam":{"name":1,"type":0,"body":2,"binderInfo":"instImplicit"}}"#,
        r#"{"ie":10,"letE":{"name":0,"type":0,"value":2,"body":2,"nondep":false}}"#,
        r#"{"ie":11,"letE":{"name":1,"type":0,"value":2,"body":2,"nondep":true}}"#,
        r#"{"ie":12,"natVal":"0"}"#,
        r#"{"ie":13,"natVal":"147573952589676412927"}"#,
        r#"{"ie":14,"strVal":"hello"}"#,
        r#"{"ie":15,"const":{"name":22,"us":[2]}}"#,
        r#"{"ie":16,"proj":{"typeName":22,"idx":0,"struct":2}}"#,
        r#"{"inductive":{"types":[{"name":2,"levelParams":[],"type":1,"numParams":0,"numIndices":0,"all":[2],"ctors":[3],"numNested":0,"isRec":false,"isReflexive":false,"isUnsafe":false}],"ctors":[{"name":3,"levelParams":[],"type":3,"induct":2,"cidx":0,"numParams":0,"numFields":0,"isUnsafe":false}],"recs":[{"name":4,"levelParams":[1],"type":5,"all":[2],"numParams":0,"numIndices":0,"numMotives":1,"numMinors":1,"rules":[{"ctor":3,"nfields":0,"rhs":4}],"k":false,"isUnsafe":false}]}}"#,
        r#"{"inductive":{"types":[{"name":22,"levelParams":[1],"type":1,"numParams":0,"numIndices":0,"all":[22],"ctors":[23],"numNested":0,"isRec":false,"isReflexive":false,"isUnsafe":false}],"ctors":[{"name":23,"levelParams":[1],"type":15,"induct":22,"cidx":0,"numParams":0,"numFields":0,"isUnsafe":false}],"recs":[]}}"#,
        r#"{"axiom":{"name":6,"levelParams":[],"type":0,"isUnsafe":false}}"#,
        r#"{"axiom":{"name":8,"levelParams":[],"type":0,"isUnsafe":false}}"#,
        r#"{"quot":{"name":9,"levelParams":[1],"type":0,"kind":"type"}}"#,
        r#"{"quot":{"name":10,"levelParams":[1],"type":0,"kind":"ctor"}}"#,
        r#"{"quot":{"name":11,"levelParams":[1],"type":0,"kind":"lift"}}"#,
        r#"{"quot":{"name":12,"levelParams":[1],"type":0,"kind":"ind"}}"#,
        r#"{"axiom":{"name":13,"levelParams":[],"type":7,"isUnsafe":false}}"#,
        r#"{"def":{"name":14,"levelParams":[],"type":0,"value":12,"hints":"opaque","safety":"safe","all":[14,15]}}"#,
        r#"{"def":{"name":15,"levelParams":[],"type":0,"value":13,"hints":"abbrev","safety":"safe","all":[14,15]}}"#,
        r#"{"def":{"name":16,"levelParams":[],"type":0,"value":14,"hints":{"regular":42},"safety":"safe","all":[16]}}"#,
        r#"{"opaque":{"name":17,"levelParams":[],"type":0,"value":16,"all":[17],"isUnsafe":false}}"#,
        r#"{"thm":{"name":21,"levelParams":[1],"type":8,"value":10,"all":[21]}}"#,
    ];
    let mut out = lines.join("\n");
    out.push('\n');
    out.into_bytes()
}

const ALL_BODY_RECORD_MARKERS: &[&str] = &[
    "\"str\":",
    "\"num\":",
    "\"succ\":",
    "\"max\":",
    "\"imax\":",
    "\"param\":",
    "\"sort\":",
    "\"bvar\":",
    "\"const\":",
    "\"app\":",
    "\"lam\":",
    "\"forallE\":",
    "\"letE\":",
    "\"natVal\":",
    "\"strVal\":",
    "\"proj\":",
    "\"inductive\":",
    "\"quot\":",
    "\"axiom\":",
    "\"def\":",
    "\"opaque\":",
    "\"thm\":",
];

fn valid_export_template(variant: usize) -> (Vec<u8>, Vec<&'static str>) {
    let hdr = pinned_header_line();
    match variant % 6 {
        0 => (
            format!(
                "{hdr}\
                 {{\"in\":1,\"str\":{{\"pre\":0,\"str\":\"T\"}}}}\n\
                 {{\"ie\":0,\"sort\":0}}\n\
                 {{\"axiom\":{{\"name\":1,\"levelParams\":[],\"type\":0,\"isUnsafe\":false}}}}\n"
            )
            .into_bytes(),
            vec!["T"],
        ),
        1 => (
            format!(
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
            vec!["T"],
        ),
        2 => (
            format!(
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
            vec!["T"],
        ),
        // Weight the full 22-record template heavily (50% of picks).
        _ => (
            full_22_kind_template(),
            vec!["_private.M.0.Thm", "Def3", "Opq"],
        ),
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

fn mutate_body_randomly(rng: &mut SplitMix64, base: Vec<u8>) -> Vec<u8> {
    let nl = base.iter().position(|&b| b == b'\n').unwrap_or(0);
    if nl + 1 >= base.len() {
        return base;
    }
    let header = &base[..=nl];
    let body = &base[nl + 1..];
    match rng.next_usize(6) {
        0 => {
            // Random 1..=4 bit flips strictly inside the body.
            let mut out = base;
            let flips = 1 + rng.next_usize(4);
            for _ in 0..flips {
                let pos = nl + 1 + rng.next_usize(out.len() - nl - 1);
                out[pos] ^= 1u8 << rng.next_usize(8);
            }
            out
        }
        1 => {
            // Truncate at a random byte offset inside the body.
            let mut out = base;
            let cut = nl + 1 + rng.next_usize(out.len() - nl - 1);
            out.truncate(cut);
            out
        }
        2 => {
            // Line-level structural mutation: delete, duplicate, or swap body lines.
            let mut lines: Vec<&[u8]> = body
                .split(|&b| b == b'\n')
                .filter(|l| !l.is_empty())
                .collect();
            if !lines.is_empty() {
                match rng.next_usize(3) {
                    0 => {
                        let idx = rng.next_usize(lines.len());
                        lines.remove(idx);
                    }
                    1 => {
                        let idx = rng.next_usize(lines.len());
                        let dup = lines[idx];
                        let dst = rng.next_usize(lines.len() + 1);
                        lines.insert(dst, dup);
                    }
                    _ if lines.len() >= 2 => {
                        let a = rng.next_usize(lines.len());
                        let b = rng.next_usize(lines.len());
                        lines.swap(a, b);
                    }
                    _ => {}
                }
            }
            let mut out = header.to_vec();
            for line in lines {
                out.extend_from_slice(line);
                out.push(b'\n');
            }
            out
        }
        3 => {
            // Mutate ASCII digits inside body lines (perturb indices, counts, or literals).
            let mut out = base;
            let digit_positions: Vec<usize> = (nl + 1..out.len())
                .filter(|&i| out[i].is_ascii_digit())
                .collect();
            if !digit_positions.is_empty() {
                let edits = 1 + rng.next_usize(3);
                for _ in 0..edits {
                    let pos = digit_positions[rng.next_usize(digit_positions.len())];
                    out[pos] = b'0' + (rng.next_usize(10) as u8);
                }
            }
            out
        }
        4 => {
            // Splice random bytes into a random body position.
            let mut out = base;
            let pos = nl + 1 + rng.next_usize(out.len() - nl - 1);
            let n = 1 + rng.next_usize(8);
            for _ in 0..n {
                out.insert(pos, rng.next_byte());
            }
            out
        }
        _ => {
            // Keep a random prefix of valid body lines, then append random bytes + LF.
            let lines: Vec<&[u8]> = body
                .split(|&b| b == b'\n')
                .filter(|l| !l.is_empty())
                .collect();
            let keep = rng.next_usize(lines.len() + 1);
            let mut out = header.to_vec();
            for line in &lines[..keep] {
                out.extend_from_slice(line);
                out.push(b'\n');
            }
            let tail_len = 1 + rng.next_usize(96);
            for _ in 0..tail_len {
                out.push(rng.next_byte());
            }
            out.push(b'\n');
            out
        }
    }
}

fn mutate_export_sample(
    rng: &mut SplitMix64,
    targeted_idx: &mut usize,
) -> (Vec<u8>, Vec<&'static str>, ExportLimits, bool) {
    let hdr = pinned_header_line();
    let default_lim = ExportLimits {
        max_line_bytes: 4096,
        max_total_bytes: 16384,
    };
    let (mut base, targets) = valid_export_template(rng.next_usize(6));
    let roll = rng.next_usize(100);
    // 72% of iterations perform genuine random body-reaching mutations on valid templates
    // (weighted 50% toward the full 22-record template); 4% exercise untouched valid templates;
    // 24% cover arbitrary raw bytes and all structured/header rejection probes.
    if roll < 4 {
        return (base, targets, default_lim, false);
    }
    if roll < 76 {
        let mutated = mutate_body_randomly(rng, base);
        return (mutated, targets, default_lim, true);
    }
    if roll < 80 {
        // Completely random bytes (bounded length).
        let len = rng.next_usize(512);
        let bytes = (0..len).map(|_| rng.next_byte()).collect();
        return (bytes, vec!["T"], default_lim, false);
    }
    let probe = *targeted_idx % 50;
    *targeted_idx += 1;
    match probe {
        0 => (base, vec![], default_lim, false),
        1 => (base, vec!["Bad\x07Name"], default_lim, false),
        2 => (base, vec!["T", "T"], default_lim, false),
        3 => (
            base,
            targets,
            ExportLimits {
                max_line_bytes: 2048,
                max_total_bytes: (hdr.len() + 10) as u64,
            },
            false,
        ),
        4 => {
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
                false,
            )
        }
        5 => {
            base.pop(); // strip trailing LF
            (base, targets, default_lim, false)
        }
        6 => {
            let nl = base.iter().position(|&b| b == b'\n').unwrap();
            base.insert(nl + 2, b'\r');
            (base, targets, default_lim, false)
        }
        7 => {
            let nl = base.iter().position(|&b| b == b'\n').unwrap();
            base.insert(nl + 2, 0xFF);
            (base, targets, default_lim, false)
        }
        8 => (
            format!("{hdr}   \n").into_bytes(),
            vec!["T"],
            default_lim,
            false,
        ),
        9 => (
            format!("{hdr}{{not json}}\n").into_bytes(),
            vec!["T"],
            default_lim,
            false,
        ),
        10 => (
            format!("{hdr}{{\"in\":1,\"str\":{{\"pre\":0,\"str\":\"\\q\"}}}}\n").into_bytes(),
            vec!["T"],
            default_lim,
            false,
        ),
        11 => (
            format!("{hdr}{{\"in\":1,\"str\":{{\"pre\":0,\"str\":\"\\uD800\"}}}}\n").into_bytes(),
            vec!["T"],
            default_lim,
            false,
        ),
        12 => (
            format!("{hdr}{}{}\n", "[".repeat(40), "]".repeat(40)).into_bytes(),
            vec!["T"],
            default_lim,
            false,
        ),
        13 => (
            format!("{hdr}{{\"in\":1,\"str\":{{\"pre\":0,\"str\":\"T\"}}}} {{}}\n").into_bytes(),
            vec!["T"],
            default_lim,
            false,
        ),
        14 => (
            format!("{hdr}[1,2,3]\n").into_bytes(),
            vec!["T"],
            default_lim,
            false,
        ),
        15 => (
            format!("{hdr}{{\"in\":1,\"in\":1}}\n").into_bytes(),
            vec!["T"],
            default_lim,
            false,
        ),
        16 => (
            format!("{hdr}{hdr}").into_bytes(),
            vec!["T"],
            default_lim,
            false,
        ),
        17 => (
            format!("{hdr}{{\"unknownRecord\":1}}\n").into_bytes(),
            vec!["T"],
            default_lim,
            false,
        ),
        18 => (
            format!("{hdr}{{\"in\":1,\"str\":123}}\n").into_bytes(),
            vec!["T"],
            default_lim,
            false,
        ),
        19 => (
            format!(
                "{hdr}{{\"in\":1,\"str\":{{\"pre\":0,\"str\":\"A\"}}}}\n\
                 {{\"in\":1,\"str\":{{\"pre\":0,\"str\":\"B\"}}}}\n"
            )
            .into_bytes(),
            vec!["T"],
            default_lim,
            false,
        ),
        20 => (
            format!("{hdr}{{\"in\":2,\"str\":{{\"pre\":0,\"str\":\"A\"}}}}\n").into_bytes(),
            vec!["T"],
            default_lim,
            false,
        ),
        21 => (
            format!("{hdr}{{\"ie\":0,\"sort\":99}}\n").into_bytes(),
            vec!["T"],
            default_lim,
            false,
        ),
        22 => (
            format!("{hdr}{{\"ie\":0,\"sort\":0}}\n{{\"ie\":1,\"mdata\":{{\"expr\":0}}}}\n")
                .into_bytes(),
            vec!["T"],
            default_lim,
            false,
        ),
        23 => (
            format!(
                "{hdr}{{\"in\":1,\"str\":{{\"pre\":0,\"str\":\"T\"}}}}\n\
                 {{\"ie\":0,\"sort\":0}}\n\
                 {{\"axiom\":{{\"name\":1,\"levelParams\":[],\"type\":0,\"isUnsafe\":true}}}}\n"
            )
            .into_bytes(),
            vec!["T"],
            default_lim,
            false,
        ),
        24 => (
            format!(
                "{hdr}{{\"in\":1,\"str\":{{\"pre\":0,\"str\":\"T\"}}}}\n\
                 {{\"ie\":0,\"sort\":0}}\n\
                 {{\"axiom\":{{\"name\":1,\"levelParams\":[],\"type\":0,\"isUnsafe\":false}}}}\n\
                 {{\"axiom\":{{\"name\":1,\"levelParams\":[],\"type\":0,\"isUnsafe\":false}}}}\n"
            )
            .into_bytes(),
            vec!["T"],
            default_lim,
            false,
        ),
        25 => (
            format!(
                "{hdr}{{\"in\":1,\"str\":{{\"pre\":0,\"str\":\"U\"}}}}\n\
                 {{\"in\":2,\"str\":{{\"pre\":0,\"str\":\"T\"}}}}\n\
                 {{\"ie\":0,\"const\":{{\"name\":1,\"us\":[]}}}}\n\
                 {{\"axiom\":{{\"name\":2,\"levelParams\":[],\"type\":0,\"isUnsafe\":false}}}}\n"
            )
            .into_bytes(),
            vec!["T"],
            default_lim,
            false,
        ),
        26 => (
            format!("{hdr}{{\"in\":1,\"str\":{{\"pre\":0,\"str\":\"T\"}}}}\n").into_bytes(),
            vec!["T"],
            default_lim,
            false,
        ),
        27 => (base, vec!["OtherTarget"], default_lim, false),
        28 => (Vec::new(), vec!["T"], default_lim, false),
        29 => (
            format!("{}\n", " ".repeat(4096)).into_bytes(),
            vec!["T"],
            default_lim,
            false,
        ),
        30 => (b"{\"meta\":{}}".to_vec(), vec!["T"], default_lim, false),
        31 => (
            format!("{}\r\n", hdr.trim_end()).into_bytes(),
            vec!["T"],
            default_lim,
            false,
        ),
        32 => (vec![0xFF, b'\n'], vec!["T"], default_lim, false),
        33 => (b"   \t\n".to_vec(), vec!["T"], default_lim, false),
        34 => (b"{bad}\n".to_vec(), vec!["T"], default_lim, false),
        35 => (
            b"{\"meta\":\"\\x\"}\n".to_vec(),
            vec!["T"],
            default_lim,
            false,
        ),
        36 => (
            b"{\"meta\":\"\\uD800\"}\n".to_vec(),
            vec!["T"],
            default_lim,
            false,
        ),
        37 => (
            format!("{}{}\n", "[".repeat(12), "]".repeat(12)).into_bytes(),
            vec!["T"],
            default_lim,
            false,
        ),
        38 => (
            format!("{} {{}}\n", hdr.trim_end()).into_bytes(),
            vec!["T"],
            default_lim,
            false,
        ),
        39 => (b"[]\n".to_vec(), vec!["T"], default_lim, false),
        40 => (
            b"{\"meta\":{},\"meta\":{}}\n".to_vec(),
            vec!["T"],
            default_lim,
            false,
        ),
        41 => (b"{\"other\":1}\n".to_vec(), vec!["T"], default_lim, false),
        42 => (b"{\"meta\":{}}\n".to_vec(), vec!["T"], default_lim, false),
        43 => (
            b"{\"meta\":{\"exporter\":{\"name\":1,\"version\":\"3.1.0\"},\"format\":{\"version\":\"3.1.0\"},\"lean\":{\"version\":\"4.37.1\",\"githash\":\"abc\"}}}\n".to_vec(),
            vec!["T"],
            default_lim,
            false,
        ),
        44 => (
            hdr.replace(EXPORTER_NAME, "wrong").into_bytes(),
            vec!["T"],
            default_lim,
            false,
        ),
        45 => (
            hdr.replace(
                &format!("\"version\":\"{EXPORTER_VERSION}\""),
                "\"version\":\"9.9.9\"",
            )
            .into_bytes(),
            vec!["T"],
            default_lim,
            false,
        ),
        46 => (
            hdr.replace(
                "\"format\":{\"version\":\"3.1.0\"}",
                "\"format\":{\"version\":\"3.2.0\"}",
            )
            .into_bytes(),
            vec!["T"],
            default_lim,
            false,
        ),
        47 => (
            hdr.replace(LEAN_VERSION, "4.0.0").into_bytes(),
            vec!["T"],
            default_lim,
            false,
        ),
        _ => (
            hdr.replace(LEAN_GITHASH, "0000000000000000000000000000000000000000")
                .into_bytes(),
            vec!["T"],
            default_lim,
            false,
        ),
    }
}

#[test]
fn fuzz_export_body_stream_deterministic_and_hits_all_rejection_kinds() {
    let mut rng = SplitMix64::new(BODY_FUZZ_SEED);
    let mut counts: BTreeMap<ExportErrorKind, usize> = BTreeMap::new();
    let mut marker_hits: BTreeMap<&'static str, usize> = BTreeMap::new();
    let mut accepted = 0usize;
    let mut random_body_samples = 0usize;
    let mut targeted_idx = 0usize;

    // Verify every baseline template (including the full 22-record template) is accepted verbatim
    // by both validate_export_stream and parse_export_stream before mutating it in the fuzz loop.
    for variant in 0..4 {
        let (tpl, targets) = valid_export_template(variant);
        let mut reader = BufReader::new(Cursor::new(tpl.as_slice()));
        let validated = validate_export_stream(&mut reader, &targets, ExportLimits::default())
            .unwrap_or_else(|e| panic!("baseline export template {variant} rejected: {e}"));
        let mut p_reader = BufReader::new(Cursor::new(tpl.as_slice()));
        let parsed = parse_export_stream(&mut p_reader, &targets, ExportLimits::default())
            .unwrap_or_else(|e| {
                panic!("baseline parse_export_stream template {variant} rejected: {e}")
            });
        assert_eq!(parsed.summary(), &validated);
        assert_independent_export_framing(&tpl, validated.lines, validated.bytes);
        assert_eq!(validated.sha256, sha256(&tpl));
    }

    // Exercise IoError on both line 1 (header) and line 2 (body) across both modes.
    let mut fail_hdr = FailingReader {
        prefix: Vec::new(),
        pos: 0,
    };
    let e_hdr = validate_export_stream(&mut fail_hdr, &["T"], ExportLimits::default()).unwrap_err();
    let mut fail_hdr_p = FailingReader {
        prefix: Vec::new(),
        pos: 0,
    };
    let e_hdr_p =
        parse_export_stream(&mut fail_hdr_p, &["T"], ExportLimits::default()).unwrap_err();
    assert_eq!(e_hdr, e_hdr_p);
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
    let mut fail_body_p = FailingReader {
        prefix: pinned_header_line().into_bytes(),
        pos: 0,
    };
    let e_body_p =
        parse_export_stream(&mut fail_body_p, &["T"], ExportLimits::default()).unwrap_err();
    assert_eq!(e_body, e_body_p);
    assert_eq!(e_body.kind(), ExportErrorKind::IoError);
    *counts.entry(e_body.kind()).or_insert(0) += 1;

    for _ in 0..BODY_FUZZ_ITERATIONS {
        let (sample, targets, limits, is_random_body) =
            mutate_export_sample(&mut rng, &mut targeted_idx);
        if is_random_body {
            random_body_samples += 1;
            let text = String::from_utf8_lossy(&sample);
            for &marker in ALL_BODY_RECORD_MARKERS {
                if text.contains(marker) {
                    *marker_hits.entry(marker).or_insert(0) += 1;
                }
            }
        }
        let mut reader = BufReader::new(Cursor::new(sample.as_slice()));
        let validated = validate_export_stream(&mut reader, &targets, limits);
        let mut p_reader = BufReader::new(Cursor::new(sample.as_slice()));
        let parsed = parse_export_stream(&mut p_reader, &targets, limits);
        match (validated, parsed) {
            (Ok(v), Ok(p)) => {
                assert_eq!(p.summary(), &v);
                accepted += 1;
                assert_independent_export_framing(&sample, v.lines, v.bytes);
                assert_eq!(v.sha256, sha256(&sample));
                assert!(v.declaration_count >= 1);
            }
            (Err(err), Err(p_err)) => {
                assert_eq!(err, p_err, "validate vs parse error divergence");
                assert!(!err.to_string().is_empty());
                *counts.entry(err.kind()).or_insert(0) += 1;
            }
            (v, p) => panic!(
                "validate vs parse mode divergence: {v:?} / {:?}",
                p.map(|x| x.summary().clone())
            ),
        }
    }

    assert!(accepted > 0, "expected valid templates to be accepted");
    assert!(
        random_body_samples >= MIN_RANDOM_BODY_SAMPLES,
        "expected >= {MIN_RANDOM_BODY_SAMPLES} randomized body samples, got {random_body_samples}"
    );
    for &marker in ALL_BODY_RECORD_MARKERS {
        let hits = marker_hits.get(marker).copied().unwrap_or(0);
        assert!(
            hits > 0,
            "randomized body fuzz never exercised record marker {marker} (hits={marker_hits:?})"
        );
    }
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
    let (proof_bytes, _) = valid_export_template(0);
    let (stmt_bytes, _) = valid_export_template(2);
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

/// Analytical estimate of requested heap bytes for a parsed `JsonValue` AST
/// (excluding allocator metadata and transient parser stack frames).
///
/// Accounts for Rust std `BTreeMap` leaf nodes (capacity `2*B - 1 = 11`
/// `(String, JsonValue)` entries plus header per non-empty node, ~632 B on
/// 64-bit targets, and conservative `B = 6` minimum fill on multi-leaf maps
/// built by sequential insertion) without double-counting child `JsonValue`
/// slots already owned inside `Vec` or `BTreeMap` node buffers.
fn estimate_json_value_bytes(val: &JsonValue) -> usize {
    const BTREE_LEAF_CAP: usize = 11;
    const BTREE_MIN_LEAF_FILL: usize = 6;
    const BTREE_LEAF_BYTES: usize =
        BTREE_LEAF_CAP * (size_of::<String>() + size_of::<JsonValue>()) + 16;

    let mut stack = vec![val];
    let mut total = size_of::<JsonValue>();
    while let Some(v) = stack.pop() {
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
                if !map.is_empty() {
                    let leaf_nodes = if map.len() <= BTREE_LEAF_CAP {
                        1
                    } else {
                        map.len().div_ceil(BTREE_MIN_LEAF_FILL)
                    };
                    let mut internal_nodes = 0usize;
                    let mut level = leaf_nodes;
                    while level > 1 {
                        level = level.div_ceil(BTREE_MIN_LEAF_FILL);
                        internal_nodes += level;
                    }
                    total += (leaf_nodes + internal_nodes) * BTREE_LEAF_BYTES;
                    for (k, child) in map {
                        total += k.capacity();
                        stack.push(child);
                    }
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

    // 2. Dense flat integer array line (65,537 `,0` elements, triggering Vec capacity doubling).
    let mut dense_arr = String::from("{\"a\":[0");
    for _ in 0..65_536 {
        dense_arr.push_str(",0");
    }
    dense_arr.push_str("]}");
    let v_arr = parse_json_line(&dense_arr, 32).expect("parse dense array line");
    let est_arr = estimate_json_value_bytes(&v_arr);
    assert!(
        est_arr <= dense_arr.len() * 33,
        "dense flat array AST estimate {est_arr} exceeded 33x input {}",
        dense_arr.len()
    );

    // 3. Dense nested array `,[[0]]` (~64 KiB) and 30-deep nested array (~64 KiB, within depth 32).
    let mut nested_arr = String::from("{\"a\":[[[0]]");
    for _ in 0..10_000 {
        nested_arr.push_str(",[[0]]");
    }
    nested_arr.push_str("]}");
    let v_narr = parse_json_line(&nested_arr, 32).expect("parse nested array line");
    let est_narr = estimate_json_value_bytes(&v_narr);
    assert!(
        est_narr <= nested_arr.len() * 64,
        "nested array AST estimate {est_narr} exceeded 64x input {}",
        nested_arr.len()
    );

    let unit_deep_arr = format!("{}{}{}", "[".repeat(29), "0", "]".repeat(29));
    let mut deep_arr = format!("{{\"a\":[{unit_deep_arr}");
    for _ in 0..1_000 {
        deep_arr.push(',');
        deep_arr.push_str(&unit_deep_arr);
    }
    deep_arr.push_str("]}");
    let v_darr = parse_json_line(&deep_arr, 32).expect("parse 30-deep nested array");
    let est_darr = estimate_json_value_bytes(&v_darr);
    assert!(
        est_darr <= deep_arr.len() * 80,
        "30-deep nested array AST estimate {est_darr} exceeded 80x input {}",
        deep_arr.len()
    );

    // 4. Dense single flat objects (>= 12 keys, modeling 6-entry sequential-insert leaf splits):
    //    4,096 5-char keys, 8,556 1-2 char keys, and a 12-key 1-char-key split boundary.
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
        "dense single object AST estimate {est_obj} exceeded 32x input {}",
        dense_obj.len()
    );

    let mut short_key_obj = String::from("{");
    let mut emitted = 0usize;
    for b1 in 33u8..=126u8 {
        if matches!(b1, b'"' | b'\\') {
            continue;
        }
        if emitted > 0 {
            short_key_obj.push(',');
        }
        short_key_obj.push('"');
        short_key_obj.push(b1 as char);
        short_key_obj.push_str("\":0");
        emitted += 1;
    }
    'keys: for b1 in 33u8..=126u8 {
        if matches!(b1, b'"' | b'\\') {
            continue;
        }
        for b2 in 33u8..=126u8 {
            if matches!(b2, b'"' | b'\\') {
                continue;
            }
            short_key_obj.push(',');
            short_key_obj.push('"');
            short_key_obj.push(b1 as char);
            short_key_obj.push(b2 as char);
            short_key_obj.push_str("\":0");
            emitted += 1;
            if emitted == 8_556 {
                break 'keys;
            }
        }
    }
    assert_eq!(emitted, 8_556);
    short_key_obj.push('}');
    let v_short = parse_json_line(&short_key_obj, 32).expect("parse 8556-key object line");
    match &v_short {
        JsonValue::Object(map) => assert_eq!(map.len(), 8_556),
        other => panic!("expected JsonValue::Object, got {other:?}"),
    }
    let est_short = estimate_json_value_bytes(&v_short);
    assert!(
        est_short <= short_key_obj.len() * 32,
        "8556-key single object AST estimate {est_short} exceeded 32x input {}",
        short_key_obj.len()
    );

    let split_obj = "{\"a\":0,\"b\":0,\"c\":0,\"d\":0,\"e\":0,\"f\":0,\"g\":0,\"h\":0,\"i\":0,\"j\":0,\"k\":0,\"l\":0}";
    let v_split = parse_json_line(split_obj, 32).expect("parse 12-key split object");
    let est_split = estimate_json_value_bytes(&v_split);
    assert!(
        est_split <= split_obj.len() * 32,
        "12-key split object AST estimate {est_split} exceeded 32x input {}",
        split_obj.len()
    );

    // 5. Worst-case tiny non-empty objects `,{"":0}` (~64 KiB) and 30-deep nested objects (~64 KiB):
    //    each 1-key BTreeMap allocates a full 11-entry leaf node (~632 B on 64-bit).
    let mut tiny_objs = String::from("{\"a\":[{\"\":0}");
    for _ in 0..9_000 {
        tiny_objs.push_str(",{\"\":0}");
    }
    tiny_objs.push_str("]}");
    let v_tiny = parse_json_line(&tiny_objs, 32).expect("parse tiny objects line");
    let est_tiny = estimate_json_value_bytes(&v_tiny);
    assert!(
        est_tiny <= tiny_objs.len() * 128,
        "tiny objects AST estimate {est_tiny} exceeded 128x input {}",
        tiny_objs.len()
    );
    assert!(
        est_tiny >= tiny_objs.len() * 64,
        "sanity check: tiny objects AST estimate {est_tiny} unexpectedly low for {}",
        tiny_objs.len()
    );

    let unit_deep_obj = format!("{}{}{}", "{\"\":".repeat(29), "0", "}".repeat(29));
    let mut deep_objs = format!("{{\"a\":[{unit_deep_obj}");
    for _ in 0..400 {
        deep_objs.push(',');
        deep_objs.push_str(&unit_deep_obj);
    }
    deep_objs.push_str("]}");
    let v_dobj = parse_json_line(&deep_objs, 32).expect("parse 30-deep nested objects");
    let est_dobj = estimate_json_value_bytes(&v_dobj);
    assert!(
        est_dobj <= deep_objs.len() * 136,
        "30-deep nested objects AST estimate {est_dobj} exceeded 136x input {}",
        deep_objs.len()
    );
    assert!(
        est_dobj >= deep_objs.len() * 96,
        "sanity check: 30-deep nested objects AST estimate {est_dobj} unexpectedly low for {}",
        deep_objs.len()
    );
}
