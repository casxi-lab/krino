//! Canonical `krino.seal/0` export sealing, `.olean` dual defense, safe private
//! handoff opening (`open_for_check`), and post-check reverification.
//!
//! `open_for_check` copies verified files into a private `0o700` directory with
//! mode `0o400` to reduce accidental host tampering risk; it does not provide
//! OS or hardware isolation.

use std::collections::HashSet;
use std::fmt::{self, Write as _};
use std::fs::{self, DirBuilder, File, OpenOptions};
use std::io::{self, BufReader, Read, Write};
use std::path::{Component, Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{SystemTime, UNIX_EPOCH};

use crate::export::{self, ExportErrorKind, ExportLimits};
use crate::jcs::{self, JCS_MAX_SAFE_INT, JcsError, JcsErrorKind};
use crate::json::{self, JsonObj, JsonValue};
use crate::sha256::{Digest, Sha256};
use crate::whitelist::ExportHeader;

/// Schema identifier written to every sealed export manifest.
pub const SEAL_SCHEMA: &str = "krino.seal/0";
/// Five-byte file magic carried by Lean `.olean` runtime dumps.
pub const OLEAN_MAGIC: &[u8; 5] = b"olean";
/// Maximum raw byte length of a sealed manifest file (1 MiB).
pub const MAX_MANIFEST_BYTES: usize = 1024 * 1024;

const MAX_SAFE_U64: u64 = JCS_MAX_SAFE_INT as u64;
const MANIFEST_FILENAME: &str = "manifest.json";

/// Returns `true` if any normal path component names a `.olean` artifact
/// (`.olean`, `*.olean`, `*.olean.*`, case-insensitive).
pub fn is_forbidden_olean_path(path: &Path) -> bool {
    path.components().any(|comp| {
        let Component::Normal(name) = comp else {
            return false;
        };
        let lower = name.to_string_lossy().to_ascii_lowercase();
        lower == ".olean" || lower.ends_with(".olean") || lower.contains(".olean.")
    })
}

macro_rules! define_seal_error_kinds {
    ( $( $v:ident => $l:literal, )+ ) => {
        /// Machine-readable reason sealing, opening, or reverifying a handoff failed.
        #[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
        pub enum SealErrorKind {
            $( $v, )+
            InvalidCanonicalJson(JcsErrorKind),
            ExportValidation(ExportErrorKind),
        }
        impl fmt::Display for SealErrorKind {
            fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                match self {
                    $( Self::$v => f.write_str($l), )+
                    Self::InvalidCanonicalJson(k) => write!(f, "invalid canonical manifest JSON ({k})"),
                    Self::ExportValidation(k) => write!(f, "export validation failed ({k})"),
                }
            }
        }
    };
}

define_seal_error_kinds! {
    IoError => "io error",
    OleanPathRejected => "forbidden .olean path",
    OleanMagicRejected => "forbidden .olean file magic",
    SymlinkRejected => "symlink rejected",
    DirectoryRejected => "directory rejected",
    NotRegularFile => "non-regular file rejected",
    ManifestTooLarge => "manifest exceeds byte limit",
    InvalidManifest => "invalid seal manifest schema",
    UnsupportedCompression => "unsupported seal compression",
    SealDigestMismatch => "seal digest mismatch",
    ExportMismatch => "export file does not match manifest",
}

use SealErrorKind as S;

define_error!(
    "Error returned by sealing, handoff opening, or post-check reverification.",
    SealError,
    SealErrorKind
);

fn serr(k: S) -> SealError {
    SealError::new(k, k.to_string())
}
fn req(ok: bool, k: S) -> Result<(), SealError> {
    ok.then_some(()).ok_or_else(|| serr(k))
}
fn bad<T>(opt: Option<T>) -> Result<T, SealError> {
    opt.ok_or_else(|| serr(S::InvalidManifest))
}
fn io_err(p: &Path, e: io::Error) -> SealError {
    SealError::new(S::IoError, format!("{}: {e}", p.display()))
}
fn map_jcs(e: JcsError) -> SealError {
    SealError::new(S::InvalidCanonicalJson(e.kind()), e.message())
}
fn take_digest(o: &mut JsonObj, k: &str) -> Result<Digest, SealError> {
    Digest::from_hex(&bad(o.str(k))?).map_err(|_| serr(S::InvalidManifest))
}

/// Digest and framing metadata for one sealed export file.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExportFileEntry {
    pub file: String,
    pub bytes: u64,
    pub lines: u64,
    pub sha256: Digest,
}

/// Half-open UTF-8 byte span `[start, end)` for statement-side rewrites.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RewriteSpan {
    pub start: u64,
    pub end: u64,
}

/// Canonical `krino.seal/0` manifest binding proof and optional statement exports.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SealManifest {
    pub schema: String,
    pub header: ExportHeader,
    pub proof: ExportFileEntry,
    pub statement: Option<ExportFileEntry>,
    pub targets: Vec<String>,
    pub rewrite_spans: Option<Vec<RewriteSpan>>,
    pub source_sha256: Digest,
    pub toolchain_version: String,
    pub toolchain_githash: String,
    pub exporter_sha256: Digest,
    pub compile_job_id: u64,
    pub compression: Option<String>,
}

impl SealManifest {
    /// Encodes canonical JCS (writing explicit `null` for absent optional
    /// fields) and returns `(canonical_json, sha256)`.
    pub fn to_canonical_json(&self) -> Result<(String, Digest), SealError> {
        self.validate()?;
        let mut o = String::with_capacity(512);
        let h = &self.header;
        let put_kv = |o: &mut String, pre: &str, v: &str| {
            o.push_str(pre);
            json::write_json_string(o, v);
        };
        let put_ent = |o: &mut String, e: &ExportFileEntry| {
            let _ = write!(o, "{{\"bytes\":{},\"file\":", e.bytes);
            json::write_json_string(o, &e.file);
            let _ = write!(o, ",\"lines\":{},\"sha256\":\"{}\"}}", e.lines, e.sha256);
        };
        let _ = write!(
            o,
            "{{\"compile_job_id\":{},\"compression\":null,\"exporter_sha256\":\"{}\",\"header\":{{\"exporter\":{{",
            self.compile_job_id, self.exporter_sha256
        );
        put_kv(&mut o, "\"name\":", &h.exporter_name);
        put_kv(&mut o, ",\"version\":", &h.exporter_version);
        put_kv(&mut o, "},\"format\":{\"version\":", &h.format_version);
        put_kv(&mut o, "},\"lean\":{\"githash\":", &h.lean_githash);
        put_kv(&mut o, ",\"version\":", &h.lean_version);
        o.push_str("}},\"proof\":");
        put_ent(&mut o, &self.proof);
        o.push_str(",\"rewrite_spans\":");
        if let Some(spans) = &self.rewrite_spans {
            o.push('[');
            for (i, s) in spans.iter().enumerate() {
                let sep = if i > 0 { "," } else { "" };
                let _ = write!(o, "{sep}{{\"end\":{},\"start\":{}}}", s.end, s.start);
            }
            o.push(']');
        } else {
            o.push_str("null");
        }
        put_kv(&mut o, ",\"schema\":", &self.schema);
        let _ = write!(
            o,
            ",\"source_sha256\":\"{}\",\"statement\":",
            self.source_sha256
        );
        match &self.statement {
            Some(st) => put_ent(&mut o, st),
            None => o.push_str("null"),
        }
        o.push_str(",\"targets\":[");
        for (i, t) in self.targets.iter().enumerate() {
            put_kv(&mut o, if i > 0 { "," } else { "" }, t);
        }
        put_kv(
            &mut o,
            "],\"toolchain\":{\"githash\":",
            &self.toolchain_githash,
        );
        put_kv(&mut o, ",\"version\":", &self.toolchain_version);
        o.push_str("}}");
        let (_, digest) = jcs::verify_canonical_jcs_bytes(o.as_bytes()).map_err(map_jcs)?;
        Ok((o, digest))
    }
    /// Requires `raw` to equal canonical JCS byte-for-byte, parses the exact
    /// `krino.seal/0` schema, and returns `(manifest, sha256(raw))`.
    pub fn from_canonical_json_bytes(raw: &[u8]) -> Result<(Self, Digest), SealError> {
        let (val, digest) = jcs::verify_canonical_jcs_bytes(raw).map_err(map_jcs)?;
        let manifest = Self::from_json(val)?;
        manifest.validate()?;
        Ok((manifest, digest))
    }
    fn validate(&self) -> Result<(), SealError> {
        let h = &self.header;
        let ok = self.schema == SEAL_SCHEMA
            && h.first_mismatch().is_none()
            && self.toolchain_version == h.lean_version
            && self.toolchain_githash == h.lean_githash
            && self.compile_job_id <= MAX_SAFE_U64
            && !self.targets.is_empty();
        req(ok, S::InvalidManifest)?;
        validate_entry(&self.proof)?;
        if let Some(ref st) = self.statement {
            validate_entry(st)?;
            req(st.file != self.proof.file, S::InvalidManifest)?;
        }
        let mut seen = HashSet::with_capacity(self.targets.len());
        req(
            self.targets
                .iter()
                .all(|t| export::is_valid_target_name(t) && seen.insert(t.as_str())),
            S::InvalidManifest,
        )?;
        if let Some(ref spans) = self.rewrite_spans {
            let ok = !spans.is_empty()
                && spans
                    .iter()
                    .all(|s| s.start < s.end && s.end <= MAX_SAFE_U64)
                && spans.windows(2).all(|w| w[0].end <= w[1].start);
            req(ok, S::InvalidManifest)?;
        }
        req(self.compression.is_none(), S::UnsupportedCompression)
    }

    fn from_json(value: JsonValue) -> Result<Self, SealError> {
        let keys = "schema header proof statement targets rewrite_spans source_sha256 toolchain exporter_sha256 compile_job_id compression";
        let mut r = bad(JsonObj::exact(value, keys))?;
        let mut ho = bad(r.obj("header", "exporter format lean"))?;
        let mut exp = bad(ho.obj("exporter", "name version"))?;
        let mut fo = bad(ho.obj("format", "version"))?;
        let mut lo = bad(ho.obj("lean", "version githash"))?;
        let mut tc = bad(r.obj("toolchain", "version githash"))?;
        let entry = |v: JsonValue| -> Result<ExportFileEntry, SealError> {
            let mut o = bad(JsonObj::exact(v, "file bytes lines sha256"))?;
            Ok(ExportFileEntry {
                file: bad(o.str("file"))?,
                bytes: bad(o.u64("bytes"))?,
                lines: bad(o.u64("lines"))?,
                sha256: take_digest(&mut o, "sha256")?,
            })
        };
        let mut targets = Vec::new();
        for item in bad(r.arr("targets"))? {
            let JsonValue::String(s) = item else {
                return Err(serr(S::InvalidManifest));
            };
            targets.push(s);
        }
        let rewrite_spans = match bad(r.take("rewrite_spans"))? {
            JsonValue::Null => None,
            JsonValue::Array(items) => {
                let mut spans = Vec::with_capacity(items.len());
                for it in items {
                    let mut o = bad(JsonObj::exact(it, "start end"))?;
                    spans.push(RewriteSpan {
                        start: bad(o.u64("start"))?,
                        end: bad(o.u64("end"))?,
                    });
                }
                Some(spans)
            }
            _ => return Err(serr(S::InvalidManifest)),
        };
        Ok(Self {
            schema: bad(r.str("schema"))?,
            header: ExportHeader {
                exporter_name: bad(exp.str("name"))?,
                exporter_version: bad(exp.str("version"))?,
                format_version: bad(fo.str("version"))?,
                lean_version: bad(lo.str("version"))?,
                lean_githash: bad(lo.str("githash"))?,
            },
            proof: entry(bad(r.take("proof"))?)?,
            statement: match bad(r.take("statement"))? {
                JsonValue::Null => None,
                v => Some(entry(v)?),
            },
            targets,
            rewrite_spans,
            source_sha256: take_digest(&mut r, "source_sha256")?,
            toolchain_version: bad(tc.str("version"))?,
            toolchain_githash: bad(tc.str("githash"))?,
            exporter_sha256: take_digest(&mut r, "exporter_sha256")?,
            compile_job_id: bad(r.u64("compile_job_id"))?,
            compression: match bad(r.take("compression"))? {
                JsonValue::Null => None,
                JsonValue::String(s) => Some(s),
                _ => return Err(serr(S::InvalidManifest)),
            },
        })
    }
}

/// Inputs for sealing a proof export (and optional statement export).
#[derive(Clone, Debug)]
pub struct SealBundleRequest<'a> {
    pub output_dir: &'a Path,
    pub proof_filename: &'a str,
    pub proof_bytes: &'a [u8],
    pub statement: Option<(&'a str, &'a [u8])>,
    pub targets: &'a [&'a str],
    pub rewrite_spans: Option<Vec<RewriteSpan>>,
    pub source_sha256: Digest,
    pub exporter_sha256: Digest,
    pub compile_job_id: u64,
    pub limits: ExportLimits,
}

/// Artifacts written and returned by [`seal_export_bundle`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SealedBundle {
    pub manifest: SealManifest,
    pub manifest_bytes: Vec<u8>,
    pub seal_digest: Digest,
    pub manifest_path: PathBuf,
    pub proof_path: PathBuf,
    pub statement_path: Option<PathBuf>,
}

/// Validates proof (and optional statement) exports, writes them alongside a
/// canonical JCS `manifest.json`, and returns the sealed bundle and digest.
pub fn seal_export_bundle(r: &SealBundleRequest<'_>) -> Result<SealedBundle, SealError> {
    req(!is_forbidden_olean_path(r.output_dir), S::OleanPathRejected)?;
    let check = |file: &str, bytes: &[u8]| -> Result<(ExportHeader, ExportFileEntry), SealError> {
        validate_filename(file)?;
        req(!bytes.starts_with(OLEAN_MAGIC), S::OleanMagicRejected)?;
        let mut cur = bytes;
        let v = export::validate_export_stream(&mut cur, r.targets, r.limits)
            .map_err(|e| SealError::new(S::ExportValidation(e.kind()), e.to_string()))?;
        let entry = ExportFileEntry {
            file: file.to_string(),
            bytes: v.bytes,
            lines: v.lines,
            sha256: v.sha256,
        };
        Ok((v.header, entry))
    };
    let (header, proof) = check(r.proof_filename, r.proof_bytes)?;
    let stmt = r
        .statement
        .map(|(f, b)| {
            req(f != r.proof_filename, S::InvalidManifest)?;
            check(f, b).map(|(_, e)| (f, b, e))
        })
        .transpose()?;
    let manifest = SealManifest {
        schema: SEAL_SCHEMA.to_string(),
        toolchain_version: header.lean_version.clone(),
        toolchain_githash: header.lean_githash.clone(),
        header,
        proof,
        statement: stmt.as_ref().map(|(_, _, e)| e.clone()),
        targets: r.targets.iter().map(|t| (*t).to_string()).collect(),
        rewrite_spans: r.rewrite_spans.clone(),
        source_sha256: r.source_sha256,
        exporter_sha256: r.exporter_sha256,
        compile_job_id: r.compile_job_id,
        compression: None,
    };
    let (canon, seal_digest) = manifest.to_canonical_json()?;
    let manifest_bytes = canon.into_bytes();
    ensure_dir(r.output_dir, true)?;
    let mut written = Vec::with_capacity(3);
    let mut put = |f: &str, b: &[u8]| -> Result<PathBuf, SealError> {
        let p = write_new_file(&r.output_dir.join(f), b, false)?;
        written.push(p.clone());
        Ok(p)
    };
    let paths = (|| -> Result<_, SealError> {
        let proof_path = put(r.proof_filename, r.proof_bytes)?;
        let statement_path = stmt.map(|(f, b, _)| put(f, b)).transpose()?;
        let manifest_path = put(MANIFEST_FILENAME, &manifest_bytes)?;
        Ok((proof_path, statement_path, manifest_path))
    })();
    let (proof_path, statement_path, manifest_path) = match paths {
        Ok(p) => p,
        Err(e) => {
            for p in written {
                let _ = fs::remove_file(p);
            }
            return Err(e);
        }
    };
    Ok(SealedBundle {
        manifest,
        manifest_bytes,
        seal_digest,
        manifest_path,
        proof_path,
        statement_path,
    })
}

/// Verified private copy of a sealed export bundle. Dropped directories are removed.
#[derive(Debug)]
pub struct CheckedHandoff {
    manifest: SealManifest,
    seal_digest: Digest,
    private_dir: PathBuf,
    manifest_path: PathBuf,
    proof_path: PathBuf,
    statement_path: Option<PathBuf>,
}

impl CheckedHandoff {
    pub fn manifest(&self) -> &SealManifest {
        &self.manifest
    }
    pub fn seal_digest(&self) -> Digest {
        self.seal_digest
    }
    pub fn private_dir(&self) -> &Path {
        &self.private_dir
    }
    pub fn manifest_path(&self) -> &Path {
        &self.manifest_path
    }
    pub fn proof_path(&self) -> &Path {
        &self.proof_path
    }
    pub fn statement_path(&self) -> Option<&Path> {
        self.statement_path.as_deref()
    }

    /// Re-opens every private file via no-follow opens, rejects `.olean` paths
    /// and magic, and re-verifies canonical JCS, seal digest, byte lengths, and SHA-256.
    pub fn reverify_after_check(&self) -> Result<(), SealError> {
        ensure_dir(&self.private_dir, false)?;
        let raw = read_manifest(&self.manifest_path)?;
        let (parsed, digest) = SealManifest::from_canonical_json_bytes(&raw)?;
        req(digest == self.seal_digest, S::SealDigestMismatch)?;
        req(parsed == self.manifest, S::ExportMismatch)?;
        let stmt = self
            .statement_path
            .as_ref()
            .zip(self.manifest.statement.as_ref());
        for (p, e) in [Some((&self.proof_path, &self.manifest.proof)), stmt]
            .into_iter()
            .flatten()
        {
            let src = open_no_follow(p)?;
            let (b, d) = stream_hash_no_olean(p, src, None, e.bytes, S::ExportMismatch)?;
            req(b == e.bytes && d == e.sha256, S::ExportMismatch)?;
        }
        Ok(())
    }
}

impl Drop for CheckedHandoff {
    fn drop(&mut self) {
        remove_private_dir(&self.private_dir);
    }
}

/// Opens a sealed bundle, verifies canonical JCS manifest and `expected_seal_digest`,
/// copies files into a private `0o700` directory with mode `0o400`, and re-validates
/// every copied export stream.
pub fn open_for_check(
    manifest_path: &Path,
    handoff_dir: &Path,
    private_parent: &Path,
    expected_seal_digest: Digest,
    limits: ExportLimits,
) -> Result<CheckedHandoff, SealError> {
    for p in [manifest_path, handoff_dir, private_parent] {
        req(!is_forbidden_olean_path(p), S::OleanPathRejected)?;
    }
    ensure_dir(handoff_dir, false)?;
    ensure_dir(private_parent, false)?;

    let raw = read_manifest(manifest_path)?;
    let (manifest, seal_digest) = SealManifest::from_canonical_json_bytes(&raw)?;
    req(seal_digest == expected_seal_digest, S::SealDigestMismatch)?;

    let priv_dir = create_private_dir(private_parent)?;
    let res = (|| -> Result<CheckedHandoff, SealError> {
        let priv_manifest = write_new_file(&priv_dir.join(MANIFEST_FILENAME), &raw, true)?;
        let tgs: Vec<&str> = manifest.targets.iter().map(String::as_str).collect();
        let copy = |e: &ExportFileEntry| -> Result<PathBuf, SealError> {
            req(
                e.bytes <= limits.max_total_bytes,
                S::ExportValidation(ExportErrorKind::TotalSizeExceeded),
            )?;
            let (src_p, dst_p) = (handoff_dir.join(&e.file), priv_dir.join(&e.file));
            let mut dest = create_priv_file(&dst_p)?;
            let src = open_no_follow(&src_p)?;
            let (b, d) = stream_hash_no_olean(
                &src_p,
                src,
                Some((&dst_p, &mut dest)),
                e.bytes,
                S::ExportMismatch,
            )?;
            dest.flush().map_err(|err| io_err(&dst_p, err))?;
            drop(dest);
            set_mode(&dst_p, 0o400)?;
            req(b == e.bytes && d == e.sha256, S::ExportMismatch)?;
            let mut r = BufReader::new(open_no_follow(&dst_p)?);
            let v = export::validate_export_stream(&mut r, &tgs, limits)
                .map_err(|err| SealError::new(S::ExportValidation(err.kind()), err.to_string()))?;
            let ok = v.header == manifest.header
                && v.bytes == e.bytes
                && v.lines == e.lines
                && v.sha256 == e.sha256;
            req(ok, S::ExportMismatch)?;
            Ok(dst_p)
        };
        let proof_path = copy(&manifest.proof)?;
        let statement_path = manifest.statement.as_ref().map(copy).transpose()?;
        Ok(CheckedHandoff {
            manifest,
            seal_digest,
            private_dir: priv_dir.clone(),
            manifest_path: priv_manifest,
            proof_path,
            statement_path,
        })
    })();
    if res.is_err() {
        remove_private_dir(&priv_dir);
    }
    res
}

fn stream_hash_no_olean(
    src_path: &Path,
    mut src: File,
    mut sink: Option<(&Path, &mut dyn Write)>,
    max_bytes: u64,
    over_kind: S,
) -> Result<(u64, Digest), SealError> {
    let mut hasher = Sha256::new();
    let (mut total, mut magic, mut mlen, mut buf) = (0u64, [0u8; 5], 0usize, [0u8; 8192]);
    loop {
        let n = match src.read(&mut buf) {
            Ok(0) => break,
            Ok(n) => n,
            Err(e) if e.kind() == io::ErrorKind::Interrupted => continue,
            Err(e) => return Err(io_err(src_path, e)),
        };
        let chunk = &buf[..n];
        if mlen < 5 {
            let take = (5 - mlen).min(chunk.len());
            magic[mlen..mlen + take].copy_from_slice(&chunk[..take]);
            mlen += take;
            req(mlen < 5 || &magic != OLEAN_MAGIC, S::OleanMagicRejected)?;
        }
        total = total.saturating_add(n as u64);
        req(total <= max_bytes, over_kind)?;
        if let Some((dp, d)) = sink.as_mut() {
            d.write_all(chunk).map_err(|e| io_err(dp, e))?;
        }
        hasher.update(chunk);
    }
    Ok((total, hasher.finalize()))
}
fn read_manifest(path: &Path) -> Result<Vec<u8>, SealError> {
    let (mut raw, cap, src) = (Vec::new(), MAX_MANIFEST_BYTES as u64, open_no_follow(path)?);
    stream_hash_no_olean(path, src, Some((path, &mut raw)), cap, S::ManifestTooLarge)?;
    Ok(raw)
}
fn open_no_follow(path: &Path) -> Result<File, SealError> {
    let check_ft = |m: io::Result<fs::Metadata>| -> Result<(), SealError> {
        let ft = m.map_err(|e| io_err(path, e))?.file_type();
        req(!ft.is_symlink(), S::SymlinkRejected)?;
        req(!ft.is_dir(), S::DirectoryRejected)?;
        req(ft.is_file(), S::NotRegularFile)
    };
    req(!is_forbidden_olean_path(path), S::OleanPathRejected)?;
    #[cfg(not(unix))]
    check_ft(fs::symlink_metadata(path))?;
    let mut opts = OpenOptions::new();
    opts.read(true);
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt;
        opts.custom_flags(libc::O_NOFOLLOW | libc::O_NONBLOCK);
    }
    let file = opts.open(path).map_err(|e| {
        #[cfg(unix)]
        if e.raw_os_error() == Some(libc::ELOOP) {
            return serr(S::SymlinkRejected);
        }
        io_err(path, e)
    })?;
    check_ft(file.metadata())?;
    Ok(file)
}
fn ensure_dir(path: &Path, create: bool) -> Result<(), SealError> {
    match fs::symlink_metadata(path) {
        Ok(m) if m.file_type().is_symlink() => Err(serr(S::SymlinkRejected)),
        Ok(m) if !m.is_dir() => Err(serr(S::IoError)),
        Ok(_) => Ok(()),
        Err(e) if create && e.kind() == io::ErrorKind::NotFound => {
            fs::create_dir_all(path).map_err(|err| io_err(path, err))
        }
        Err(e) => Err(io_err(path, e)),
    }
}
fn create_private_dir(parent: &Path) -> Result<PathBuf, SealError> {
    static COUNTER: AtomicU64 = AtomicU64::new(0);
    let pid = std::process::id();
    let ns = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map_or(0, |d| d.as_nanos());
    for _ in 0..1024 {
        let seq = COUNTER.fetch_add(1, Ordering::Relaxed);
        let dir = parent.join(format!("krino-check-{pid}-{ns:x}-{seq}"));
        let mut b = DirBuilder::new();
        #[cfg(unix)]
        {
            use std::os::unix::fs::DirBuilderExt;
            b.mode(0o700);
        }
        match b.create(&dir) {
            Ok(()) => {
                if let Err(e) = set_mode(&dir, 0o700) {
                    let _ = fs::remove_dir(&dir);
                    return Err(e);
                }
                return Ok(dir);
            }
            Err(e) if e.kind() == io::ErrorKind::AlreadyExists => continue,
            Err(e) => return Err(io_err(&dir, e)),
        }
    }
    Err(serr(S::IoError))
}

fn create_priv_file(path: &Path) -> Result<File, SealError> {
    let mut opts = OpenOptions::new();
    opts.write(true).create_new(true);
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt;
        opts.mode(0o600);
    }
    opts.open(path).map_err(|e| io_err(path, e))
}
fn write_new_file(path: &Path, bytes: &[u8], read_only: bool) -> Result<PathBuf, SealError> {
    let mut f = create_priv_file(path)?;
    f.write_all(bytes)
        .and_then(|()| f.flush())
        .map_err(|e| io_err(path, e))?;
    drop(f);
    if read_only {
        set_mode(path, 0o400)?;
    }
    Ok(path.to_path_buf())
}
fn set_mode(path: &Path, mode: u32) -> Result<(), SealError> {
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        fs::set_permissions(path, fs::Permissions::from_mode(mode)).map_err(|e| io_err(path, e))
    }
    #[cfg(not(unix))]
    if mode == 0o400 {
        let mut perms = fs::metadata(path)
            .map_err(|e| io_err(path, e))?
            .permissions();
        perms.set_readonly(true);
        fs::set_permissions(path, perms).map_err(|e| io_err(path, e))
    } else {
        Ok(())
    }
}
fn remove_private_dir(dir: &Path) {
    #[cfg(not(unix))]
    if let Ok(entries) = fs::read_dir(dir) {
        for p in entries.flatten().map(|e| e.path()) {
            if let Ok(mut perms) = fs::symlink_metadata(&p).map(|m| m.permissions())
                && perms.readonly()
            {
                perms.set_readonly(false);
                let _ = fs::set_permissions(&p, perms);
            }
        }
    }
    let _ = fs::remove_dir_all(dir);
}
fn validate_filename(name: &str) -> Result<(), SealError> {
    let path = Path::new(name);
    let mut c = path.components();
    let bad_ch = name.is_empty()
        || matches!(name, "." | ".." | MANIFEST_FILENAME)
        || name.contains(['/', '\\', '\0'])
        || name.bytes().any(|b| b < 0x20 || b == 0x7F);
    let ok = !bad_ch && matches!((c.next(), c.next()), (Some(Component::Normal(_)), None));
    req(ok, S::InvalidManifest)?;
    req(!is_forbidden_olean_path(path), S::OleanPathRejected)
}
fn validate_entry(e: &ExportFileEntry) -> Result<(), SealError> {
    validate_filename(&e.file)?;
    let ok = (1..=MAX_SAFE_U64).contains(&e.bytes) && (2..=MAX_SAFE_U64).contains(&e.lines);
    req(ok, S::InvalidManifest)
}
