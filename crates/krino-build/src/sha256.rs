//! Pure-Rust FIPS 180-4 SHA-256 streaming hasher and bounded regular-file hashing.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fmt;
use std::fs::{self, File};
use std::io::{self, Read};
#[cfg(unix)]
use std::os::unix::fs::MetadataExt;
use std::path::{Path, PathBuf};

const H0: [u32; 8] = [
    0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
];
const K: [u32; 64] = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
];

#[derive(Clone, Debug)]
pub struct Sha256 {
    state: [u32; 8],
    buf: [u8; 64],
    buf_len: usize,
    total_len: u64,
}

impl Default for Sha256 {
    fn default() -> Self {
        Self::new()
    }
}

impl Sha256 {
    pub const fn new() -> Self {
        Self {
            state: H0,
            buf: [0; 64],
            buf_len: 0,
            total_len: 0,
        }
    }

    pub fn update(&mut self, mut data: &[u8]) {
        self.total_len = self.total_len.wrapping_add(data.len() as u64);
        while !data.is_empty() {
            if self.buf_len == 0 && data.len() >= 64 {
                let (head, rest) = data.split_at(64);
                self.compress(head.try_into().expect("64B"));
                data = rest;
                continue;
            }
            let take = (64 - self.buf_len).min(data.len());
            self.buf[self.buf_len..self.buf_len + take].copy_from_slice(&data[..take]);
            self.buf_len += take;
            data = &data[take..];
            if self.buf_len == 64 {
                self.compress(self.buf);
                self.buf_len = 0;
            }
        }
    }

    pub fn finalize(mut self) -> [u8; 32] {
        let bits = self.total_len.wrapping_mul(8);
        self.buf[self.buf_len] = 0x80;
        self.buf_len += 1;
        if self.buf_len > 56 {
            self.buf[self.buf_len..].fill(0);
            self.compress(self.buf);
            self.buf_len = 0;
        }
        self.buf[self.buf_len..56].fill(0);
        self.buf[56..64].copy_from_slice(&bits.to_be_bytes());
        self.compress(self.buf);
        let mut out = [0u8; 32];
        for (dst, &w) in out.as_chunks_mut::<4>().0.iter_mut().zip(&self.state) {
            *dst = w.to_be_bytes();
        }
        out
    }

    pub fn finalize_hex(self) -> String {
        format_hex(&self.finalize())
    }

    fn compress(&mut self, block: [u8; 64]) {
        let mut w = [0u32; 64];
        for (d, c) in w[..16].iter_mut().zip(block.as_chunks::<4>().0) {
            *d = u32::from_be_bytes(*c);
        }
        for i in 16..64 {
            let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
            let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16]
                .wrapping_add(s0)
                .wrapping_add(w[i - 7])
                .wrapping_add(s1);
        }
        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut h] = self.state;
        for (&wi, &ki) in w.iter().zip(&K) {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ ((!e) & g);
            let t1 = h
                .wrapping_add(s1)
                .wrapping_add(ch)
                .wrapping_add(ki)
                .wrapping_add(wi);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let t2 = s0.wrapping_add((a & b) ^ (a & c) ^ (b & c));
            (h, g, f, e, d, c, b, a) = (g, f, e, d.wrapping_add(t1), c, b, a, t1.wrapping_add(t2));
        }
        for (s, v) in self.state.iter_mut().zip([a, b, c, d, e, f, g, h]) {
            *s = s.wrapping_add(v);
        }
    }
}

pub fn sha256_bytes(data: &[u8]) -> [u8; 32] {
    let mut h = Sha256::new();
    h.update(data);
    h.finalize()
}

pub fn format_hex(digest: &[u8; 32]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(64);
    for &b in digest {
        out.push(HEX[(b >> 4) as usize] as char);
        out.push(HEX[(b & 0x0f) as usize] as char);
    }
    out
}

pub fn sha256_hex(data: &[u8]) -> String {
    format_hex(&sha256_bytes(data))
}

pub fn is_valid_sha256_hex(text: &str) -> bool {
    text.len() == 64 && text.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
}

#[derive(Debug)]
pub enum FileHashError {
    NotRegularFile(PathBuf),
    TooLarge {
        path: PathBuf,
        actual: u64,
        limit: u64,
    },
    Io {
        path: PathBuf,
        source: io::Error,
    },
}

impl fmt::Display for FileHashError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::NotRegularFile(p) => write!(f, "'{}' is not a regular file", p.display()),
            Self::TooLarge {
                path,
                actual,
                limit,
            } => write!(f, "'{}' ({actual} B) > {limit} B", path.display()),
            Self::Io { path, source } => write!(f, "hash '{}': {source}", path.display()),
        }
    }
}

impl Error for FileHashError {}

fn open_verified_regular_file(path: &Path, limit: u64) -> Result<(File, u64), FileHashError> {
    use FileHashError as E;
    let p = || path.to_path_buf();
    let io_e = |source| E::Io { path: p(), source };
    let lm = fs::symlink_metadata(path).map_err(io_e)?;
    if !lm.is_file() {
        return Err(E::NotRegularFile(p()));
    }
    if lm.len() > limit {
        return Err(E::TooLarge {
            path: p(),
            actual: lm.len(),
            limit,
        });
    }
    let file = File::open(path).map_err(io_e)?;
    let fm = file.metadata().map_err(io_e)?;
    #[cfg(unix)]
    let same = (lm.dev(), lm.ino()) == (fm.dev(), fm.ino());
    #[cfg(not(unix))]
    let same = true;
    if !fm.is_file() || !same {
        return Err(E::NotRegularFile(p()));
    }
    Ok((file, lm.len()))
}

/// Hashes a regular file without following symlinks, enforcing `limit`.
pub fn sha256_regular_file_bounded(
    path: &Path,
    limit: u64,
) -> Result<(u64, String), FileHashError> {
    use FileHashError as E;
    let (mut file, _) = open_verified_regular_file(path, limit)?;
    let p = || path.to_path_buf();
    let io_e = |source| E::Io { path: p(), source };
    let (mut h, mut buf, mut total) = (Sha256::new(), [0u8; 16 * 1024], 0u64);
    loop {
        let n = file.read(&mut buf).map_err(io_e)?;
        if n == 0 {
            return Ok((total, h.finalize_hex()));
        }
        total = total.saturating_add(n as u64);
        if total > limit {
            return Err(E::TooLarge {
                path: p(),
                actual: total,
                limit,
            });
        }
        h.update(&buf[..n]);
    }
}

/// Reads a regular file into memory without following symlinks, enforcing `limit`.
pub fn read_regular_file_bounded(path: &Path, limit: u64) -> Result<Vec<u8>, FileHashError> {
    use FileHashError as E;
    let (mut file, len) = open_verified_regular_file(path, limit)?;
    let p = || path.to_path_buf();
    let io_e = |source| E::Io { path: p(), source };
    let cap = usize::try_from(len).unwrap_or(0);
    let (mut out, mut buf, mut total) = (Vec::with_capacity(cap), [0u8; 16 * 1024], 0u64);
    loop {
        let n = file.read(&mut buf).map_err(io_e)?;
        if n == 0 {
            return Ok(out);
        }
        total = total.saturating_add(n as u64);
        if total > limit {
            return Err(E::TooLarge {
                path: p(),
                actual: total,
                limit,
            });
        }
        out.extend_from_slice(&buf[..n]);
    }
}
