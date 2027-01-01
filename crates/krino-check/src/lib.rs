#![forbid(unsafe_code)]

//! Trusted export validation and sealing primitives for krino: pinned header
//! verification ([`whitelist`], [`header`]), strict RFC 8259 JSON ([`json`]),
//! FIPS 180-4 SHA-256 ([`sha256`]), RFC 8785 canonical JCS ([`jcs`]), streaming
//! format 3.1.0 closure checking ([`export`]), `krino.seal/0` sealing with
//! `.olean` dual defense and no-follow handoff opening ([`seal`]), and
//! pure-byte statement-side source rewriting and verification ([`rewrite`]).
//!
//! Forbids unsafe code, spawns no processes, depends on no other workspace
//! crate, and reuses only pinned `libc` open flags on Unix.

macro_rules! define_unit_enum {
    ($doc:literal, $name:ident { $( $v:ident => $l:literal, )+ }) => {
        #[doc = $doc]
        #[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
        pub enum $name { $( $v, )+ }
        impl std::fmt::Display for $name {
            fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                f.write_str(match self { $( Self::$v => $l, )+ })
            }
        }
    };
}

macro_rules! define_error {
    ($doc:literal, $name:ident, $kind:ty) => {
        #[doc = $doc]
        #[derive(Clone, Debug, PartialEq, Eq)]
        pub struct $name {
            kind: $kind,
            message: String,
        }
        impl $name {
            pub(crate) fn new(kind: $kind, message: impl Into<String>) -> Self {
                Self {
                    kind,
                    message: message.into(),
                }
            }
            /// Returns the structured rejection kind.
            pub fn kind(&self) -> $kind {
                self.kind
            }
            /// Returns the human-readable diagnostic detail.
            pub fn message(&self) -> &str {
                &self.message
            }
        }
        impl std::fmt::Display for $name {
            fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                write!(f, "{}: {}", self.kind, self.message)
            }
        }
        impl std::error::Error for $name {}
    };
}

pub mod export;
pub mod header;
pub mod jcs;
pub mod json;
pub mod rewrite;
pub mod seal;
pub mod sha256;
pub mod whitelist;
