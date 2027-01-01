#![forbid(unsafe_code)]

//! Trusted export first-line header parser and whitelist verifier for krino.
//!
//! This crate currently implements the strict first-line export header parser
//! and pinned whitelist verification. Export closure validation, sealing,
//! statement comparison, axiom and unfinished-item analysis, and acceptance
//! policy are planned. It uses no third-party dependencies, forbids unsafe code,
//! and spawns no processes.

pub mod header;
pub mod whitelist;
