#![forbid(unsafe_code)]

//! Trusted export whitelist, header validation, and sealing kernel for krino.
//!
//! This crate forms the trusted verification boundary for exported Lean proofs.
//! It uses no third-party dependencies, forbids unsafe code, and spawns no
//! processes.

pub mod header;
pub mod whitelist;
