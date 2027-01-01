//! Pinned export header whitelist.
//!
//! Every constant below is compared against `toolchain/lean.toml` by the `pins`
//! step of `cargo xtask check`.

use std::fmt;

/// Expected `meta.exporter.name` value in an exported proof header.
pub const EXPORTER_NAME: &str = "lean4export";
/// Expected `meta.exporter.version` value in an exported proof header.
pub const EXPORTER_VERSION: &str = "3.1.0";
/// Expected `meta.format.version` value in an exported proof header.
pub const FORMAT_VERSION: &str = "3.1.0";
/// Expected `meta.lean.version` value in an exported proof header.
pub const LEAN_VERSION: &str = "4.37.1";
/// Expected `meta.lean.githash` value in an exported proof header.
pub const LEAN_GITHASH: &str = "6be762c4573d467cf3159beda61a8e74cc269a36";

/// One of the five pinned fields in the first line of an exported proof.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum HeaderField {
    ExporterName,
    ExporterVersion,
    FormatVersion,
    LeanVersion,
    LeanGithash,
}

impl HeaderField {
    /// All five whitelisted header fields in canonical verification order.
    pub const ALL: [HeaderField; 5] = [
        HeaderField::ExporterName,
        HeaderField::ExporterVersion,
        HeaderField::FormatVersion,
        HeaderField::LeanVersion,
        HeaderField::LeanGithash,
    ];

    /// The dotted JSON path of this field inside the first-line header object.
    pub const fn path(self) -> &'static str {
        match self {
            HeaderField::ExporterName => "meta.exporter.name",
            HeaderField::ExporterVersion => "meta.exporter.version",
            HeaderField::FormatVersion => "meta.format.version",
            HeaderField::LeanVersion => "meta.lean.version",
            HeaderField::LeanGithash => "meta.lean.githash",
        }
    }

    /// The exact pinned value accepted for this field.
    pub const fn expected(self) -> &'static str {
        match self {
            HeaderField::ExporterName => EXPORTER_NAME,
            HeaderField::ExporterVersion => EXPORTER_VERSION,
            HeaderField::FormatVersion => FORMAT_VERSION,
            HeaderField::LeanVersion => LEAN_VERSION,
            HeaderField::LeanGithash => LEAN_GITHASH,
        }
    }
}

impl fmt::Display for HeaderField {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.path())
    }
}

/// The five metadata fields extracted from the first line of an export stream.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExportHeader {
    pub exporter_name: String,
    pub exporter_version: String,
    pub format_version: String,
    pub lean_version: String,
    pub lean_githash: String,
}

impl ExportHeader {
    /// Returns the exact header required by the compiled whitelist.
    pub fn expected() -> Self {
        Self {
            exporter_name: EXPORTER_NAME.to_string(),
            exporter_version: EXPORTER_VERSION.to_string(),
            format_version: FORMAT_VERSION.to_string(),
            lean_version: LEAN_VERSION.to_string(),
            lean_githash: LEAN_GITHASH.to_string(),
        }
    }

    /// Returns the string value of `field`.
    pub fn field(&self, field: HeaderField) -> &str {
        match field {
            HeaderField::ExporterName => &self.exporter_name,
            HeaderField::ExporterVersion => &self.exporter_version,
            HeaderField::FormatVersion => &self.format_version,
            HeaderField::LeanVersion => &self.lean_version,
            HeaderField::LeanGithash => &self.lean_githash,
        }
    }

    /// Returns the first field that differs from the compiled whitelist, or
    /// `None` when all five fields match byte-for-byte.
    pub fn first_mismatch(&self) -> Option<HeaderField> {
        HeaderField::ALL
            .into_iter()
            .find(|&field| self.field(field) != field.expected())
    }
}
