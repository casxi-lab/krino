//! Restricted-mode entry inventory, Markdown table synchronization helpers,
//! CRLF-to-raw UTF-8 byte-range mapping, and syntax-kind constants for the
//! auxiliary pre-elaboration syntax check.

#![forbid(unsafe_code)]

use std::fmt;

use crate::compile::BuildError;
use crate::error::Utf8ByteRange;
use crate::jcs::{LenientJson, parse_json_lenient};

/// Canonical schema version for `crates/krino-build/data/restricted-entries.json`.
pub const RESTRICTED_ENTRIES_SCHEMA: &str = "krino.restricted-entries/0";

/// Embedded canonical JSON manifest of restricted-mode entries.
pub const RESTRICTED_ENTRIES_JSON: &str = include_str!("../data/restricted-entries.json");

/// Exact 6 Lean 4.37.1 syntax-quotation `SyntaxNodeKind`s skipped without
/// descending during pre-elaboration syntax inspection.
pub const SKIPPED_QUOTATION_KINDS: [&str; 6] = [
    "Lean.Parser.Term.quot",
    "Lean.Parser.Term.precheckedQuot",
    "Lean.Parser.Command.quot",
    "Lean.Parser.Term.dynamicQuot",
    "Lean.Parser.Tactic.quot",
    "Lean.Parser.Tactic.quotSeq",
];

/// Exact 7 Lean 4.37.1 evaluation-command `SyntaxNodeKind`s rejected by the
/// auxiliary pre-elaboration syntax check.
pub const DISALLOWED_EVAL_KINDS: [&str; 7] = [
    "Lean.Parser.Command.eval",
    "Lean.Parser.Command.evalBang",
    "Lean.Parser.Command.guardCmd",
    "Lean.runCmd",
    "Lean.runElab",
    "Lean.runMeta",
    "Lean.testExternCmd",
];

fn bad_restricted(msg: impl fmt::Display) -> BuildError {
    BuildError::InvalidRequest(msg.to_string())
}

/// Classification of an entry in the restricted-mode inventory.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum RestrictedEntryCategory {
    /// Entry closed (refused) when restricted mode is active.
    ClosedEntry,
    /// Entry that remains permitted when restricted mode is active.
    AllowedEntry,
    /// Elaboration-time execution vector that cannot be closed inside host `lean`.
    UnclosableElaboration,
}

impl RestrictedEntryCategory {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::ClosedEntry => "closed_entry",
            Self::AllowedEntry => "allowed_entry",
            Self::UnclosableElaboration => "unclosable_elaboration",
        }
    }

    pub fn parse(s: &str) -> Result<Self, BuildError> {
        match s {
            "closed_entry" => Ok(Self::ClosedEntry),
            "allowed_entry" => Ok(Self::AllowedEntry),
            "unclosable_elaboration" => Ok(Self::UnclosableElaboration),
            other => Err(bad_restricted(format!(
                "unknown restricted entry category '{other}'"
            ))),
        }
    }
}

impl fmt::Display for RestrictedEntryCategory {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// Whether revoking `ExecRight::Workspace` blocks an inventory entry.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ExecRightBlockStatus {
    Yes,
    No,
    Partial,
}

impl ExecRightBlockStatus {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Yes => "yes",
            Self::No => "no",
            Self::Partial => "partial",
        }
    }

    pub fn parse(s: &str) -> Result<Self, BuildError> {
        match s {
            "yes" => Ok(Self::Yes),
            "no" => Ok(Self::No),
            "partial" => Ok(Self::Partial),
            other => Err(bad_restricted(format!(
                "unknown blocked_by_revoking_exec_right value '{other}'"
            ))),
        }
    }
}

impl fmt::Display for ExecRightBlockStatus {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// Restricted-mode disposition declared for an inventory entry.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum RestrictedDisposition {
    Refused,
    Allowed,
    UnclosableDeclared,
}

impl RestrictedDisposition {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Refused => "refused",
            Self::Allowed => "allowed",
            Self::UnclosableDeclared => "unclosable_declared",
        }
    }

    pub fn parse(s: &str) -> Result<Self, BuildError> {
        match s {
            "refused" => Ok(Self::Refused),
            "allowed" => Ok(Self::Allowed),
            "unclosable_declared" => Ok(Self::UnclosableDeclared),
            other => Err(bad_restricted(format!(
                "unknown restricted_mode_disposition value '{other}'"
            ))),
        }
    }
}

impl fmt::Display for RestrictedDisposition {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// One entry in the machine-readable restricted-mode inventory.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RestrictedEntry {
    pub id: String,
    pub category: RestrictedEntryCategory,
    pub name: String,
    pub executes: String,
    pub blocked_by_revoking_exec_right: ExecRightBlockStatus,
    pub exec_right_note: String,
    pub restricted_mode_disposition: RestrictedDisposition,
    pub disposition_note: String,
    pub enforced_by: String,
}

/// Parsed restricted-mode entry inventory manifest.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RestrictedEntryInventory {
    pub schema: String,
    pub entries: Vec<RestrictedEntry>,
}

fn req_non_empty_str<'a>(
    obj: &'a LenientJson,
    key: &str,
    ctx: &str,
) -> Result<&'a str, BuildError> {
    let val = obj
        .get(key)
        .and_then(LenientJson::as_str)
        .ok_or_else(|| bad_restricted(format!("{ctx}: missing string field '{key}'")))?;
    if val.trim().is_empty() {
        return Err(bad_restricted(format!("{ctx}: field '{key}' is empty")));
    }
    Ok(val)
}

/// Parses a restricted-mode entry inventory JSON document without external
/// serialization dependencies.
pub fn parse_restricted_entries_json(json: &str) -> Result<RestrictedEntryInventory, BuildError> {
    let root = parse_json_lenient(json)
        .map_err(|e| bad_restricted(format!("invalid restricted-entries JSON: {e}")))?;
    let schema = req_non_empty_str(&root, "schema", "restricted-entries")?.to_owned();
    if schema != RESTRICTED_ENTRIES_SCHEMA {
        return Err(bad_restricted(format!(
            "unsupported restricted-entries schema '{schema}' (expected '{RESTRICTED_ENTRIES_SCHEMA}')"
        )));
    }
    let raw_entries = root
        .get("entries")
        .and_then(LenientJson::as_array)
        .ok_or_else(|| bad_restricted("restricted-entries: missing 'entries' array"))?;
    let mut entries = Vec::with_capacity(raw_entries.len());
    for (idx, item) in raw_entries.iter().enumerate() {
        let ctx = format!("restricted-entries.entries[{idx}]");
        let id = req_non_empty_str(item, "id", &ctx)?.to_owned();
        let category = RestrictedEntryCategory::parse(req_non_empty_str(item, "category", &ctx)?)?;
        let name = req_non_empty_str(item, "name", &ctx)?.to_owned();
        let executes = req_non_empty_str(item, "executes", &ctx)?.to_owned();
        let blocked_by_revoking_exec_right = ExecRightBlockStatus::parse(req_non_empty_str(
            item,
            "blocked_by_revoking_exec_right",
            &ctx,
        )?)?;
        let exec_right_note = req_non_empty_str(item, "exec_right_note", &ctx)?.to_owned();
        let restricted_mode_disposition = RestrictedDisposition::parse(req_non_empty_str(
            item,
            "restricted_mode_disposition",
            &ctx,
        )?)?;
        let disposition_note = req_non_empty_str(item, "disposition_note", &ctx)?.to_owned();
        let enforced_by = req_non_empty_str(item, "enforced_by", &ctx)?.to_owned();
        entries.push(RestrictedEntry {
            id,
            category,
            name,
            executes,
            blocked_by_revoking_exec_right,
            exec_right_note,
            restricted_mode_disposition,
            disposition_note,
            enforced_by,
        });
    }
    Ok(RestrictedEntryInventory { schema, entries })
}

/// Loads and parses the embedded `crates/krino-build/data/restricted-entries.json`.
pub fn load_embedded_restricted_entries() -> Result<RestrictedEntryInventory, BuildError> {
    parse_restricted_entries_json(RESTRICTED_ENTRIES_JSON)
}

fn split_markdown_row(line: &str) -> Option<Vec<String>> {
    let trimmed = line.trim();
    let inner = trimmed.strip_prefix('|')?.strip_suffix('|')?;
    let mut cells = Vec::new();
    let mut cur = String::new();
    let mut chars = inner.chars().peekable();
    while let Some(ch) = chars.next() {
        if ch == '\\' && chars.peek() == Some(&'|') {
            chars.next();
            cur.push('|');
        } else if ch == '|' {
            cells.push(cur.trim().to_owned());
            cur.clear();
        } else {
            cur.push(ch);
        }
    }
    cells.push(cur.trim().to_owned());
    Some(cells)
}

fn strip_code_ticks(cell: &str) -> &str {
    cell.trim()
        .strip_prefix('`')
        .and_then(|s| s.strip_suffix('`'))
        .unwrap_or(cell.trim())
}

fn split_tag_and_note(cell: &str, col_name: &str) -> Result<(String, String), BuildError> {
    let Some((tag_raw, note_raw)) = cell.split_once(" — ") else {
        return Err(bad_restricted(format!(
            "markdown column '{col_name}' must have '<tag> — <note>' form, got '{cell}'"
        )));
    };
    let tag = strip_code_ticks(tag_raw).to_owned();
    let note = note_raw.trim().to_owned();
    if tag.is_empty() || note.is_empty() {
        return Err(bad_restricted(format!(
            "markdown column '{col_name}' has empty tag or note in '{cell}'"
        )));
    }
    Ok((tag, note))
}

/// Parses the 7-column entry inventory Markdown table from
/// `docs/features/build/restricted-mode.md`.
pub fn parse_restricted_entries_markdown_table(
    md: &str,
) -> Result<Vec<RestrictedEntry>, BuildError> {
    let mut lines = md.lines();
    let mut found_header = false;
    for line in &mut lines {
        if let Some(cols) = split_markdown_row(line)
            && cols.len() == 7
            && cols[0] == "ID"
            && cols[1] == "Category"
            && cols[6] == "Current host enforcement"
        {
            found_header = true;
            break;
        }
    }
    if !found_header {
        return Err(bad_restricted(
            "could not locate 7-column restricted-mode entry inventory table in markdown",
        ));
    }
    let sep = lines
        .next()
        .ok_or_else(|| bad_restricted("markdown inventory table missing separator row"))?;
    if split_markdown_row(sep).is_none_or(|c| c.len() != 7) {
        return Err(bad_restricted("malformed markdown table separator row"));
    }

    let mut entries = Vec::new();
    for line in lines {
        let Some(cols) = split_markdown_row(line) else {
            break;
        };
        if cols.len() != 7 {
            return Err(bad_restricted(format!(
                "expected 7 columns in markdown inventory row, got {}: '{line}'",
                cols.len()
            )));
        }
        let id = strip_code_ticks(&cols[0]).to_owned();
        let category = RestrictedEntryCategory::parse(strip_code_ticks(&cols[1]))?;
        let name = cols[2].clone();
        let executes = cols[3].clone();
        let (exec_tag, exec_right_note) =
            split_tag_and_note(&cols[4], "Blocked by revoking ExecRight")?;
        let blocked_by_revoking_exec_right = ExecRightBlockStatus::parse(&exec_tag)?;
        let (disp_tag, disposition_note) =
            split_tag_and_note(&cols[5], "Restricted-mode disposition")?;
        let restricted_mode_disposition = RestrictedDisposition::parse(&disp_tag)?;
        let enforced_by = cols[6].clone();
        entries.push(RestrictedEntry {
            id,
            category,
            name,
            executes,
            blocked_by_revoking_exec_right,
            exec_right_note,
            restricted_mode_disposition,
            disposition_note,
            enforced_by,
        });
    }
    if entries.is_empty() {
        return Err(bad_restricted("markdown inventory table contained no rows"));
    }
    Ok(entries)
}

/// Verifies that the Markdown entry inventory table matches the canonical JSON
/// inventory 1-to-1 across every row and field.
pub fn verify_inventory_matches_markdown(
    inventory: &RestrictedEntryInventory,
    md: &str,
) -> Result<(), BuildError> {
    let md_rows = parse_restricted_entries_markdown_table(md)?;
    if inventory.entries.len() != md_rows.len() {
        return Err(bad_restricted(format!(
            "inventory row count mismatch: JSON has {}, markdown has {}",
            inventory.entries.len(),
            md_rows.len()
        )));
    }
    for (idx, (json_row, md_row)) in inventory.entries.iter().zip(md_rows.iter()).enumerate() {
        if json_row != md_row {
            return Err(bad_restricted(format!(
                "inventory mismatch at row {idx} (json id='{}', md id='{}'): json={json_row:?} != md={md_row:?}",
                json_row.id, md_row.id
            )));
        }
    }
    Ok(())
}

/// Maps byte offsets in Lean's `crlfToLf`-normalized input string back to
/// exact half-open UTF-8 byte ranges in the original raw source bytes.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LfToRawByteMap {
    lf_to_raw: Vec<usize>,
    is_char_boundary: Vec<bool>,
}

impl LfToRawByteMap {
    /// Builds a mapping from validated UTF-8 raw source bytes.
    ///
    /// Matches Lean's `String.crlfToLf` normalization: each `\r\n` sequence
    /// collapses to one `\n` byte (mapping that LF offset to the leading `\r`
    /// of the pair so ranges ending before a newline never include `\r`),
    /// while lone `\r` bytes remain intact.
    pub fn from_raw_bytes(raw: &[u8]) -> Result<Self, BuildError> {
        let raw_str = std::str::from_utf8(raw)
            .map_err(|_| bad_restricted("source bytes must be valid UTF-8"))?;
        let mut lf_to_raw = Vec::with_capacity(raw.len() + 1);
        let mut is_char_boundary = Vec::with_capacity(raw.len() + 1);
        let mut i = 0usize;
        while i < raw.len() {
            lf_to_raw.push(i);
            is_char_boundary.push(raw_str.is_char_boundary(i));
            if raw[i] == b'\r' && raw.get(i + 1) == Some(&b'\n') {
                i += 2;
            } else {
                i += 1;
            }
        }
        lf_to_raw.push(raw.len());
        is_char_boundary.push(true);
        Ok(Self {
            lf_to_raw,
            is_char_boundary,
        })
    }

    /// Length in bytes of the LF-normalized string.
    pub fn lf_len(&self) -> usize {
        self.lf_to_raw.len().saturating_sub(1)
    }

    /// Length in bytes of the original raw source bytes.
    pub fn raw_len(&self) -> usize {
        self.lf_to_raw.last().copied().unwrap_or(0)
    }

    /// Maps a single LF-normalized byte offset to a validated UTF-8 char
    /// boundary offset in the raw source bytes.
    pub fn map_offset(&self, lf_offset: usize) -> Result<usize, BuildError> {
        if lf_offset >= self.lf_to_raw.len() {
            return Err(bad_restricted(format!(
                "LF byte offset {lf_offset} out of bounds (lf_len={})",
                self.lf_len()
            )));
        }
        if !self.is_char_boundary[lf_offset] {
            return Err(bad_restricted(format!(
                "LF byte offset {lf_offset} maps to non-char-boundary raw byte {}",
                self.lf_to_raw[lf_offset]
            )));
        }
        Ok(self.lf_to_raw[lf_offset])
    }

    /// Maps a half-open LF-normalized byte range `lf_start..lf_end` to a
    /// validated raw-file [`Utf8ByteRange`].
    pub fn map_range(&self, lf_start: usize, lf_end: usize) -> Result<Utf8ByteRange, BuildError> {
        if lf_end < lf_start {
            return Err(bad_restricted(format!(
                "invalid LF byte range {lf_start}..{lf_end}"
            )));
        }
        let start = self.map_offset(lf_start)?;
        let end = self.map_offset(lf_end)?;
        Ok(Utf8ByteRange { start, end })
    }
}
