//! Restricted-mode entry inventory, Markdown table synchronization helpers,
//! CRLF-to-raw UTF-8 byte-range mapping, and syntax-kind constants for the
//! auxiliary pre-elaboration syntax check.

#![forbid(unsafe_code)]

use std::collections::BTreeSet;
use std::fmt;
use std::path::Path;

use krino_job::{
    ExecutionMode, JobBudget, MemoryEnforcement, StreamSnapshot, TeardownScope, TerminalState,
};

use crate::compile::BuildError;
use crate::error::{CompileSeverity, Utf8ByteRange};
use crate::jcs::{LenientJson, parse_json_lenient, parse_json_lenient_unique_keys};
use crate::sha256::{FileHashError, read_regular_file_bounded};

/// Canonical schema version for `crates/krino-build/data/restricted-entries.json`.
pub const RESTRICTED_ENTRIES_SCHEMA: &str = "krino.restricted-entries/0";

/// Embedded canonical JSON manifest of restricted-mode entries.
pub const RESTRICTED_ENTRIES_JSON: &str = include_str!("../data/restricted-entries.json");

/// Embedded Lean 4.37.1 auxiliary pre-elaboration syntax check helper.
pub const RESTRICTED_CHECK_HELPER_SOURCE: &str = include_str!("../lean/restricted_check.lean");

/// Canonical schema version for the structured JSON report produced by
/// `crates/krino-build/lean/restricted_check.lean`.
pub const RESTRICTED_CHECK_REPORT_SCHEMA: &str = "krino.restricted-check/0";

/// Default upper byte ceiling when reading a restricted-check scratch report (4 MiB).
pub const DEFAULT_MAX_RESTRICTED_REPORT_BYTES: u64 = 4 * 1024 * 1024;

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

/// Request for the auxiliary pre-elaboration restricted-mode syntax check.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RestrictedCheckRequest {
    pub source_path: String,
    pub source_bytes: Vec<u8>,
    pub budget: JobBudget,
}

impl RestrictedCheckRequest {
    /// Creates a new restricted-mode syntax check request.
    pub fn new(source_path: impl Into<String>, source_bytes: Vec<u8>, budget: JobBudget) -> Self {
        Self {
            source_path: source_path.into(),
            source_bytes,
            budget,
        }
    }
}

/// One disallowed evaluation command hit recorded before elaboration.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SkippedEvalDiagnostic {
    /// 0-based top-level command index in which this disallowed node occurred.
    pub command_index: u32,
    pub kind: String,
    pub wrapper_kind: Option<String>,
    /// Half-open UTF-8 byte range in the original raw source bytes (LF or CRLF).
    pub span: Utf8ByteRange,
    /// 1-based line number in the source file.
    pub line: u32,
    /// 0-based Unicode column number in the source file.
    pub column: u32,
}

/// Elaboration or parse message accumulated across commands.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RestrictedElabMessage {
    pub severity: CompileSeverity,
    pub line: u32,
    pub column: u32,
    pub message: String,
}

/// Top-level status of an auxiliary restricted-mode pre-elaboration syntax check.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RestrictedCheckStatus {
    /// Zero disallowed commands skipped and zero elaboration errors.
    Clean,
    /// One or more disallowed commands were skipped before elaboration while
    /// all remaining commands elaborated cleanly without failing the job.
    CompletedWithSkipped { skipped_count: usize },
    /// Header processing or elaboration of non-skipped commands produced errors.
    ElaborationErrors {
        error_count: usize,
        skipped_count: usize,
    },
    /// Worker stopped before completion (cancelled, budget exhausted, or crashed).
    Stopped { terminal: TerminalState },
}

impl RestrictedCheckStatus {
    /// Computes the top-level status from a validated [`ParsedRestrictedReport`].
    pub fn from_report(parsed: &ParsedRestrictedReport) -> Self {
        let error_count = parsed
            .elaboration_messages
            .iter()
            .filter(|m| m.severity == CompileSeverity::Error)
            .count();
        if parsed.header_failed || error_count > 0 {
            Self::ElaborationErrors {
                error_count: error_count.max(usize::from(parsed.header_failed)),
                skipped_count: parsed.skipped_commands,
            }
        } else if parsed.skipped_commands > 0 {
            Self::CompletedWithSkipped {
                skipped_count: parsed.skipped_commands,
            }
        } else {
            Self::Clean
        }
    }
}

/// Result record returned by the host restricted-mode pre-elaboration syntax check.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RestrictedCheckRecord {
    pub status: RestrictedCheckStatus,
    pub header_failed: bool,
    pub skipped_diagnostics: Vec<SkippedEvalDiagnostic>,
    pub elaboration_messages: Vec<RestrictedElabMessage>,
    /// Top-level named `def`, `theorem`, `abbrev`, `opaque`, `axiom`,
    /// `inductive`, `class inductive`, `structure`, and `class` declarations
    /// from commands without parse or elaboration errors (descending into
    /// `mutual` and `... in` only); omits `example`, all `instance`
    /// declarations (named and anonymous), `coinductive`, declarations from
    /// commands that reported errors, and declarations nested inside other
    /// wrapper commands such as `#guard_msgs`.
    pub elaborated_declarations: Vec<String>,
    pub execution_mode: ExecutionMode,
    pub teardown_scope: TeardownScope,
    pub memory_enforcement: Option<MemoryEnforcement>,
    pub teardown_note: Option<String>,
    pub core_dump_caveat: Option<String>,
    pub stdout: Option<StreamSnapshot>,
    pub stderr: Option<StreamSnapshot>,
}

/// Parsed payload from the Lean restricted-check helper's JSON report file.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ParsedRestrictedReport {
    pub header_failed: bool,
    pub skipped_commands: usize,
    pub skipped_diagnostics: Vec<SkippedEvalDiagnostic>,
    pub elaboration_messages: Vec<RestrictedElabMessage>,
    /// Top-level named `def`, `theorem`, `abbrev`, `opaque`, `axiom`,
    /// `inductive`, `class inductive`, `structure`, and `class` declarations
    /// from commands without parse or elaboration errors (descending into
    /// `mutual` and `... in` only); omits `example`, all `instance`
    /// declarations (named and anonymous), `coinductive`, declarations from
    /// commands that reported errors, and declarations nested inside other
    /// wrapper commands such as `#guard_msgs`.
    pub elaborated_declarations: Vec<String>,
}

fn req_u64(obj: &LenientJson, key: &str, ctx: &str) -> Result<u64, BuildError> {
    obj.get(key)
        .and_then(LenientJson::as_u64)
        .ok_or_else(|| bad_restricted(format!("{ctx}: missing integer field '{key}'")))
}

fn req_usize(obj: &LenientJson, key: &str, ctx: &str) -> Result<usize, BuildError> {
    usize::try_from(req_u64(obj, key, ctx)?)
        .map_err(|_| bad_restricted(format!("{ctx}: integer field '{key}' out of usize range")))
}

fn req_u32(obj: &LenientJson, key: &str, ctx: &str) -> Result<u32, BuildError> {
    u32::try_from(req_u64(obj, key, ctx)?)
        .map_err(|_| bad_restricted(format!("{ctx}: integer field '{key}' out of u32 range")))
}

/// Parses the JSON report written by `lean/restricted_check.lean` and maps
/// all LF-normalized byte spans back to exact raw-file [`Utf8ByteRange`]s.
pub fn parse_restricted_check_report(
    report_json: &str,
    byte_map: &LfToRawByteMap,
) -> Result<ParsedRestrictedReport, BuildError> {
    let root = parse_json_lenient_unique_keys(report_json)
        .map_err(|e| bad_restricted(format!("invalid restricted-check report JSON: {e}")))?;
    let schema = req_non_empty_str(&root, "schema", "restricted-check report")?;
    if schema != RESTRICTED_CHECK_REPORT_SCHEMA {
        return Err(bad_restricted(format!(
            "unsupported restricted-check report schema '{schema}'"
        )));
    }
    let header_failed = root
        .get("header_failed")
        .and_then(LenientJson::as_bool)
        .ok_or_else(|| bad_restricted("restricted-check report: missing bool 'header_failed'"))?;
    let skipped_commands = req_usize(&root, "skipped_commands", "restricted-check report")?;

    let raw_skipped = root
        .get("skipped")
        .and_then(LenientJson::as_array)
        .ok_or_else(|| bad_restricted("restricted-check report: missing array 'skipped'"))?;
    let mut skipped_diagnostics = Vec::with_capacity(raw_skipped.len());
    let mut distinct_cmd_indices = BTreeSet::new();
    let mut prev_cmd_index: Option<u32> = None;
    for (idx, item) in raw_skipped.iter().enumerate() {
        let ctx = format!("restricted-check report.skipped[{idx}]");
        let command_index = req_u32(item, "command_index", &ctx)?;
        if let Some(prev) = prev_cmd_index
            && command_index < prev
        {
            return Err(bad_restricted(format!(
                "{ctx}: non-monotonic command_index {command_index} < {prev}"
            )));
        }
        prev_cmd_index = Some(command_index);
        distinct_cmd_indices.insert(command_index);
        let kind = req_non_empty_str(item, "kind", &ctx)?.to_owned();
        if !DISALLOWED_EVAL_KINDS.contains(&kind.as_str()) {
            return Err(bad_restricted(format!(
                "{ctx}: unrecognized disallowed eval kind '{kind}'"
            )));
        }
        let wrapper_kind = match item.get("wrapper_kind") {
            Some(LenientJson::Null) => None,
            Some(LenientJson::String(s)) if !s.is_empty() => Some(s.clone()),
            None => {
                return Err(bad_restricted(format!(
                    "{ctx}: missing required field 'wrapper_kind'"
                )));
            }
            _ => {
                return Err(bad_restricted(format!(
                    "{ctx}: 'wrapper_kind' must be null or non-empty string"
                )));
            }
        };
        let lf_start = req_usize(item, "lf_start", &ctx)?;
        let lf_end = req_usize(item, "lf_end", &ctx)?;
        let span = byte_map.map_range(lf_start, lf_end)?;
        let line = req_u32(item, "line", &ctx)?;
        if line == 0 {
            return Err(bad_restricted(format!("{ctx}: 'line' must be >= 1")));
        }
        let column = req_u32(item, "column", &ctx)?;
        skipped_diagnostics.push(SkippedEvalDiagnostic {
            command_index,
            kind,
            wrapper_kind,
            span,
            line,
            column,
        });
    }
    if skipped_commands != distinct_cmd_indices.len() {
        return Err(bad_restricted(format!(
            "restricted-check report: inconsistent skipped_commands ({skipped_commands}) vs distinct command_index count ({})",
            distinct_cmd_indices.len()
        )));
    }

    let raw_msgs = root
        .get("messages")
        .and_then(LenientJson::as_array)
        .ok_or_else(|| bad_restricted("restricted-check report: missing array 'messages'"))?;
    let mut elaboration_messages = Vec::with_capacity(raw_msgs.len());
    for (idx, item) in raw_msgs.iter().enumerate() {
        let ctx = format!("restricted-check report.messages[{idx}]");
        let severity = match req_non_empty_str(item, "severity", &ctx)? {
            "error" => CompileSeverity::Error,
            "warning" => CompileSeverity::Warning,
            "info" => CompileSeverity::Info,
            other => {
                return Err(bad_restricted(format!("{ctx}: unknown severity '{other}'")));
            }
        };
        let line = req_u32(item, "line", &ctx)?;
        let column = req_u32(item, "column", &ctx)?;
        let message = item
            .get("message")
            .and_then(LenientJson::as_str)
            .ok_or_else(|| bad_restricted(format!("{ctx}: missing string 'message'")))?
            .to_owned();
        elaboration_messages.push(RestrictedElabMessage {
            severity,
            line,
            column,
            message,
        });
    }

    let raw_decls = root
        .get("declarations")
        .and_then(LenientJson::as_array)
        .ok_or_else(|| bad_restricted("restricted-check report: missing array 'declarations'"))?;
    let mut elaborated_declarations = Vec::with_capacity(raw_decls.len());
    for (idx, item) in raw_decls.iter().enumerate() {
        let name = item
            .as_str()
            .filter(|s| !s.is_empty())
            .ok_or_else(|| {
                bad_restricted(format!(
                    "restricted-check report.declarations[{idx}]: expected non-empty string"
                ))
            })?
            .to_owned();
        elaborated_declarations.push(name);
    }

    Ok(ParsedRestrictedReport {
        header_failed,
        skipped_commands,
        skipped_diagnostics,
        elaboration_messages,
        elaborated_declarations,
    })
}

/// Validates raw UTF-8 JSON report bytes against `source_bytes`, ensuring
/// valid UTF-8, schema, byte spans, and exact `skipped_commands` vs distinct
/// `command_index` consistency. Never treats broken reports as `Clean`.
pub fn parse_and_validate_restricted_report(
    raw_json: &[u8],
    source_bytes: &[u8],
) -> Result<ParsedRestrictedReport, BuildError> {
    let byte_map = LfToRawByteMap::from_raw_bytes(source_bytes)?;
    let report_str = std::str::from_utf8(raw_json)
        .map_err(|_| bad_restricted("restricted report is not valid UTF-8"))?;
    parse_restricted_check_report(report_str, &byte_map)
}

/// Reads a bounded non-symlink regular restricted-check report file from `path`
/// and validates it against `source_bytes`. Rejects missing files, symlinks,
/// oversized reports, unparseable JSON, and inconsistent skip counts.
pub fn read_and_parse_restricted_report(
    path: &Path,
    max_bytes: u64,
    source_bytes: &[u8],
) -> Result<ParsedRestrictedReport, BuildError> {
    if max_bytes == 0 {
        return Err(bad_restricted("max_report_bytes must be non-zero"));
    }
    let report_bytes = read_regular_file_bounded(path, max_bytes).map_err(|e| match e {
        FileHashError::Io { source, .. } => BuildError::Io(source),
        other => bad_restricted(format!("read restricted report: {other}")),
    })?;
    parse_and_validate_restricted_report(&report_bytes, source_bytes)
}

#[cfg(target_os = "linux")]
use crate::{
    compile::{PinnedToolchain, validate_compile_source_path},
    run::{ScratchGuard, attach_shutdown_err, make_run_scratch, shutdown_and_check_backend},
    sha256::sha256_bytes,
};
#[cfg(target_os = "linux")]
use krino_job::{
    CgroupPolicy, CompileRoleConfig, CompletedOutcome, HostBackend, HostBackendConfig,
    HostCommandSpec, JobBackend, JobClock, JobLayer, JobSpec, OutputLimits, SemanticError,
    SnapshotDigest, StreamLimit, Versions, WorkerBudgetEnv, WorkerRoleConfig,
};
#[cfg(target_os = "linux")]
use std::{
    cell::RefCell,
    fs::{self, OpenOptions},
    io::{self, Write},
    os::unix::fs::DirBuilderExt,
    path::PathBuf,
    rc::Rc,
};

/// Options controlling Linux host execution of the auxiliary restricted-mode
/// pre-elaboration syntax check.
#[cfg(target_os = "linux")]
#[derive(Clone, Debug)]
pub struct HostRestrictedCheckOptions {
    pub cgroup_policy: CgroupPolicy,
    pub scratch_parent: Option<PathBuf>,
    pub output_limits: OutputLimits,
    /// Upper byte ceiling when reading the non-stdout scratch JSON report.
    pub max_report_bytes: u64,
}

#[cfg(target_os = "linux")]
impl Default for HostRestrictedCheckOptions {
    fn default() -> Self {
        let s = StreamLimit::new(256 << 10);
        Self {
            cgroup_policy: CgroupPolicy::AutoWithFallback,
            scratch_parent: None,
            output_limits: OutputLimits::new(s, 256, 4096, 64, 4096, 100),
            max_report_bytes: DEFAULT_MAX_RESTRICTED_REPORT_BYTES,
        }
    }
}

/// Runs the auxiliary Lean 4.37.1 pre-elaboration syntax check on Linux inside
/// a private `0o700` scratch directory via `krino_job::JobLayer`.
///
/// This check is **auxiliary and not a security boundary**: elaboration-time
/// code (including user macros expanding to `#eval`) still runs inside the
/// host `lean` process. Disallowed evaluation commands are skipped before
/// `Command.elabCommandTopLevel` and surfaced via
/// [`RestrictedCheckStatus::CompletedWithSkipped`] without failing the job.
#[cfg(target_os = "linux")]
pub fn check_restricted_syntax_host<C: JobClock + 'static>(
    tc: &PinnedToolchain,
    req: &RestrictedCheckRequest,
    opts: &HostRestrictedCheckOptions,
    clock: C,
) -> Result<RestrictedCheckRecord, BuildError> {
    let _ = validate_compile_source_path(&req.source_path)?;
    let rel_mod = req
        .source_path
        .strip_suffix(".lean")
        .expect("validated .lean suffix")
        .to_owned();
    let _ = LfToRawByteMap::from_raw_bytes(&req.source_bytes)?;
    req.budget.validate().map_err(bad_restricted)?;
    if !tc.dir().is_absolute() {
        return Err(bad_restricted("toolchain directory path must be absolute"));
    }
    let sysroot = tc
        .dir()
        .to_str()
        .ok_or_else(|| bad_restricted("toolchain directory path must be valid UTF-8"))?
        .to_owned();
    if let Some(parent) = &opts.scratch_parent
        && !parent.is_absolute()
    {
        return Err(bad_restricted("scratch_parent must be absolute"));
    }
    if opts.max_report_bytes == 0 {
        return Err(bad_restricted("max_report_bytes must be non-zero"));
    }
    let budget_args = WorkerBudgetEnv::from_budget(&req.budget)
        .map_err(bad_restricted)?
        .cli_args();

    let guard = ScratchGuard::new(make_run_scratch(
        opts.scratch_parent.as_deref(),
        "restricted",
    )?);
    let scratch = guard.path().to_path_buf();

    let res = (|| -> Result<(RestrictedCheckRecord, Option<String>), BuildError> {
        let helper_path = scratch.join("restricted_check.lean");
        OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(&helper_path)?
            .write_all(RESTRICTED_CHECK_HELPER_SOURCE.as_bytes())?;

        let src_root = scratch.join("src");
        fs::DirBuilder::new().mode(0o700).create(&src_root)?;
        let src_file = src_root.join(&req.source_path);
        if let Some(parent) = src_file.parent()
            && parent != src_root
        {
            fs::DirBuilder::new()
                .recursive(true)
                .mode(0o700)
                .create(parent)?;
        }
        OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(&src_file)?
            .write_all(&req.source_bytes)?;

        let out_path = scratch.join("restricted_report.json");
        match fs::symlink_metadata(&out_path) {
            Err(e) if e.kind() == io::ErrorKind::NotFound => {}
            Ok(_) => {
                return Err(bad_restricted(format!(
                    "restricted report output '{}' already exists before launch",
                    out_path.display()
                )));
            }
            Err(e) => return Err(BuildError::Io(e)),
        }

        let helper_str = helper_path
            .to_str()
            .ok_or_else(|| bad_restricted("helper path must be valid UTF-8"))?
            .to_owned();
        let src_str = src_file
            .to_str()
            .ok_or_else(|| bad_restricted("source file path must be valid UTF-8"))?
            .to_owned();
        let out_str = out_path
            .to_str()
            .ok_or_else(|| bad_restricted("report path must be valid UTF-8"))?
            .to_owned();
        let max_hb_str = req
            .budget
            .max_heartbeats
            .map_or_else(|| "default".to_owned(), |n| n.to_string());

        // Keep -j and --memory for `lean --run`, but do not throttle the helper
        // itself with user max_heartbeats (already passed via `max_hb_str`).
        let mut args: Vec<String> = budget_args
            .into_iter()
            .filter(|a| !a.starts_with("-DmaxHeartbeats="))
            .collect();
        args.extend([
            "--run".to_owned(),
            helper_str,
            rel_mod,
            src_str,
            out_str,
            max_hb_str,
        ]);

        let slot: Rc<RefCell<Option<HostCommandSpec>>> = Rc::new(RefCell::new(None));
        let cb = Rc::clone(&slot);
        let cfg = HostBackendConfig::new(opts.cgroup_policy, opts.output_limits);
        let backend = HostBackend::new(clock.fork(), cfg, move |_| {
            cb.borrow_mut().take().expect("restricted check spec")
        })?;
        let execution_mode = backend.execution_mode();
        let mut layer = JobLayer::new(backend, clock);

        let run_res =
            (|| -> Result<(TerminalState, Option<krino_job::HostJobRecord>), BuildError> {
                let session = layer.open_session().map_err(bad_restricted)?;
                *slot.borrow_mut() = Some(
                    HostCommandSpec::new(tc.dir().join("bin").join("lean"))
                        .with_args(args)
                        .with_forward_budget_args(false)
                        .with_parse_sideband_report(false)
                        .with_working_dir(&scratch)
                        .with_extra_env([("LEAN_SYSROOT".to_owned(), sysroot)]),
                );
                let job = layer
                    .submit_single(
                        JobSpec::single(session, Versions::new(1, 0, 0)),
                        WorkerRoleConfig::Compile(CompileRoleConfig::document_default()),
                        req.budget,
                        SnapshotDigest::new(sha256_bytes(&req.source_bytes)),
                    )
                    .map_err(bad_restricted)?;
                while layer.terminal(job).is_none() || !layer.backend().is_job_settled(job) {
                    let _ = layer.poll_backend();
                    layer.tick_clock();
                    if layer.terminal(job).is_none() || !layer.backend().is_job_settled(job) {
                        let _ = layer.wait_one_event();
                    }
                }
                let term = layer.terminal(job).expect("terminal");
                let rec = layer.backend_mut().take_record(job);
                Ok((term, rec))
            })();
        let shutdown_err = shutdown_and_check_backend(&mut layer);
        let (term, host_rec) = match run_res {
            Ok(pair) => pair,
            Err(prior) => return Err(attach_shutdown_err(prior, shutdown_err)),
        };

        let teardown_scope = host_rec
            .as_ref()
            .map_or(TeardownScope::Unconfirmed, |r| r.teardown_scope);
        let memory_enforcement = host_rec.as_ref().map(|r| r.memory_enforcement.clone());
        let teardown_note = host_rec.as_ref().and_then(|r| r.teardown_note.clone());
        let core_dump_caveat = host_rec.as_ref().and_then(|r| r.core_dump_caveat.clone());
        let stdout = host_rec.as_ref().and_then(|r| r.stdout_snapshot.clone());
        let stderr = host_rec.as_ref().and_then(|r| r.stderr_snapshot.clone());

        if !term.is_succeeded() {
            if matches!(
                term,
                TerminalState::Completed(CompletedOutcome::SemanticError(
                    SemanticError::NonZeroExit(_)
                ))
            ) {
                let err_txt = stderr
                    .as_ref()
                    .map(StreamSnapshot::render_with_marker)
                    .unwrap_or_default();
                let out_txt = stdout
                    .as_ref()
                    .map(StreamSnapshot::render_with_marker)
                    .unwrap_or_default();
                return Err(attach_shutdown_err(
                    bad_restricted(format!(
                        "restricted syntax check helper failed ({term:?}): {err_txt} {out_txt}"
                    )),
                    shutdown_err,
                ));
            }
            return Ok((
                RestrictedCheckRecord {
                    status: RestrictedCheckStatus::Stopped { terminal: term },
                    header_failed: false,
                    skipped_diagnostics: Vec::new(),
                    elaboration_messages: Vec::new(),
                    elaborated_declarations: Vec::new(),
                    execution_mode,
                    teardown_scope,
                    memory_enforcement,
                    teardown_note,
                    core_dump_caveat,
                    stdout,
                    stderr,
                },
                shutdown_err,
            ));
        }

        let parse_res = (|| -> Result<ParsedRestrictedReport, BuildError> {
            if !matches!(
                teardown_scope,
                TeardownScope::ProcessTreeConfirmed | TeardownScope::ProcessGroupOnly
            ) {
                return Err(bad_restricted(format!(
                    "restricted syntax check teardown was not confirmed ({teardown_scope:?})"
                )));
            }
            read_and_parse_restricted_report(&out_path, opts.max_report_bytes, &req.source_bytes)
        })();
        let parsed = match parse_res {
            Ok(p) => p,
            Err(err) => return Err(attach_shutdown_err(err, shutdown_err)),
        };

        let status = RestrictedCheckStatus::from_report(&parsed);

        Ok((
            RestrictedCheckRecord {
                status,
                header_failed: parsed.header_failed,
                skipped_diagnostics: parsed.skipped_diagnostics,
                elaboration_messages: parsed.elaboration_messages,
                elaborated_declarations: parsed.elaborated_declarations,
                execution_mode,
                teardown_scope,
                memory_enforcement,
                teardown_note,
                core_dump_caveat,
                stdout,
                stderr,
            },
            shutdown_err,
        ))
    })();

    match res {
        Ok((record, shutdown_err)) => {
            let scratch_dir = guard.disarm();
            let scratch_err = match fs::remove_dir_all(&scratch_dir) {
                Ok(()) => None,
                Err(e) if e.kind() == io::ErrorKind::NotFound => None,
                Err(e) => Some(e),
            };
            match (scratch_err, shutdown_err) {
                (None, None) => Ok(record),
                (Some(source), None) => Err(BuildError::RestrictedCheckCleanupFailed {
                    path: scratch_dir,
                    source,
                    record: Box::new(record),
                }),
                (None, Some(detail)) => Err(BuildError::RestrictedCheckCleanupFailed {
                    path: PathBuf::from("<host-backend-runtime-dir>"),
                    source: io::Error::other(detail),
                    record: Box::new(record),
                }),
                (Some(source), Some(detail)) => Err(BuildError::RestrictedCheckCleanupFailed {
                    path: scratch_dir,
                    source: io::Error::other(format!("{source}; {detail}")),
                    record: Box::new(record),
                }),
            }
        }
        Err(err) => {
            guard.cleanup_now(Some(&err))?;
            Err(err)
        }
    }
}
