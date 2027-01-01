//! Streaming validator and optional single-pass content retainer for Lean
//! export format 3.1.0 body records and declaration dependency closure.

use std::cmp::Ordering;
use std::collections::hash_map::Entry;
use std::collections::{BTreeMap, HashMap, HashSet};
use std::error::Error;
use std::fmt;
use std::io::{self, BufRead, BufReader, Read};
use std::path::Path;

use crate::fs_util::{self, FsError, FsErrorKind};
use crate::header::{self, ALL_REJECTION_KINDS, HeaderErrorKind, LineError};
use crate::json::{self, JsonErrorKind, JsonObj, JsonValue};
use crate::seal::{CheckedHandoff, ExportFileEntry, OLEAN_MAGIC, is_forbidden_olean_path};
use crate::sha256::{Digest, Sha256};
use crate::whitelist::ExportHeader;

/// Maximum permitted JSON nesting depth for export body records.
pub const MAX_BODY_NESTING_DEPTH: usize = 32;
/// Default maximum byte length of a single export body line (16 MiB).
pub const DEFAULT_MAX_LINE_BYTES: usize = 16 * 1024 * 1024;
/// Default maximum total byte length of an export stream (256 MiB).
pub const DEFAULT_MAX_TOTAL_BYTES: u64 = 256 * 1024 * 1024;

/// Byte-size limits enforced while streaming an export.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ExportLimits {
    pub max_line_bytes: usize,
    pub max_total_bytes: u64,
}

impl Default for ExportLimits {
    fn default() -> Self {
        Self {
            max_line_bytes: DEFAULT_MAX_LINE_BYTES,
            max_total_bytes: DEFAULT_MAX_TOTAL_BYTES,
        }
    }
}

/// Summary produced when an export stream passes header, body, and closure checks.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ValidatedExport {
    pub header: ExportHeader,
    pub bytes: u64,
    pub lines: u64,
    pub sha256: Digest,
    pub declaration_count: u64,
    pub name_count: u64,
    pub level_count: u64,
    pub expr_count: u64,
}

macro_rules! define_export_error_kinds {
    ( $( $v:ident => $l:literal, )+ ) => {
        /// Machine-readable reason an export stream was rejected.
        #[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
        pub enum ExportErrorKind { $( $v, )+ InvalidHeader(HeaderErrorKind) }
        impl fmt::Display for ExportErrorKind {
            fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                match self {
                    $( Self::$v => f.write_str($l), )+
                    Self::InvalidHeader(k) => write!(f, "invalid export header ({k})"),
                }
            }
        }
        const UNIT_KINDS: &[ExportErrorKind] = &[ $( ExportErrorKind::$v, )+ ];
    };
}

define_export_error_kinds! {
    IoError => "io error",
    EmptyTargets => "empty target list",
    InvalidTarget => "invalid target constant name",
    DuplicateTarget => "duplicate target constant name",
    TotalSizeExceeded => "export total byte limit exceeded",
    LineTooLong => "export body line too long",
    MissingNewline => "missing trailing newline",
    CarriageReturn => "carriage return in export body line",
    InvalidUtf8 => "invalid UTF-8 in export body line",
    EmptyLine => "blank export body line",
    MalformedJson => "malformed JSON in export body",
    InvalidEscape => "invalid JSON string escape in export body",
    LoneSurrogate => "unpaired UTF-16 surrogate in export body",
    NestingTooDeep => "JSON nesting depth exceeded in export body",
    TrailingContent => "trailing content after JSON record",
    NotAnObject => "export body record is not a JSON object",
    DuplicateKey => "duplicate JSON object key in export body",
    UnexpectedMeta => "meta header record after line 1",
    UnknownRecordKind => "unknown export record kind",
    InvalidSchema => "export record violates format 3.1.0 schema",
    DuplicateIndex => "duplicate table index",
    NonSequentialIndex => "non-sequential table index",
    DanglingIndex => "dangling table index reference",
    UnsupportedMData => "unsupported mdata expression record",
    UnsafeDeclaration => "unsafe or partial declaration is forbidden",
    DuplicateDeclaration => "duplicate constant declaration",
    UndeclaredConstant => "reference to undeclared constant",
    EmptyExport => "export contains no declarations",
    MissingTarget => "requested target constant was not declared",
}

use ExportErrorKind as E;

const ALL_KINDS_ARR: [ExportErrorKind; UNIT_KINDS.len() + ALL_REJECTION_KINDS.len()] = {
    let mut arr = [E::IoError; UNIT_KINDS.len() + ALL_REJECTION_KINDS.len()];
    let mut i = 0;
    while i < arr.len() {
        arr[i] = if i < UNIT_KINDS.len() {
            UNIT_KINDS[i]
        } else {
            E::InvalidHeader(ALL_REJECTION_KINDS[i - UNIT_KINDS.len()])
        };
        i += 1;
    }
    arr
};

/// Every export validation rejection kind, including all header rejection kinds.
pub const ALL_EXPORT_ERROR_KINDS: &[ExportErrorKind] = &ALL_KINDS_ARR;

/// Error returned when streaming export validation fails.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExportError {
    kind: ExportErrorKind,
    line: Option<u64>,
    message: String,
}

impl ExportError {
    pub fn kind(&self) -> ExportErrorKind {
        self.kind
    }
    pub fn line(&self) -> Option<u64> {
        self.line
    }
    pub fn message(&self) -> &str {
        &self.message
    }
}
impl fmt::Display for ExportError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.line {
            Some(l) => write!(f, "{} at line {l}: {}", self.kind, self.message),
            None => write!(f, "{}: {}", self.kind, self.message),
        }
    }
}
impl Error for ExportError {}

/// Machine-readable reason loading a retained export from a [`CheckedHandoff`] failed.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ExportLoadErrorKind {
    NotFound,
    SymlinkRejected,
    DirectoryRejected,
    NotRegularFile,
    OleanPathRejected,
    OleanMagicRejected,
    IoError,
    ExportValidation(ExportErrorKind),
    DigestMismatch,
    ManifestInconsistent,
}

impl fmt::Display for ExportLoadErrorKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::NotFound => f.write_str("export file not found"),
            Self::SymlinkRejected => f.write_str("symlink rejected while loading export"),
            Self::DirectoryRejected => f.write_str("directory rejected while loading export"),
            Self::NotRegularFile => f.write_str("non-regular file rejected while loading export"),
            Self::OleanPathRejected => f.write_str(".olean path rejected while loading export"),
            Self::OleanMagicRejected => {
                f.write_str(".olean file magic rejected while loading export")
            }
            Self::IoError => f.write_str("io error while loading export"),
            Self::ExportValidation(k) => write!(f, "export validation failed ({k})"),
            Self::DigestMismatch => {
                f.write_str("export content or metadata disagrees with sealed manifest")
            }
            Self::ManifestInconsistent => {
                f.write_str("checked handoff manifest and statement path disagree")
            }
        }
    }
}

define_error!(
    "Error returned when single-pass handoff loading fails.",
    ExportLoadError,
    ExportLoadErrorKind
);

impl From<FsError> for ExportLoadError {
    fn from(err: FsError) -> Self {
        let kind = match err.kind {
            FsErrorKind::NotFound => ExportLoadErrorKind::NotFound,
            FsErrorKind::SymlinkRejected => ExportLoadErrorKind::SymlinkRejected,
            FsErrorKind::DirectoryRejected => ExportLoadErrorKind::DirectoryRejected,
            FsErrorKind::NotRegularFile => ExportLoadErrorKind::NotRegularFile,
            FsErrorKind::NotDirectory | FsErrorKind::IoError => ExportLoadErrorKind::IoError,
        };
        Self::new(kind, err.message())
    }
}

/// Compact canonical identifier for a Lean hierarchical name in a [`ParsedExport`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct NameId(u32);

impl NameId {
    /// Canonical identifier for Lean's `Name.anonymous` (index `0`).
    pub const ANONYMOUS: Self = Self(0);

    /// Returns the raw `u32` index inside the owning [`ParsedExport`].
    pub fn raw(self) -> u32 {
        self.0
    }

    pub(crate) fn from_raw(raw: u32) -> Self {
        Self(raw)
    }
}

/// Compact identifier for a universe level in a [`ParsedExport`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct LevelId(u32);

impl LevelId {
    /// Identifier for implicit `Level.zero` (index `0`).
    pub const ZERO: Self = Self(0);

    /// Returns the raw `u32` index inside the owning [`ParsedExport`].
    pub fn raw(self) -> u32 {
        self.0
    }

    pub(crate) fn from_raw(raw: u32) -> Self {
        Self(raw)
    }
}

/// Compact identifier for an expression node in a [`ParsedExport`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ExprId(u32);

impl ExprId {
    /// Returns the raw `u32` index inside the owning [`ParsedExport`].
    pub fn raw(self) -> u32 {
        self.0
    }

    pub(crate) fn from_raw(raw: u32) -> Self {
        Self(raw)
    }
}

/// Compact identifier for an inductive declaration block in a [`ParsedExport`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct BlockId(u32);

impl BlockId {
    /// Returns the raw `u32` index inside the owning [`ParsedExport`].
    pub fn raw(self) -> u32 {
        self.0
    }
}

/// Opaque slice handle into [`ParsedExport`]'s pooled universe level arguments.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct LevelSlice {
    start: u32,
    len: u32,
}

impl LevelSlice {
    /// Returns the number of universe level arguments in this slice.
    pub fn len(self) -> usize {
        self.len as usize
    }

    /// Returns `true` when this slice contains no level arguments.
    pub fn is_empty(self) -> bool {
        self.len == 0
    }
}

/// Opaque handle into [`ParsedExport`]'s literal string pool (`natVal` or `strVal`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct LitId(u32);

/// One node in [`ParsedExport`]'s canonical hierarchical name table.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum NameNode {
    Anonymous,
    Str { parent: NameId, seg: String },
    Num { parent: NameId, idx: u64 },
}

/// Borrowed component of a Lean hierarchical name, distinguishing string and numeric segments.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum NameComponent<'a> {
    Str(&'a str),
    Num(u64),
}

/// One node in [`ParsedExport`]'s universe level table.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum LevelNode {
    Zero,
    Succ(LevelId),
    Max(LevelId, LevelId),
    Imax(LevelId, LevelId),
    Param(NameId),
}

/// Binder annotation on `lam` and `forallE` expressions.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum BinderInfo {
    Default,
    Implicit,
    StrictImplicit,
    InstImplicit,
}

/// Compact `Copy` expression node stored in [`ParsedExport`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ExprNode {
    BVar(u64),
    Sort(LevelId),
    Const {
        name: NameId,
        levels: LevelSlice,
    },
    App {
        func: ExprId,
        arg: ExprId,
    },
    Lam {
        name: NameId,
        ty: ExprId,
        body: ExprId,
        info: BinderInfo,
    },
    ForallE {
        name: NameId,
        ty: ExprId,
        body: ExprId,
        info: BinderInfo,
    },
    LetE {
        name: NameId,
        ty: ExprId,
        value: ExprId,
        body: ExprId,
        nondep: bool,
    },
    Proj {
        type_name: NameId,
        idx: u64,
        struct_expr: ExprId,
    },
    NatVal(LitId),
    StrVal(LitId),
}

/// Quotient declaration kind in format 3.1.0.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum QuotKind {
    Type,
    Ctor,
    Lift,
    Ind,
}

/// Reducibility hints on a `def` declaration.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ReducibilityHints {
    Opaque,
    Abbrev,
    Regular(u32),
}

/// One reduction rule inside an inductive recursor declaration.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RecursorRule {
    ctor: NameId,
    nfields: u64,
    rhs: ExprId,
}

impl RecursorRule {
    pub fn ctor(&self) -> NameId {
        self.ctor
    }
    pub fn nfields(&self) -> u64 {
        self.nfields
    }
    pub fn rhs(&self) -> ExprId {
        self.rhs
    }
}

/// Member constant names belonging to one inductive declaration block.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct InductiveBlock {
    types: Vec<NameId>,
    ctors: Vec<NameId>,
    recs: Vec<NameId>,
}

impl InductiveBlock {
    pub fn types(&self) -> &[NameId] {
        &self.types
    }
    pub fn ctors(&self) -> &[NameId] {
        &self.ctors
    }
    pub fn recs(&self) -> &[NameId] {
        &self.recs
    }
}

/// Kind-specific payload of a validated declaration in [`ParsedExport`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DeclKind {
    Axiom,
    Quot {
        kind: QuotKind,
    },
    Def {
        value: ExprId,
        hints: ReducibilityHints,
        all: Vec<NameId>,
    },
    Opaque {
        value: ExprId,
        all: Vec<NameId>,
    },
    Thm {
        value: ExprId,
        all: Vec<NameId>,
    },
    InductiveType {
        block: BlockId,
        num_params: u64,
        num_indices: u64,
        all: Vec<NameId>,
        ctors: Vec<NameId>,
        num_nested: u64,
        is_rec: bool,
        is_reflexive: bool,
    },
    InductiveCtor {
        block: BlockId,
        induct: NameId,
        cidx: u64,
        num_params: u64,
        num_fields: u64,
    },
    InductiveRec {
        block: BlockId,
        all: Vec<NameId>,
        num_params: u64,
        num_indices: u64,
        num_motives: u64,
        num_minors: u64,
        rules: Vec<RecursorRule>,
        k: bool,
    },
}

/// One validated constant declaration retained inside [`ParsedExport`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DeclRecord {
    name: NameId,
    level_params: Vec<NameId>,
    ty: ExprId,
    kind: DeclKind,
}

impl DeclRecord {
    pub fn name(&self) -> NameId {
        self.name
    }
    pub fn level_params(&self) -> &[NameId] {
        &self.level_params
    }
    pub fn ty(&self) -> ExprId {
        self.ty
    }
    pub fn kind(&self) -> &DeclKind {
        &self.kind
    }
    /// Returns the owning inductive block ID when this declaration is an
    /// inductive type, constructor, or recursor.
    pub fn inductive_block(&self) -> Option<BlockId> {
        match self.kind {
            DeclKind::InductiveType { block, .. }
            | DeclKind::InductiveCtor { block, .. }
            | DeclKind::InductiveRec { block, .. } => Some(block),
            _ => None,
        }
    }
}

/// Validated format 3.1.0 export together with its retained compact tables.
///
/// Constructed exclusively by [`parse_export_stream`] or the single-pass
/// [`CheckedHandoff`] loaders so unvalidated format structures cannot be forged.
/// Note that [`parse_export_stream`] validates format 3.1.0 syntax and closure
/// only and does not bind a seal manifest; only [`load_proof_from_handoff`],
/// [`load_statement_from_handoff`], and [`load_handoff_exports`] verify the
/// parsed stream against a sealed [`CheckedHandoff`].
///
/// Compact table identifiers ([`NameId`], [`LevelId`], [`ExprId`], [`BlockId`],
/// [`LevelSlice`], and [`LitId`]) are meaningful only inside the [`ParsedExport`]
/// instance that produced them; passing an identifier into another
/// [`ParsedExport`] reads an unrelated node or panics out of bounds.
#[derive(Clone, Debug)]
pub struct ParsedExport {
    summary: ValidatedExport,
    targets: Vec<NameId>,
    names: Vec<NameNode>,
    intern: HashMap<(u32, NameSeg), u32>,
    levels: Vec<LevelNode>,
    exprs: Vec<ExprNode>,
    const_levels: Vec<LevelId>,
    nat_vals: Vec<String>,
    str_vals: Vec<String>,
    decls: Vec<DeclRecord>,
    decl_index: HashMap<NameId, u32>,
    inductive_blocks: Vec<InductiveBlock>,
    implicit_nat: Option<NameId>,
    implicit_char_of_nat: Option<NameId>,
    implicit_string_of_list: Option<NameId>,
}

impl ParsedExport {
    /// Returns the byte count, line count, SHA-256 digest, header, and table counts
    /// computed in the same single pass that built this export.
    pub fn summary(&self) -> &ValidatedExport {
        &self.summary
    }

    /// Returns the resolved canonical [`NameId`] for each requested target in order.
    pub fn targets(&self) -> &[NameId] {
        &self.targets
    }

    /// Returns the number of unique canonical names, including `NameId::ANONYMOUS` at `0`.
    pub fn unique_name_count(&self) -> usize {
        self.names.len()
    }

    /// Returns the canonical name node for `id`.
    pub fn name(&self, id: NameId) -> &NameNode {
        &self.names[id.0 as usize]
    }

    /// Expands `id` from root to leaf into its component list without recursion.
    pub fn name_components(&self, id: NameId) -> Vec<NameComponent<'_>> {
        let mut parts = Vec::new();
        let mut cur = id;
        while cur != NameId::ANONYMOUS {
            match &self.names[cur.0 as usize] {
                NameNode::Anonymous => break,
                NameNode::Str { parent, seg } => {
                    parts.push(NameComponent::Str(seg.as_str()));
                    cur = *parent;
                }
                NameNode::Num { parent, idx } => {
                    parts.push(NameComponent::Num(*idx));
                    cur = *parent;
                }
            }
        }
        parts.reverse();
        parts
    }

    /// Deterministically orders two canonical names component-by-component from root to leaf.
    ///
    /// Allocates two component vectors proportional to name depth on each call;
    /// callers sorting large sets of names should precompute integer ranks in a
    /// single non-recursive pass instead of calling this repeatedly inside a sort.
    pub fn cmp_names(&self, a: NameId, b: NameId) -> Ordering {
        if a == b {
            return Ordering::Equal;
        }
        self.name_components(a).cmp(&self.name_components(b))
    }

    /// Looks up a canonical name by its exact sequence of root-to-leaf components.
    pub fn lookup_name(&self, components: &[NameComponent<'_>]) -> Option<NameId> {
        let mut cur = 0u32;
        for &comp in components {
            let seg = match comp {
                NameComponent::Str(s) => NameSeg::Str(s.to_owned()),
                NameComponent::Num(n) => NameSeg::Num(n),
            };
            cur = *self.intern.get(&(cur, seg))?;
        }
        Some(NameId(cur))
    }

    /// Resolves a dotted target name using the exact 1-to-1 segment mapping
    /// used during streaming export validation.
    pub fn resolve_target(&self, target: &str) -> Option<NameId> {
        if !is_valid_target_name(target) {
            return None;
        }
        resolve_dotted_in_intern(&self.intern, target).map(NameId)
    }

    /// Returns the number of universe level nodes, including `LevelId::ZERO` at `0`.
    pub fn level_count(&self) -> usize {
        self.levels.len()
    }

    /// Returns the universe level node for `id`.
    pub fn level(&self, id: LevelId) -> LevelNode {
        self.levels[id.0 as usize]
    }

    /// Returns the number of retained expression nodes.
    pub fn expr_count(&self) -> usize {
        self.exprs.len()
    }

    /// Returns the compact expression node for `id`.
    pub fn expr(&self, id: ExprId) -> ExprNode {
        self.exprs[id.0 as usize]
    }

    /// Returns the universe level arguments referenced by a [`ExprNode::Const`].
    pub fn const_levels(&self, slice: LevelSlice) -> &[LevelId] {
        let start = slice.start as usize;
        let end = start + slice.len as usize;
        &self.const_levels[start..end]
    }

    /// Returns the validated canonical decimal text for a [`ExprNode::NatVal`].
    pub fn nat_val(&self, id: LitId) -> &str {
        &self.nat_vals[id.0 as usize]
    }

    /// Returns the decoded UTF-8 string for a [`ExprNode::StrVal`].
    pub fn str_val(&self, id: LitId) -> &str {
        &self.str_vals[id.0 as usize]
    }

    /// Returns all retained constant declarations in stream declaration order.
    pub fn decls(&self) -> &[DeclRecord] {
        &self.decls
    }

    /// Looks up a retained constant declaration by its canonical [`NameId`].
    pub fn decl(&self, name: NameId) -> Option<&DeclRecord> {
        self.decl_index
            .get(&name)
            .map(|&idx| &self.decls[idx as usize])
    }

    /// Returns the number of retained inductive declaration blocks.
    pub fn inductive_block_count(&self) -> usize {
        self.inductive_blocks.len()
    }

    /// Returns the inductive block members for `id`.
    pub fn inductive_block(&self, id: BlockId) -> &InductiveBlock {
        &self.inductive_blocks[id.0 as usize]
    }

    /// Canonical [`NameId`] for top-level `Nat`, when declared or named in this export.
    pub fn implicit_nat(&self) -> Option<NameId> {
        self.implicit_nat
    }

    /// Canonical [`NameId`] for `Char.ofNat`, when declared or named in this export.
    pub fn implicit_char_of_nat(&self) -> Option<NameId> {
        self.implicit_char_of_nat
    }

    /// Canonical [`NameId`] for `String.ofList`, when declared or named in this export.
    pub fn implicit_string_of_list(&self) -> Option<NameId> {
        self.implicit_string_of_list
    }

    /// Deterministic analytical estimate of heap bytes owned by this retained
    /// export's tables (excluding allocator metadata).
    pub fn estimated_heap_bytes(&self) -> usize {
        use std::mem::size_of;
        let mut total = self.targets.capacity() * size_of::<NameId>()
            + self.names.capacity() * size_of::<NameNode>()
            + self.levels.capacity() * size_of::<LevelNode>()
            + self.exprs.capacity() * size_of::<ExprNode>()
            + self.const_levels.capacity() * size_of::<LevelId>()
            + self.nat_vals.capacity() * size_of::<String>()
            + self.str_vals.capacity() * size_of::<String>()
            + self.decls.capacity() * size_of::<DeclRecord>()
            + self.inductive_blocks.capacity() * size_of::<InductiveBlock>()
            + hashmap_bucket_count(self.intern.capacity())
                * (size_of::<((u32, NameSeg), u32)>() + 1)
            + hashmap_bucket_count(self.decl_index.capacity()) * (size_of::<(NameId, u32)>() + 1);
        for n in &self.names {
            if let NameNode::Str { seg, .. } = n {
                total += seg.capacity();
            }
        }
        for (_, seg) in self.intern.keys() {
            if let NameSeg::Str(s) = seg {
                total += s.capacity();
            }
        }
        for s in &self.nat_vals {
            total += s.capacity();
        }
        for s in &self.str_vals {
            total += s.capacity();
        }
        for d in &self.decls {
            total += d.level_params.capacity() * size_of::<NameId>();
            match &d.kind {
                DeclKind::Def { all, .. }
                | DeclKind::Opaque { all, .. }
                | DeclKind::Thm { all, .. } => {
                    total += all.capacity() * size_of::<NameId>();
                }
                DeclKind::InductiveType { all, ctors, .. } => {
                    total += (all.capacity() + ctors.capacity()) * size_of::<NameId>();
                }
                DeclKind::InductiveRec { all, rules, .. } => {
                    total += all.capacity() * size_of::<NameId>()
                        + rules.capacity() * size_of::<RecursorRule>();
                }
                DeclKind::Axiom | DeclKind::Quot { .. } | DeclKind::InductiveCtor { .. } => {}
            }
        }
        for b in &self.inductive_blocks {
            total +=
                (b.types.capacity() + b.ctors.capacity() + b.recs.capacity()) * size_of::<NameId>();
        }
        total
    }
}

fn hashmap_bucket_count(cap: usize) -> usize {
    if cap == 0 {
        0
    } else {
        cap.saturating_mul(8).div_ceil(7).max(4).next_power_of_two()
    }
}

fn eerr(kind: E, line: Option<u64>, msg: impl Into<String>) -> ExportError {
    ExportError {
        kind,
        line,
        message: msg.into(),
    }
}
fn lerr(l: u64, k: E) -> ExportError {
    eerr(k, Some(l), k.to_string())
}
fn lmsg(l: u64, k: E, msg: impl Into<String>) -> ExportError {
    eerr(k, Some(l), msg)
}
fn req(ok: bool, k: E, msg: impl Into<String>) -> Result<(), ExportError> {
    ok.then_some(()).ok_or_else(|| eerr(k, None, msg))
}

fn checked_u32_index(idx: u64, line: u64) -> Result<u32, ExportError> {
    u32::try_from(idx).map_err(|_| {
        lmsg(
            line,
            E::InvalidSchema,
            format!("table index {idx} exceeds u32::MAX"),
        )
    })
}

/// Returns `true` if `target` is a non-empty dotted Lean constant name with no
/// empty segments or control characters.
pub fn is_valid_target_name(target: &str) -> bool {
    !target.is_empty()
        && !target.chars().any(char::is_control)
        && target.split('.').all(|seg| !seg.is_empty())
}

/// Validates a format 3.1.0 export stream while hashing every consumed byte
/// and enforcing declaration dependency closure for `targets`.
pub fn validate_export_stream<R: BufRead>(
    reader: &mut R,
    targets: &[&str],
    limits: ExportLimits,
) -> Result<ValidatedExport, ExportError> {
    let (summary, retained) = run_export_stream(reader, targets, limits, false)?;
    debug_assert!(retained.is_none());
    Ok(summary)
}

/// Validates a format 3.1.0 export stream and retains its compact tables in
/// the exact same single pass that computes byte count, line count, and SHA-256.
pub fn parse_export_stream<R: BufRead>(
    reader: &mut R,
    targets: &[&str],
    limits: ExportLimits,
) -> Result<ParsedExport, ExportError> {
    let (_, retained) = run_export_stream(reader, targets, limits, true)?;
    Ok(retained.expect("retained export present when retain=true"))
}

/// Loads and validates the proof-side export from a [`CheckedHandoff`] in one
/// single pass: opens the private copy with no-follow flags, rejects `.olean`
/// paths and magic bytes, streams validation and table construction while
/// hashing the exact consumed bytes, and verifies the manifest's header,
/// length, line count, and SHA-256 before returning.
pub fn load_proof_from_handoff(
    handoff: &CheckedHandoff,
    limits: ExportLimits,
) -> Result<ParsedExport, ExportLoadError> {
    fs_util::ensure_dir(handoff.private_dir(), false)?;
    let manifest = handoff.manifest();
    let targets: Vec<&str> = manifest.targets.iter().map(String::as_str).collect();
    load_export_file_single_pass(
        handoff.proof_path(),
        &manifest.proof,
        &manifest.header,
        &targets,
        limits,
    )
}

/// Loads and validates the optional statement-side export from a
/// [`CheckedHandoff`] in one single pass, returning `Ok(None)` when no
/// statement-side export is present in the bundle.
pub fn load_statement_from_handoff(
    handoff: &CheckedHandoff,
    limits: ExportLimits,
) -> Result<Option<ParsedExport>, ExportLoadError> {
    fs_util::ensure_dir(handoff.private_dir(), false)?;
    let manifest = handoff.manifest();
    match (handoff.statement_path(), manifest.statement.as_ref()) {
        (None, None) => Ok(None),
        (Some(path), Some(entry)) => {
            let targets: Vec<&str> = manifest.targets.iter().map(String::as_str).collect();
            load_export_file_single_pass(path, entry, &manifest.header, &targets, limits).map(Some)
        }
        _ => Err(ExportLoadError::new(
            ExportLoadErrorKind::ManifestInconsistent,
            "statement_path presence disagrees with manifest.statement",
        )),
    }
}

/// Loads both the proof-side export and any statement-side export from a
/// [`CheckedHandoff`], each in a single digest-verified pass.
pub fn load_handoff_exports(
    handoff: &CheckedHandoff,
    limits: ExportLimits,
) -> Result<(ParsedExport, Option<ParsedExport>), ExportLoadError> {
    let proof = load_proof_from_handoff(handoff, limits)?;
    let statement = load_statement_from_handoff(handoff, limits)?;
    Ok((proof, statement))
}

fn load_export_file_single_pass(
    path: &Path,
    expected_entry: &ExportFileEntry,
    expected_header: &ExportHeader,
    targets: &[&str],
    limits: ExportLimits,
) -> Result<ParsedExport, ExportLoadError> {
    if is_forbidden_olean_path(path) {
        return Err(ExportLoadError::new(
            ExportLoadErrorKind::OleanPathRejected,
            path.display().to_string(),
        ));
    }
    let file = fs_util::open_no_follow(path)?;
    let manifest_capped = expected_entry.bytes <= limits.max_total_bytes;
    let effective_limits = ExportLimits {
        max_line_bytes: limits.max_line_bytes,
        max_total_bytes: limits.max_total_bytes.min(expected_entry.bytes),
    };
    let mut guarded = MagicGuardReader::new(BufReader::new(file));
    let parsed = match parse_export_stream(&mut guarded, targets, effective_limits) {
        Ok(p) => p,
        Err(_) if guarded.olean_magic => {
            return Err(ExportLoadError::new(
                ExportLoadErrorKind::OleanMagicRejected,
                path.display().to_string(),
            ));
        }
        Err(err) if manifest_capped && err.kind() == ExportErrorKind::TotalSizeExceeded => {
            return Err(ExportLoadError::new(
                ExportLoadErrorKind::DigestMismatch,
                format!(
                    "{}: stream exceeded manifest byte length {}",
                    path.display(),
                    expected_entry.bytes
                ),
            ));
        }
        Err(err) => {
            return Err(ExportLoadError::new(
                ExportLoadErrorKind::ExportValidation(err.kind()),
                err.to_string(),
            ));
        }
    };
    let s = parsed.summary();
    if &s.header != expected_header
        || s.bytes != expected_entry.bytes
        || s.lines != expected_entry.lines
        || s.sha256 != expected_entry.sha256
    {
        return Err(ExportLoadError::new(
            ExportLoadErrorKind::DigestMismatch,
            format!(
                "{}: manifest expects {} bytes / {} lines / {}, read {} bytes / {} lines / {}",
                path.display(),
                expected_entry.bytes,
                expected_entry.lines,
                expected_entry.sha256,
                s.bytes,
                s.lines,
                s.sha256
            ),
        ));
    }
    Ok(parsed)
}

struct MagicGuardReader<R> {
    inner: R,
    magic: [u8; 5],
    seen: usize,
    olean_magic: bool,
}

impl<R> MagicGuardReader<R> {
    fn new(inner: R) -> Self {
        Self {
            inner,
            magic: [0u8; 5],
            seen: 0,
            olean_magic: false,
        }
    }
}

impl<R: BufRead> Read for MagicGuardReader<R> {
    fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
        let a = self.fill_buf()?;
        let n = a.len().min(buf.len());
        buf[..n].copy_from_slice(&a[..n]);
        self.consume(n);
        Ok(n)
    }
}

impl<R: BufRead> BufRead for MagicGuardReader<R> {
    fn fill_buf(&mut self) -> io::Result<&[u8]> {
        if self.olean_magic {
            return Err(io::Error::other("olean magic rejected"));
        }
        let buf = self.inner.fill_buf()?;
        if self.seen < OLEAN_MAGIC.len() && !buf.is_empty() {
            let need = OLEAN_MAGIC.len() - self.seen;
            let avail = need.min(buf.len());
            let mut probe = self.magic;
            probe[self.seen..self.seen + avail].copy_from_slice(&buf[..avail]);
            if self.seen + avail == OLEAN_MAGIC.len() && &probe == OLEAN_MAGIC {
                self.olean_magic = true;
                return Err(io::Error::other("olean magic rejected"));
            }
        }
        Ok(buf)
    }

    fn consume(&mut self, amt: usize) {
        if self.seen < OLEAN_MAGIC.len()
            && amt > 0
            && let Ok(buf) = self.inner.fill_buf()
        {
            let take = amt.min(buf.len()).min(OLEAN_MAGIC.len() - self.seen);
            self.magic[self.seen..self.seen + take].copy_from_slice(&buf[..take]);
            self.seen += take;
            if self.seen == OLEAN_MAGIC.len() && &self.magic == OLEAN_MAGIC {
                self.olean_magic = true;
            }
        }
        self.inner.consume(amt);
    }
}

fn run_export_stream<R: BufRead>(
    reader: &mut R,
    targets: &[&str],
    limits: ExportLimits,
    retain: bool,
) -> Result<(ValidatedExport, Option<ParsedExport>), ExportError> {
    req(!targets.is_empty(), E::EmptyTargets, "targets is empty")?;
    let mut seen = HashSet::with_capacity(targets.len());
    for &t in targets {
        let msg = || format!("target {t:?}");
        req(is_valid_target_name(t), E::InvalidTarget, msg())?;
        req(seen.insert(t), E::DuplicateTarget, msg())?;
    }

    let mut ctr = CountingReader {
        inner: reader,
        hasher: Sha256::new(),
        bytes: 0,
        max: limits.max_total_bytes,
        exceeded: false,
        io_failed: false,
    };
    let header = match header::read_and_verify_header(&mut ctr) {
        Ok(h) => h,
        Err(_) if ctr.exceeded => return Err(lerr(1, E::TotalSizeExceeded)),
        Err(e) => return Err(eerr(E::InvalidHeader(e.kind()), Some(1), e.message())),
    };

    let mut st = State {
        line: 1,
        canon: vec![0],
        next_canon_name: 1,
        next_il: 1,
        retain: retain.then(RetainedBuilder::new),
        ..State::default()
    };
    let mut buf = Vec::with_capacity(limits.max_line_bytes.min(4096));
    let mut line_no: u64 = 1;
    while header::read_bounded_line(&mut ctr, limits.max_line_bytes, &mut buf).map_err(
        |e| match e {
            LineError::TooLong => lerr(line_no + 1, E::LineTooLong),
            LineError::MissingNewline => lerr(line_no + 1, E::MissingNewline),
            LineError::Io(_) if ctr.exceeded => lerr(line_no + 1, E::TotalSizeExceeded),
            LineError::Io(io) => eerr(E::IoError, Some(line_no + 1), io.to_string()),
        },
    )? {
        line_no += 1;
        st.line = line_no;
        st.process_line(&buf)?;
    }

    req(!ctr.io_failed, E::IoError, "buffer failed during consume")?;
    req(st.decls > 0, E::EmptyExport, "zero declarations")?;
    let mut target_ids = if retain {
        Vec::with_capacity(targets.len())
    } else {
        Vec::new()
    };
    for &t in targets {
        let Some(cid) = resolve_dotted_in_intern(&st.intern, t) else {
            return Err(eerr(E::MissingTarget, None, format!("target {t:?}")));
        };
        req(
            st.declared.contains(&cid),
            E::MissingTarget,
            format!("target {t:?}"),
        )?;
        if retain {
            target_ids.push(NameId(cid));
        }
    }
    let summary = ValidatedExport {
        header,
        bytes: ctr.bytes,
        lines: line_no,
        sha256: ctr.hasher.finalize(),
        declaration_count: st.decls,
        name_count: (st.canon.len() - 1) as u64,
        level_count: st.next_il - 1,
        expr_count: st.exprs.len() as u64,
    };
    let parsed = st.retain.map(|rb| ParsedExport {
        summary: summary.clone(),
        targets: target_ids,
        names: rb.names,
        intern: st.intern,
        levels: rb.levels,
        exprs: rb.exprs,
        const_levels: rb.const_levels,
        nat_vals: rb.nat_vals,
        str_vals: rb.str_vals,
        decls: rb.decls,
        decl_index: rb.decl_index,
        inductive_blocks: rb.inductive_blocks,
        implicit_nat: st.lit_ids[0].map(NameId),
        implicit_char_of_nat: st.lit_ids[3].map(NameId),
        implicit_string_of_list: st.lit_ids[4].map(NameId),
    });
    Ok((summary, parsed))
}

struct CountingReader<'a, R> {
    inner: &'a mut R,
    hasher: Sha256,
    bytes: u64,
    max: u64,
    exceeded: bool,
    io_failed: bool,
}

impl<R: BufRead> Read for CountingReader<'_, R> {
    fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
        let a = self.fill_buf()?;
        let n = a.len().min(buf.len());
        buf[..n].copy_from_slice(&a[..n]);
        self.consume(n);
        Ok(n)
    }
}

impl<R: BufRead> BufRead for CountingReader<'_, R> {
    fn fill_buf(&mut self) -> io::Result<&[u8]> {
        if self.io_failed {
            return Err(io::Error::other("underlying buffer failed during consume"));
        }
        if self.exceeded {
            return Err(io::Error::other("byte limit exceeded"));
        }
        let buf = self.inner.fill_buf()?;
        if !buf.is_empty() && self.bytes >= self.max {
            self.exceeded = true;
            return Err(io::Error::other("byte limit exceeded"));
        }
        let rem = (self.max - self.bytes).min(usize::MAX as u64) as usize;
        Ok(&buf[..buf.len().min(rem)])
    }
    fn consume(&mut self, amt: usize) {
        if amt > 0 {
            match self.inner.fill_buf() {
                Ok(buf) => {
                    let take = amt.min(buf.len());
                    self.io_failed |= take < amt;
                    self.hasher.update(&buf[..take]);
                    self.bytes = self.bytes.saturating_add(take as u64);
                    self.exceeded |= self.bytes > self.max;
                }
                Err(_) => self.io_failed = true,
            }
        }
        self.inner.consume(amt);
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum NameSeg {
    Str(String),
    Num(u64),
}

fn resolve_dotted_in_intern(intern: &HashMap<(u32, NameSeg), u32>, target: &str) -> Option<u32> {
    let mut cur = 0u32;
    for seg in target.split('.') {
        let key = if json::is_nat_decimal(seg) {
            let v = seg.parse::<u64>().ok()?;
            NameSeg::Num(v)
        } else {
            NameSeg::Str(seg.to_string())
        };
        cur = *intern.get(&(cur, key))?;
    }
    Some(cur)
}

#[derive(Clone, Copy, Default)]
struct StreamExprNode {
    children: [u32; 3],
    const_ref: u32,
    child_count: u8,
    needs_nat: bool,
    needs_str: bool,
}

struct RetainedBuilder {
    names: Vec<NameNode>,
    levels: Vec<LevelNode>,
    exprs: Vec<ExprNode>,
    const_levels: Vec<LevelId>,
    nat_vals: Vec<String>,
    str_vals: Vec<String>,
    decls: Vec<DeclRecord>,
    decl_index: HashMap<NameId, u32>,
    inductive_blocks: Vec<InductiveBlock>,
}

impl RetainedBuilder {
    fn new() -> Self {
        Self {
            names: vec![NameNode::Anonymous],
            levels: vec![LevelNode::Zero],
            exprs: Vec::new(),
            const_levels: Vec::new(),
            nat_vals: Vec::new(),
            str_vals: Vec::new(),
            decls: Vec::new(),
            decl_index: HashMap::new(),
            inductive_blocks: Vec::new(),
        }
    }

    fn push_decl(&mut self, record: DeclRecord, line: u64) -> Result<(), ExportError> {
        let idx = checked_u32_index(self.decls.len() as u64, line)?;
        self.decl_index.insert(record.name, idx);
        self.decls.push(record);
        Ok(())
    }
}

#[derive(Default)]
struct State {
    line: u64,
    canon: Vec<u32>,
    next_canon_name: u64,
    intern: HashMap<(u32, NameSeg), u32>,
    lit_ids: [Option<u32>; 5],
    lit_ok: [bool; 3],
    next_il: u64,
    exprs: Vec<StreamExprNode>,
    verified: Vec<bool>,
    stack: Vec<usize>,
    declared: HashSet<u32>,
    decls: u64,
    retain: Option<RetainedBuilder>,
}

impl State {
    fn ok(&self, cond: bool, k: E) -> Result<(), ExportError> {
        cond.then_some(()).ok_or_else(|| lerr(self.line, k))
    }
    fn okm(&self, cond: bool, k: E, m: impl Into<String>) -> Result<(), ExportError> {
        cond.then_some(()).ok_or_else(|| lmsg(self.line, k, m))
    }
    fn bad<T>(&self, opt: Option<T>) -> Result<T, ExportError> {
        opt.ok_or_else(|| lerr(self.line, E::InvalidSchema))
    }
    fn obj(&self, val: JsonValue, keys: &str) -> Result<JsonObj, ExportError> {
        self.bad(JsonObj::exact(val, keys))
    }
    fn u64v(&self, v: JsonValue) -> Result<u64, ExportError> {
        self.bad(json::parse_u64_value(v))
    }
    fn name(&self, idx: u64, anon: bool) -> Result<u32, ExportError> {
        self.ok(idx < self.canon.len() as u64, E::DanglingIndex)?;
        self.ok(anon || idx != 0, E::InvalidSchema)?;
        Ok(self.canon[idx as usize])
    }
    fn level(&self, idx: u64) -> Result<LevelId, ExportError> {
        self.ok(idx < self.next_il, E::DanglingIndex)?;
        Ok(LevelId(checked_u32_index(idx, self.line)?))
    }
    fn expr(&self, idx: u64) -> Result<u32, ExportError> {
        self.ok(idx < self.exprs.len() as u64, E::DanglingIndex)?;
        checked_u32_index(idx, self.line)
    }
    fn o_u64(&self, o: &mut JsonObj, k: &str) -> Result<u64, ExportError> {
        o.u64(k)
            .ok_or_else(|| lmsg(self.line, E::InvalidSchema, format!("field {k:?}")))
    }
    fn o_name(&self, o: &mut JsonObj, k: &str, anon: bool) -> Result<u32, ExportError> {
        self.name(self.o_u64(o, k)?, anon)
    }
    fn o_expr(&self, o: &mut JsonObj, k: &str) -> Result<u32, ExportError> {
        self.expr(self.o_u64(o, k)?)
    }
    fn child_exprs(&self, o: &mut JsonObj, keys: &[&str]) -> Result<([u32; 3], u8), ExportError> {
        let mut ch = [0u32; 3];
        for (slot, k) in ch.iter_mut().zip(keys) {
            *slot = self.o_expr(o, k)?;
        }
        Ok((ch, keys.len() as u8))
    }
    fn o_names(&self, o: &mut JsonObj, k: &str) -> Result<Vec<u32>, ExportError> {
        self.bad(o.arr(k))?
            .into_iter()
            .map(|v| self.name(self.u64v(v)?, false))
            .collect()
    }
    fn cv(&self, o: &mut JsonObj) -> Result<(u32, Vec<NameId>, u32), ExportError> {
        let cid = self.o_name(o, "name", false)?;
        let lps = self.o_names(o, "levelParams")?;
        let ty = self.o_expr(o, "type")?;
        let lps = if self.retain.is_some() {
            lps.into_iter().map(NameId).collect()
        } else {
            Vec::new()
        };
        Ok((cid, lps, ty))
    }
    fn take_idx(
        &self,
        map: BTreeMap<String, JsonValue>,
        key: &str,
        exp: u64,
    ) -> Result<(u64, String, JsonValue), ExportError> {
        let mut rec = JsonObj(map);
        let idx = self.o_u64(&mut rec, key)?;
        self.ok(idx >= exp, E::DuplicateIndex)?;
        self.ok(idx == exp, E::NonSequentialIndex)?;
        self.ok(rec.0.len() == 1, E::InvalidSchema)?;
        let (kind, val) = rec.0.into_iter().next().expect("len == 1");
        Ok((idx, kind, val))
    }

    fn process_line(&mut self, raw: &[u8]) -> Result<(), ExportError> {
        let body = &raw[..raw.len() - 1];
        self.ok(!body.contains(&b'\r'), E::CarriageReturn)?;
        let text = std::str::from_utf8(body).map_err(|_| lerr(self.line, E::InvalidUtf8))?;
        self.ok(!text.bytes().all(|b| b == b' ' || b == b'\t'), E::EmptyLine)?;
        let val = json::parse_json_line(text, MAX_BODY_NESTING_DEPTH).map_err(|e| {
            let k = match e.kind() {
                JsonErrorKind::MalformedJson => E::MalformedJson,
                JsonErrorKind::InvalidEscape => E::InvalidEscape,
                JsonErrorKind::LoneSurrogate => E::LoneSurrogate,
                JsonErrorKind::NestingTooDeep => E::NestingTooDeep,
                JsonErrorKind::TrailingContent => E::TrailingContent,
                JsonErrorKind::DuplicateKey => E::DuplicateKey,
            };
            eerr(k, Some(self.line), e.message())
        })?;
        let JsonValue::Object(map) = val else {
            return Err(lerr(self.line, E::NotAnObject));
        };
        self.ok(!map.contains_key("meta"), E::UnexpectedMeta)?;
        if map.contains_key("in") {
            return self.on_name(map);
        }
        if map.contains_key("il") {
            return self.on_level(map);
        }
        if map.contains_key("ie") {
            return self.on_expr(map);
        }
        if map.len() != 1 {
            let decl = ["axiom", "def", "opaque", "thm", "quot", "inductive"]
                .iter()
                .any(|k| map.contains_key(*k));
            let k = if decl {
                E::InvalidSchema
            } else {
                E::UnknownRecordKind
            };
            return Err(lerr(self.line, k));
        }
        let (key, val) = map.into_iter().next().expect("len == 1");
        match key.as_str() {
            "axiom" | "quot" | "def" | "opaque" | "thm" => self.on_simple_decl(&key, val),
            "inductive" => self.on_inductive(val),
            _ => Err(lmsg(
                self.line,
                E::UnknownRecordKind,
                format!("record {key:?}"),
            )),
        }
    }

    fn on_name(&mut self, map: BTreeMap<String, JsonValue>) -> Result<(), ExportError> {
        let (idx, kind, val) = self.take_idx(map, "in", self.canon.len() as u64)?;
        let (pre, seg) = match kind.as_str() {
            "str" => {
                let mut o = self.obj(val, "pre str")?;
                (
                    self.o_u64(&mut o, "pre")?,
                    NameSeg::Str(self.bad(o.str("str"))?),
                )
            }
            "num" => {
                let mut o = self.obj(val, "pre i")?;
                (
                    self.o_u64(&mut o, "pre")?,
                    NameSeg::Num(self.o_u64(&mut o, "i")?),
                )
            }
            _ => return Err(lerr(self.line, E::InvalidSchema)),
        };
        let cpre = self.name(pre, true)?;
        checked_u32_index(idx, self.line)?;
        let cid = match self.intern.entry((cpre, seg.clone())) {
            Entry::Occupied(e) => *e.get(),
            Entry::Vacant(e) => {
                let fresh = checked_u32_index(self.next_canon_name, self.line)?;
                self.next_canon_name += 1;
                e.insert(fresh);
                if let Some(rb) = self.retain.as_mut() {
                    let node = match &seg {
                        NameSeg::Str(s) => NameNode::Str {
                            parent: NameId(cpre),
                            seg: s.clone(),
                        },
                        NameSeg::Num(n) => NameNode::Num {
                            parent: NameId(cpre),
                            idx: *n,
                        },
                    };
                    rb.names.push(node);
                }
                fresh
            }
        };
        self.canon.push(cid);
        if let NameSeg::Str(ref s) = seg {
            match (cpre, s.as_str()) {
                (0, "Nat") => self.lit_ids[0] = Some(cid),
                (0, "Char") => self.lit_ids[1] = Some(cid),
                (0, "String") => self.lit_ids[2] = Some(cid),
                (p, "ofNat") if self.lit_ids[1] == Some(p) => self.lit_ids[3] = Some(cid),
                (p, "ofList") if self.lit_ids[2] == Some(p) => self.lit_ids[4] = Some(cid),
                _ => {}
            }
        }
        Ok(())
    }

    fn on_level(&mut self, map: BTreeMap<String, JsonValue>) -> Result<(), ExportError> {
        let (idx, kind, val) = self.take_idx(map, "il", self.next_il)?;
        checked_u32_index(idx, self.line)?;
        let node = match kind.as_str() {
            "succ" => LevelNode::Succ(self.level(self.u64v(val)?)?),
            "param" => LevelNode::Param(NameId(self.name(self.u64v(val)?, false)?)),
            "max" | "imax" => match val {
                JsonValue::Array(items) if items.len() == 2 => {
                    let mut it = items.into_iter();
                    let a = self.level(self.u64v(it.next().expect("len 2"))?)?;
                    let b = self.level(self.u64v(it.next().expect("len 2"))?)?;
                    if kind == "max" {
                        LevelNode::Max(a, b)
                    } else {
                        LevelNode::Imax(a, b)
                    }
                }
                _ => return Err(lerr(self.line, E::InvalidSchema)),
            },
            _ => return Err(lerr(self.line, E::InvalidSchema)),
        };
        if let Some(rb) = self.retain.as_mut() {
            rb.levels.push(node);
        }
        self.next_il += 1;
        Ok(())
    }

    fn on_expr(&mut self, map: BTreeMap<String, JsonValue>) -> Result<(), ExportError> {
        self.ok(!map.contains_key("mdata"), E::UnsupportedMData)?;
        let (idx, kind, val) = self.take_idx(map, "ie", self.exprs.len() as u64)?;
        checked_u32_index(idx, self.line)?;
        let mut n = StreamExprNode::default();
        let line = self.line;
        let retained_node: Option<ExprNode> = match kind.as_str() {
            "bvar" => {
                let i = self.u64v(val)?;
                self.retain.as_ref().map(|_| ExprNode::BVar(i))
            }
            "sort" => {
                let lv = self.level(self.u64v(val)?)?;
                self.retain.as_ref().map(|_| ExprNode::Sort(lv))
            }
            "natVal" | "strVal" => {
                let JsonValue::String(s) = val else {
                    return Err(lerr(line, E::InvalidSchema));
                };
                if kind == "natVal" {
                    self.ok(json::is_nat_decimal(&s), E::InvalidSchema)?;
                    n.needs_nat = true;
                    if let Some(rb) = self.retain.as_mut() {
                        let id = checked_u32_index(rb.nat_vals.len() as u64, line)?;
                        rb.nat_vals.push(s);
                        Some(ExprNode::NatVal(LitId(id)))
                    } else {
                        None
                    }
                } else {
                    n.needs_str = true;
                    if let Some(rb) = self.retain.as_mut() {
                        let id = checked_u32_index(rb.str_vals.len() as u64, line)?;
                        rb.str_vals.push(s);
                        Some(ExprNode::StrVal(LitId(id)))
                    } else {
                        None
                    }
                }
            }
            "const" => {
                let mut o = self.obj(val, "name us")?;
                n.const_ref = self.o_name(&mut o, "name", false)?;
                let raw_us = self.bad(o.arr("us"))?;
                let mut us_ids = if self.retain.is_some() {
                    Vec::with_capacity(raw_us.len())
                } else {
                    Vec::new()
                };
                for u in raw_us {
                    let lid = self.level(self.u64v(u)?)?;
                    if self.retain.is_some() {
                        us_ids.push(lid);
                    }
                }
                if let Some(rb) = self.retain.as_mut() {
                    let start = checked_u32_index(rb.const_levels.len() as u64, line)?;
                    let len = checked_u32_index(us_ids.len() as u64, line)?;
                    rb.const_levels.extend(us_ids);
                    Some(ExprNode::Const {
                        name: NameId(n.const_ref),
                        levels: LevelSlice { start, len },
                    })
                } else {
                    None
                }
            }
            "app" => {
                let mut o = self.obj(val, "fn arg")?;
                (n.children, n.child_count) = self.child_exprs(&mut o, &["fn", "arg"])?;
                self.retain.as_ref().map(|_| ExprNode::App {
                    func: ExprId(n.children[0]),
                    arg: ExprId(n.children[1]),
                })
            }
            "lam" | "forallE" | "letE" => {
                let is_let = kind == "letE";
                let keys = if is_let {
                    "name type value body nondep"
                } else {
                    "name type body binderInfo"
                };
                let mut o = self.obj(val, keys)?;
                let bname = NameId(self.o_name(&mut o, "name", true)?);
                if is_let {
                    (n.children, n.child_count) =
                        self.child_exprs(&mut o, &["type", "value", "body"])?;
                    let nondep = self.bad(o.bool("nondep"))?;
                    self.retain.as_ref().map(|_| ExprNode::LetE {
                        name: bname,
                        ty: ExprId(n.children[0]),
                        value: ExprId(n.children[1]),
                        body: ExprId(n.children[2]),
                        nondep,
                    })
                } else {
                    (n.children, n.child_count) = self.child_exprs(&mut o, &["type", "body"])?;
                    let bi = match self.bad(o.str("binderInfo"))?.as_str() {
                        "default" => BinderInfo::Default,
                        "implicit" => BinderInfo::Implicit,
                        "strictImplicit" => BinderInfo::StrictImplicit,
                        "instImplicit" => BinderInfo::InstImplicit,
                        _ => return Err(lerr(line, E::InvalidSchema)),
                    };
                    self.retain.as_ref().map(|_| {
                        if kind == "lam" {
                            ExprNode::Lam {
                                name: bname,
                                ty: ExprId(n.children[0]),
                                body: ExprId(n.children[1]),
                                info: bi,
                            }
                        } else {
                            ExprNode::ForallE {
                                name: bname,
                                ty: ExprId(n.children[0]),
                                body: ExprId(n.children[1]),
                                info: bi,
                            }
                        }
                    })
                }
            }
            "proj" => {
                let mut o = self.obj(val, "typeName idx struct")?;
                n.const_ref = self.o_name(&mut o, "typeName", false)?;
                let proj_idx = self.o_u64(&mut o, "idx")?;
                (n.children, n.child_count) = self.child_exprs(&mut o, &["struct"])?;
                self.retain.as_ref().map(|_| ExprNode::Proj {
                    type_name: NameId(n.const_ref),
                    idx: proj_idx,
                    struct_expr: ExprId(n.children[0]),
                })
            }
            _ => return Err(lerr(line, E::InvalidSchema)),
        };
        if let (Some(rb), Some(node)) = (self.retain.as_mut(), retained_node) {
            rb.exprs.push(node);
        }
        self.exprs.push(n);
        self.verified.push(false);
        Ok(())
    }

    fn settle(&mut self, root: u32) -> Result<(), ExportError> {
        if self.verified[root as usize] {
            return Ok(());
        }
        self.stack.clear();
        self.stack.push(root as usize);
        while let Some(id) = self.stack.pop() {
            if self.verified[id] {
                continue;
            }
            let n = self.exprs[id];
            let cok = n.const_ref == 0 || self.declared.contains(&n.const_ref);
            self.okm(cok, E::UndeclaredConstant, format!("id {}", n.const_ref))?;
            let lok = (!n.needs_nat || self.lit_ok[0])
                && (!n.needs_str || (self.lit_ok[1] && self.lit_ok[2]));
            self.okm(lok, E::UndeclaredConstant, "literal dep undeclared")?;
            self.verified[id] = true;
            for &c in &n.children[..usize::from(n.child_count)] {
                if !self.verified[c as usize] {
                    self.stack.push(c as usize);
                }
            }
        }
        Ok(())
    }

    fn register(&mut self, cid: u32) -> Result<(), ExportError> {
        let fresh = self.declared.insert(cid);
        self.okm(fresh, E::DuplicateDeclaration, format!("id {cid}"))?;
        for (i, s) in [(0, 0), (3, 1), (4, 2)] {
            if self.lit_ids[i] == Some(cid) {
                self.lit_ok[s] = true;
            }
        }
        Ok(())
    }

    fn on_simple_decl(&mut self, kind: &str, val: JsonValue) -> Result<(), ExportError> {
        let keys = match kind {
            "axiom" => "name levelParams type isUnsafe",
            "quot" => "name levelParams type kind",
            "def" => "name levelParams type value hints safety all",
            "opaque" => "name levelParams type value all isUnsafe",
            _ => "name levelParams type value all",
        };
        let mut o = self.obj(val, keys)?;
        let (cid, level_params, ty) = self.cv(&mut o)?;
        let mut val_expr = ty;
        let decl_kind = match kind {
            "axiom" => {
                self.ok(!self.bad(o.bool("isUnsafe"))?, E::UnsafeDeclaration)?;
                self.retain.as_ref().map(|_| DeclKind::Axiom)
            }
            "quot" => {
                let qk = match self.bad(o.str("kind"))?.as_str() {
                    "type" => QuotKind::Type,
                    "ctor" => QuotKind::Ctor,
                    "lift" => QuotKind::Lift,
                    "ind" => QuotKind::Ind,
                    _ => return Err(lerr(self.line, E::InvalidSchema)),
                };
                self.retain.as_ref().map(|_| DeclKind::Quot { kind: qk })
            }
            _ => {
                val_expr = self.o_expr(&mut o, "value")?;
                let raw_all = self.o_names(&mut o, "all")?;
                let all = if self.retain.is_some() {
                    raw_all.into_iter().map(NameId).collect()
                } else {
                    Vec::new()
                };
                if kind == "def" {
                    let hints = match self.bad(o.take("hints"))? {
                        JsonValue::String(s) if s == "opaque" => ReducibilityHints::Opaque,
                        JsonValue::String(s) if s == "abbrev" => ReducibilityHints::Abbrev,
                        v => {
                            let n = self.o_u64(&mut self.obj(v, "regular")?, "regular")?;
                            ReducibilityHints::Regular(self.bad(u32::try_from(n).ok())?)
                        }
                    };
                    match self.bad(o.str("safety"))?.as_str() {
                        "safe" => {}
                        "unsafe" | "partial" => return Err(lerr(self.line, E::UnsafeDeclaration)),
                        _ => return Err(lerr(self.line, E::InvalidSchema)),
                    }
                    self.retain.as_ref().map(|_| DeclKind::Def {
                        value: ExprId(val_expr),
                        hints,
                        all,
                    })
                } else if kind == "opaque" {
                    self.ok(!self.bad(o.bool("isUnsafe"))?, E::UnsafeDeclaration)?;
                    self.retain.as_ref().map(|_| DeclKind::Opaque {
                        value: ExprId(val_expr),
                        all,
                    })
                } else {
                    self.retain.as_ref().map(|_| DeclKind::Thm {
                        value: ExprId(val_expr),
                        all,
                    })
                }
            }
        };
        self.ok(!self.declared.contains(&cid), E::DuplicateDeclaration)?;
        self.settle(ty)?;
        self.settle(val_expr)?;
        self.register(cid)?;
        let line = self.line;
        if let (Some(rb), Some(dk)) = (self.retain.as_mut(), decl_kind) {
            rb.push_decl(
                DeclRecord {
                    name: NameId(cid),
                    level_params,
                    ty: ExprId(ty),
                    kind: dk,
                },
                line,
            )?;
        }
        self.decls += 1;
        Ok(())
    }

    fn on_inductive(&mut self, val: JsonValue) -> Result<(), ExportError> {
        let mut o = self.obj(val, "types ctors recs")?;
        let types = self.bad(o.arr("types"))?;
        let ctors = self.bad(o.arr("ctors"))?;
        let recs = self.bad(o.arr("recs"))?;
        self.ok(!types.is_empty(), E::InvalidSchema)?;
        let retain = self.retain.is_some();
        let line = self.line;
        let block_id = if let Some(rb) = self.retain.as_ref() {
            BlockId(checked_u32_index(rb.inductive_blocks.len() as u64, line)?)
        } else {
            BlockId(0)
        };
        let (mut block, mut crefs, mut erefs, mut rhs_erefs) =
            (Vec::new(), Vec::new(), Vec::new(), Vec::new());
        let mut block_types = Vec::new();
        let mut block_ctors = Vec::new();
        let mut block_recs = Vec::new();
        let mut staged_decls = Vec::new();

        let tk = "name levelParams type numParams numIndices all ctors numNested isRec isReflexive isUnsafe";
        for item in types {
            let mut t = self.obj(item, tk)?;
            let (cid, level_params, ty) = self.cv(&mut t)?;
            let num_params = self.o_u64(&mut t, "numParams")?;
            let num_indices = self.o_u64(&mut t, "numIndices")?;
            let num_nested = self.o_u64(&mut t, "numNested")?;
            self.ok(!self.bad(t.bool("isUnsafe"))?, E::UnsafeDeclaration)?;
            let is_rec = self.bad(t.bool("isRec"))?;
            let is_reflexive = self.bad(t.bool("isReflexive"))?;
            let all = self.o_names(&mut t, "all")?;
            let item_ctors = self.o_names(&mut t, "ctors")?;
            block.push(cid);
            erefs.push(ty);
            crefs.extend_from_slice(&all);
            crefs.extend_from_slice(&item_ctors);
            if retain {
                block_types.push(NameId(cid));
                staged_decls.push(DeclRecord {
                    name: NameId(cid),
                    level_params,
                    ty: ExprId(ty),
                    kind: DeclKind::InductiveType {
                        block: block_id,
                        num_params,
                        num_indices,
                        all: all.into_iter().map(NameId).collect(),
                        ctors: item_ctors.into_iter().map(NameId).collect(),
                        num_nested,
                        is_rec,
                        is_reflexive,
                    },
                });
            }
        }
        let ck = "name levelParams type induct cidx numParams numFields isUnsafe";
        for item in ctors {
            let mut c = self.obj(item, ck)?;
            let (cid, level_params, ty) = self.cv(&mut c)?;
            let cidx = self.o_u64(&mut c, "cidx")?;
            let num_params = self.o_u64(&mut c, "numParams")?;
            let num_fields = self.o_u64(&mut c, "numFields")?;
            self.ok(!self.bad(c.bool("isUnsafe"))?, E::UnsafeDeclaration)?;
            let induct = self.o_name(&mut c, "induct", false)?;
            block.push(cid);
            erefs.push(ty);
            crefs.push(induct);
            if retain {
                block_ctors.push(NameId(cid));
                staged_decls.push(DeclRecord {
                    name: NameId(cid),
                    level_params,
                    ty: ExprId(ty),
                    kind: DeclKind::InductiveCtor {
                        block: block_id,
                        induct: NameId(induct),
                        cidx,
                        num_params,
                        num_fields,
                    },
                });
            }
        }
        let rk =
            "name levelParams type all numParams numIndices numMotives numMinors rules k isUnsafe";
        for item in recs {
            let mut r = self.obj(item, rk)?;
            let (cid, level_params, ty) = self.cv(&mut r)?;
            let num_params = self.o_u64(&mut r, "numParams")?;
            let num_indices = self.o_u64(&mut r, "numIndices")?;
            let num_motives = self.o_u64(&mut r, "numMotives")?;
            let num_minors = self.o_u64(&mut r, "numMinors")?;
            self.ok(!self.bad(r.bool("isUnsafe"))?, E::UnsafeDeclaration)?;
            let k = self.bad(r.bool("k"))?;
            let all = self.o_names(&mut r, "all")?;
            block.push(cid);
            erefs.push(ty);
            crefs.extend_from_slice(&all);
            let mut retained_rules = Vec::new();
            for rule in self.bad(r.arr("rules"))? {
                let mut ru = self.obj(rule, "ctor nfields rhs")?;
                let ctor = self.o_name(&mut ru, "ctor", false)?;
                let nfields = self.o_u64(&mut ru, "nfields")?;
                let rhs = self.o_expr(&mut ru, "rhs")?;
                crefs.push(ctor);
                rhs_erefs.push(rhs);
                if retain {
                    retained_rules.push(RecursorRule {
                        ctor: NameId(ctor),
                        nfields,
                        rhs: ExprId(rhs),
                    });
                }
            }
            if retain {
                block_recs.push(NameId(cid));
                staged_decls.push(DeclRecord {
                    name: NameId(cid),
                    level_params,
                    ty: ExprId(ty),
                    kind: DeclKind::InductiveRec {
                        block: block_id,
                        all: all.into_iter().map(NameId).collect(),
                        num_params,
                        num_indices,
                        num_motives,
                        num_minors,
                        rules: retained_rules,
                        k,
                    },
                });
            }
        }
        block.into_iter().try_for_each(|cid| self.register(cid))?;
        crefs.into_iter().try_for_each(|cid| {
            self.okm(
                self.declared.contains(&cid),
                E::UndeclaredConstant,
                format!("id {cid}"),
            )
        })?;
        erefs
            .into_iter()
            .chain(rhs_erefs)
            .try_for_each(|e| self.settle(e))?;
        if let Some(rb) = self.retain.as_mut() {
            rb.inductive_blocks.push(InductiveBlock {
                types: block_types,
                ctors: block_ctors,
                recs: block_recs,
            });
            for rec in staged_decls {
                rb.push_decl(rec, line)?;
            }
        }
        self.decls += 1;
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    struct ChunkedReader<'a> {
        chunks: &'a [&'a [u8]],
        idx: usize,
        pos: usize,
    }

    impl Read for ChunkedReader<'_> {
        fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
            let a = self.fill_buf()?;
            let n = a.len().min(buf.len());
            buf[..n].copy_from_slice(&a[..n]);
            self.consume(n);
            Ok(n)
        }
    }

    impl BufRead for ChunkedReader<'_> {
        fn fill_buf(&mut self) -> io::Result<&[u8]> {
            while self.idx < self.chunks.len() && self.pos >= self.chunks[self.idx].len() {
                self.idx += 1;
                self.pos = 0;
            }
            if self.idx >= self.chunks.len() {
                return Ok(&[]);
            }
            Ok(&self.chunks[self.idx][self.pos..])
        }
        fn consume(&mut self, amt: usize) {
            self.pos += amt;
        }
    }

    #[test]
    fn expr_node_stays_compact_copy_type() {
        assert!(
            std::mem::size_of::<ExprNode>() <= 24,
            "ExprNode grew to {} bytes",
            std::mem::size_of::<ExprNode>()
        );
        assert!(
            std::mem::size_of::<LevelNode>() <= 12,
            "LevelNode grew to {} bytes",
            std::mem::size_of::<LevelNode>()
        );
    }

    #[test]
    fn checked_u32_index_rejects_overflow_without_truncation() {
        assert_eq!(checked_u32_index(0, 1).unwrap(), 0);
        assert_eq!(checked_u32_index(u64::from(u32::MAX), 1).unwrap(), u32::MAX);

        let over = checked_u32_index(u64::from(u32::MAX) + 1, 7).unwrap_err();
        assert_eq!(over.kind(), ExportErrorKind::InvalidSchema);
        assert_eq!(over.line(), Some(7));
        assert!(over.message().contains("u32::MAX"), "{over}");

        let max_err = checked_u32_index(u64::MAX, 9).unwrap_err();
        assert_eq!(max_err.kind(), ExportErrorKind::InvalidSchema);
        assert_eq!(max_err.line(), Some(9));
    }

    #[test]
    fn magic_guard_reader_detects_olean_magic_across_split_chunks() {
        let mut r = MagicGuardReader::new(ChunkedReader {
            chunks: &[b"ol", b"ean", b"\x00rest"],
            idx: 0,
            pos: 0,
        });
        let mut first = [0u8; 2];
        assert_eq!(r.read(&mut first).unwrap(), 2);
        assert_eq!(&first, b"ol");
        assert!(!r.olean_magic);
        let err = r.fill_buf().unwrap_err();
        assert!(r.olean_magic, "expected olean_magic flag on split header");
        assert!(err.to_string().contains("olean magic"), "{err}");
    }

    #[test]
    fn magic_guard_reader_passes_valid_json_prefix_intact() {
        let payload = b"{\"meta\":{}}\n";
        let chunks = [&payload[..3], &payload[3..]];
        let mut r = MagicGuardReader::new(ChunkedReader {
            chunks: &chunks,
            idx: 0,
            pos: 0,
        });
        let mut out = Vec::new();
        r.read_to_end(&mut out).unwrap();
        assert!(!r.olean_magic);
        assert_eq!(out, payload);
    }

    #[test]
    fn hashmap_bucket_count_matches_hashbrown_growth() {
        for (cap, expected) in [
            (0usize, 0usize),
            (1, 4),
            (3, 4),
            (4, 8),
            (7, 8),
            (8, 16),
            (14, 16),
            (28, 32),
            (29, 64),
        ] {
            assert_eq!(hashmap_bucket_count(cap), expected, "cap={cap}");
        }
    }

    #[test]
    fn magic_guard_reader_edge_cases_and_io_errors() {
        // Byte-by-byte chunking of exact 5-byte "olean" triggers olean_magic on byte 5.
        let mut r_byte = MagicGuardReader::new(ChunkedReader {
            chunks: &[b"o", b"l", b"e", b"a", b"n"],
            idx: 0,
            pos: 0,
        });
        let mut b = [0u8; 1];
        for expected in *b"olea" {
            assert_eq!(r_byte.read(&mut b).unwrap(), 1);
            assert_eq!(b[0], expected);
            assert!(!r_byte.olean_magic);
        }
        assert!(r_byte.fill_buf().is_err());
        assert!(r_byte.olean_magic);

        // 4-byte "olea" followed by EOF passes without setting olean_magic.
        let mut r_short = MagicGuardReader::new(ChunkedReader {
            chunks: &[b"ol", b"ea"],
            idx: 0,
            pos: 0,
        });
        let mut out = Vec::new();
        r_short.read_to_end(&mut out).unwrap();
        assert!(!r_short.olean_magic);
        assert_eq!(out, b"olea");

        // "oleaX" with repeated fill_buf and consume(0) passes intact.
        let mut r_near = MagicGuardReader::new(ChunkedReader {
            chunks: &[b"ole", b"aX"],
            idx: 0,
            pos: 0,
        });
        assert_eq!(r_near.fill_buf().unwrap(), b"ole");
        assert_eq!(r_near.fill_buf().unwrap(), b"ole");
        r_near.consume(0);
        assert!(!r_near.olean_magic);
        let mut out_near = Vec::new();
        r_near.read_to_end(&mut out_near).unwrap();
        assert!(!r_near.olean_magic);
        assert_eq!(out_near, b"oleaX");

        // Underlying I/O error propagates without setting olean_magic.
        struct AlwaysErrBufRead;
        impl Read for AlwaysErrBufRead {
            fn read(&mut self, _: &mut [u8]) -> io::Result<usize> {
                Err(io::Error::other("disk failure"))
            }
        }
        impl BufRead for AlwaysErrBufRead {
            fn fill_buf(&mut self) -> io::Result<&[u8]> {
                Err(io::Error::other("disk failure"))
            }
            fn consume(&mut self, _: usize) {}
        }
        let mut r_err = MagicGuardReader::new(AlwaysErrBufRead);
        assert!(r_err.fill_buf().is_err());
        assert!(!r_err.olean_magic);
    }

    #[test]
    fn from_fs_error_maps_io_and_not_directory_to_io_error() {
        let mk = |kind| FsError {
            kind,
            path: std::path::PathBuf::from("sample"),
            detail: Some("unit".to_owned()),
        };
        assert_eq!(
            ExportLoadError::from(mk(FsErrorKind::IoError)).kind(),
            ExportLoadErrorKind::IoError
        );
        assert_eq!(
            ExportLoadError::from(mk(FsErrorKind::NotDirectory)).kind(),
            ExportLoadErrorKind::IoError
        );
    }

    #[test]
    fn load_export_file_single_pass_rejects_olean_path_and_each_manifest_mismatch() {
        use std::sync::atomic::{AtomicU64, Ordering as AtomicOrdering};
        static SEQ: AtomicU64 = AtomicU64::new(0);
        let dir = std::env::temp_dir().join(format!(
            "krino-export-unit-{}-{}",
            std::process::id(),
            SEQ.fetch_add(1, AtomicOrdering::Relaxed)
        ));
        std::fs::create_dir(&dir).unwrap();
        let sample = format!(
            "{{\"meta\":{{\"exporter\":{{\"name\":\"{}\",\"version\":\"{}\"}},\"format\":{{\"version\":\"{}\"}},\"lean\":{{\"version\":\"{}\",\"githash\":\"{}\"}}}}}}\n\
             {{\"in\":1,\"str\":{{\"pre\":0,\"str\":\"T\"}}}}\n\
             {{\"ie\":0,\"sort\":0}}\n\
             {{\"axiom\":{{\"name\":1,\"levelParams\":[],\"type\":0,\"isUnsafe\":false}}}}\n",
            crate::whitelist::EXPORTER_NAME,
            crate::whitelist::EXPORTER_VERSION,
            crate::whitelist::FORMAT_VERSION,
            crate::whitelist::LEAN_VERSION,
            crate::whitelist::LEAN_GITHASH,
        );
        let valid_path = dir.join("proof.ndjson");
        std::fs::write(&valid_path, sample.as_bytes()).unwrap();
        let expected_hdr = ExportHeader::expected();
        let good_entry = ExportFileEntry {
            file: "proof.ndjson".to_owned(),
            bytes: sample.len() as u64,
            lines: 4,
            sha256: crate::sha256::sha256(sample.as_bytes()),
        };

        // 1. Forbidden .olean path rejected BEFORE opening (non-existent path must return
        //    OleanPathRejected rather than NotFound).
        let missing_olean = dir.join("missing.olean");
        let err = load_export_file_single_pass(
            &missing_olean,
            &good_entry,
            &expected_hdr,
            &["T"],
            ExportLimits::default(),
        )
        .unwrap_err();
        assert_eq!(err.kind(), ExportLoadErrorKind::OleanPathRejected);

        // 2. Matching entry succeeds.
        let ok = load_export_file_single_pass(
            &valid_path,
            &good_entry,
            &expected_hdr,
            &["T"],
            ExportLimits::default(),
        )
        .unwrap();
        assert_eq!(ok.summary().bytes, good_entry.bytes);

        // 3. Each individual metadata mismatch clause fails DigestMismatch.
        let mut bad_hdr = expected_hdr.clone();
        bad_hdr.lean_version = "0.0.0".to_owned();
        assert_eq!(
            load_export_file_single_pass(
                &valid_path,
                &good_entry,
                &bad_hdr,
                &["T"],
                ExportLimits::default(),
            )
            .unwrap_err()
            .kind(),
            ExportLoadErrorKind::DigestMismatch
        );

        let mut bad_bytes = good_entry.clone();
        bad_bytes.bytes += 1;
        assert_eq!(
            load_export_file_single_pass(
                &valid_path,
                &bad_bytes,
                &expected_hdr,
                &["T"],
                ExportLimits::default(),
            )
            .unwrap_err()
            .kind(),
            ExportLoadErrorKind::DigestMismatch
        );

        // Manifest byte cap shorter than a valid file rejects early with DigestMismatch
        // when caller limit >= manifest bytes, and with TotalSizeExceeded when caller limit < manifest bytes.
        let mut shorter_manifest = good_entry.clone();
        shorter_manifest.bytes = sample.len() as u64 - 1;
        assert_eq!(
            load_export_file_single_pass(
                &valid_path,
                &shorter_manifest,
                &expected_hdr,
                &["T"],
                ExportLimits::default(),
            )
            .unwrap_err()
            .kind(),
            ExportLoadErrorKind::DigestMismatch
        );
        // Manifest byte cap stops reading BEFORE trailing garbage bytes past manifest length,
        // reporting DigestMismatch (without the cap, parsing line 5 would report MalformedJson).
        let trailing_garbage_path = dir.join("proof-trailing-garbage.ndjson");
        let mut extended = sample.clone();
        extended.push_str("NOT_VALID_JSON\n");
        std::fs::write(&trailing_garbage_path, extended.as_bytes()).unwrap();
        assert_eq!(
            load_export_file_single_pass(
                &trailing_garbage_path,
                &good_entry,
                &expected_hdr,
                &["T"],
                ExportLimits::default(),
            )
            .unwrap_err()
            .kind(),
            ExportLoadErrorKind::DigestMismatch
        );

        // Exact-equality caller cap (`max_total_bytes == manifest bytes`): valid file succeeds
        // and trailing-garbage file still hits the manifest cap and reports DigestMismatch.
        let exact_cap = ExportLimits {
            max_line_bytes: 4096,
            max_total_bytes: good_entry.bytes,
        };
        let exact_ok = load_export_file_single_pass(
            &valid_path,
            &good_entry,
            &expected_hdr,
            &["T"],
            exact_cap,
        )
        .expect("valid export at exact manifest byte cap must succeed");
        assert_eq!(exact_ok.summary().bytes, good_entry.bytes);
        assert_eq!(
            load_export_file_single_pass(
                &trailing_garbage_path,
                &good_entry,
                &expected_hdr,
                &["T"],
                exact_cap,
            )
            .unwrap_err()
            .kind(),
            ExportLoadErrorKind::DigestMismatch
        );

        assert_eq!(
            load_export_file_single_pass(
                &valid_path,
                &good_entry,
                &expected_hdr,
                &["T"],
                ExportLimits {
                    max_line_bytes: 4096,
                    max_total_bytes: good_entry.bytes - 1,
                },
            )
            .unwrap_err()
            .kind(),
            ExportLoadErrorKind::ExportValidation(ExportErrorKind::TotalSizeExceeded)
        );

        let mut bad_lines = good_entry.clone();
        bad_lines.lines += 1;
        assert_eq!(
            load_export_file_single_pass(
                &valid_path,
                &bad_lines,
                &expected_hdr,
                &["T"],
                ExportLimits::default(),
            )
            .unwrap_err()
            .kind(),
            ExportLoadErrorKind::DigestMismatch
        );

        let mut bad_sha = good_entry.clone();
        bad_sha.sha256 = crate::sha256::sha256(b"different");
        assert_eq!(
            load_export_file_single_pass(
                &valid_path,
                &bad_sha,
                &expected_hdr,
                &["T"],
                ExportLimits::default(),
            )
            .unwrap_err()
            .kind(),
            ExportLoadErrorKind::DigestMismatch
        );

        // 4. Unreadable file triggers IoError when running non-root.
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            let no_perm = dir.join("unreadable.ndjson");
            std::fs::write(&no_perm, sample.as_bytes()).unwrap();
            std::fs::set_permissions(&no_perm, std::fs::Permissions::from_mode(0o000)).unwrap();
            if std::fs::File::open(&no_perm).is_err() {
                assert_eq!(
                    load_export_file_single_pass(
                        &no_perm,
                        &good_entry,
                        &expected_hdr,
                        &["T"],
                        ExportLimits::default(),
                    )
                    .unwrap_err()
                    .kind(),
                    ExportLoadErrorKind::IoError
                );
            }
            let _ = std::fs::set_permissions(&no_perm, std::fs::Permissions::from_mode(0o600));
        }

        let _ = std::fs::remove_dir_all(&dir);
    }
}
