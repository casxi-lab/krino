//! Fixed-seed, zero-dependency A1 property tests for `krino-source` position
//! conversions, virtual-module segment tables, and LF-only source ingestion.
//!
//! The independent reference oracle below is implemented exclusively with
//! `std::str::char_indices` and `char::encode_utf16`, sharing no helper logic
//! with `krino-source`.

#![forbid(unsafe_code)]

use krino_source::{
    ByteRange, LeanJsonPosition, LeanJsonRange, LenientAdjustment, LspPosition, LspRange,
    MAX_LINE_BYTES, MAX_UNIT_BYTES, ModuleSegment, NormalizedSource, PositionError, SegmentTable,
    SourceIndex, SourceTextError, SourceTextLimits, UnitByteOffset, UnitByteRange, UnitId,
    VirtualModuleIndex, VirtualRangeMapping,
};

const SEED_LSP: u64 = 0x4b52_494e_4f5f_0101;
const SEED_JSON: u64 = 0x4b52_494e_4f5f_0202;
const SEED_STRICT_LENIENT: u64 = 0x4b52_494e_4f5f_0303;
const SEED_SEGMENTS: u64 = 0x4b52_494e_4f5f_0404;

const CORPUS_ITERATIONS: usize = 600;
const SEGMENT_ITERATIONS: usize = 400;

/// Deterministic SplitMix64 PRNG (zero external dependencies).
struct Rng(u64);

impl Rng {
    const fn new(seed: u64) -> Self {
        Self(seed)
    }

    fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    fn gen_range(&mut self, upper: usize) -> usize {
        if upper == 0 {
            return 0;
        }
        (self.next_u64() as usize) % upper
    }

    fn coin(&mut self) -> bool {
        (self.next_u64() & 1) == 1
    }
}

/// Token alphabet covering ASCII, 2-byte, 3-byte, 4-byte astral/surrogate-pair
/// scalars, combining sequences, and punctuation.
const ATOMS: &[&str] = &[
    "a",
    "Z",
    " ",
    "\t",
    ":=",
    "\u{00e9}",          // 2-byte UTF-8, 1 UTF-16
    "\u{03b1}",          // α (2-byte UTF-8, 1 UTF-16)
    "\u{2115}",          // ℕ (3-byte UTF-8, 1 UTF-16)
    "\u{22a2}",          // ⊢ (3-byte UTF-8, 1 UTF-16)
    "\u{1d53d}",         // 𝔽 (4-byte UTF-8, 2 UTF-16 surrogate pair)
    "\u{1d56b}",         // 𝕫 (4-byte UTF-8, 2 UTF-16 surrogate pair)
    "\u{1f9ee}",         // 🧮 (4-byte UTF-8, 2 UTF-16 surrogate pair)
    "a\u{0301}",         // combining acute accent (2 scalars, 2 UTF-16)
    "e\u{0301}\u{0327}", // stacked combining marks (3 scalars, 3 UTF-16)
    "\u{1d53d}\u{0301}", // astral base + combining mark (2 scalars, 3 UTF-16)
];

fn generate_document(rng: &mut Rng, allow_crlf: bool) -> String {
    let line_count = rng.gen_range(8);
    let mut doc = String::new();
    for line_idx in 0..line_count {
        let atom_count = rng.gen_range(10);
        for _ in 0..atom_count {
            let atom = ATOMS[rng.gen_range(ATOMS.len())];
            doc.push_str(atom);
        }
        let is_last = line_idx + 1 == line_count;
        if !is_last || rng.coin() {
            if allow_crlf && rng.coin() {
                doc.push_str("\r\n");
            } else {
                doc.push('\n');
            }
        }
    }
    doc
}

// ---------------------------------------------------------------------------
// Independent stdlib-only reference oracle (char_indices + encode_utf16)
// ---------------------------------------------------------------------------

struct OracleLine<'a> {
    start: usize,
    content: &'a str,
    content_end: usize,
}

fn oracle_split_lines(text: &str) -> Vec<OracleLine<'_>> {
    let mut lines = Vec::new();
    let mut start = 0usize;
    for (byte_idx, ch) in text.char_indices() {
        if ch == '\n' {
            let content_end = if byte_idx > start && text.as_bytes()[byte_idx - 1] == b'\r' {
                byte_idx - 1
            } else {
                byte_idx
            };
            lines.push(OracleLine {
                start,
                content: &text[start..content_end],
                content_end,
            });
            start = byte_idx + 1;
        }
    }
    lines.push(OracleLine {
        start,
        content: &text[start..],
        content_end: text.len(),
    });
    lines
}

fn oracle_utf16_len(s: &str) -> u32 {
    let mut buf = [0u16; 2];
    let mut units = 0u32;
    for ch in s.chars() {
        units += ch.encode_utf16(&mut buf).len() as u32;
    }
    units
}

fn oracle_offset_to_lsp(text: &str, offset: usize) -> Option<LspPosition> {
    if offset > text.len() || !text.is_char_boundary(offset) {
        return None;
    }
    let lines = oracle_split_lines(text);
    for (line_idx, line) in lines.iter().enumerate() {
        if offset >= line.start && offset <= line.content_end {
            let col = oracle_utf16_len(&text[line.start..offset]);
            return Some(LspPosition::new(line_idx as u32, col));
        }
    }
    None
}

fn oracle_lsp_to_offset(text: &str, pos: LspPosition) -> Option<usize> {
    let lines = oracle_split_lines(text);
    let line = lines.get(pos.line as usize)?;
    let mut buf = [0u16; 2];
    let mut u16_col = 0u32;
    for (rel_byte, ch) in line.content.char_indices() {
        if u16_col == pos.character {
            return Some(line.start + rel_byte);
        }
        let step = ch.encode_utf16(&mut buf).len() as u32;
        if pos.character < u16_col + step {
            // Mid-surrogate-pair.
            return None;
        }
        u16_col += step;
    }
    if pos.character == u16_col {
        Some(line.content_end)
    } else {
        None
    }
}

fn oracle_offset_to_lean_json(text: &str, offset: usize) -> Option<LeanJsonPosition> {
    if offset > text.len() || !text.is_char_boundary(offset) {
        return None;
    }
    let lines = oracle_split_lines(text);
    for (line_idx, line) in lines.iter().enumerate() {
        if offset >= line.start && offset <= line.content_end {
            let col = text[line.start..offset].chars().count() as u32;
            return Some(LeanJsonPosition::new((line_idx as u32) + 1, col));
        }
    }
    None
}

fn oracle_lean_json_to_offset(text: &str, pos: LeanJsonPosition) -> Option<usize> {
    if pos.line == 0 {
        return None;
    }
    let lines = oracle_split_lines(text);
    let line = lines.get((pos.line - 1) as usize)?;
    let mut cp_col = 0u32;
    for (idx, (rel_byte, _)) in line.content.char_indices().enumerate() {
        if idx == pos.column as usize {
            return Some(line.start + rel_byte);
        }
        cp_col = (idx as u32) + 1;
    }
    if pos.column == cp_col {
        Some(line.content_end)
    } else {
        None
    }
}

// ---------------------------------------------------------------------------
// A1 Property Tests (cited by 0.1 stage gate)
// ---------------------------------------------------------------------------

#[test]
fn prop_utf8_lsp_utf16_roundtrip_and_oracle_agreement() {
    let mut rng = Rng::new(SEED_LSP);
    let fixed_cases = [
        "",
        "\n",
        "\r\n",
        "\n\n",
        "\r\n\n\r\n",
        "\u{1d53d}",
        "def \u{1d53d} := \u{2115}\r\n-- a\u{0301}\n",
        "no_trailing_newline_\u{1d53d}_a\u{0301}",
    ];
    let mut docs: Vec<String> = fixed_cases.iter().map(|s| (*s).to_owned()).collect();
    for _ in 0..CORPUS_ITERATIONS {
        docs.push(generate_document(&mut rng, true));
    }

    for doc in &docs {
        let index = SourceIndex::new(doc.as_str()).expect("valid utf8");
        let lines = oracle_split_lines(doc);
        assert_eq!(index.line_count() as usize, lines.len());

        let mut valid_offsets = Vec::new();
        for offset in 0..=doc.len() {
            match oracle_offset_to_lsp(doc, offset) {
                Some(expected_pos) => {
                    let actual = index
                        .utf8_offset_to_lsp_strict(offset)
                        .expect("strict utf8->lsp must succeed for valid offset");
                    assert_eq!(actual, expected_pos, "doc={doc:?} offset={offset}");
                    let back = index
                        .lsp_to_utf8_offset_strict(actual)
                        .expect("strict lsp->utf8 roundtrip");
                    assert_eq!(back, offset, "doc={doc:?} pos={actual:?}");
                    assert_eq!(oracle_lsp_to_offset(doc, actual), Some(offset));
                    let lenient = index.lsp_to_utf8_offset_lenient(actual);
                    assert_eq!(lenient.value, offset);
                    assert!(lenient.is_exact());
                    valid_offsets.push(offset);
                }
                None => {
                    let err = index.utf8_offset_to_lsp_strict(offset).unwrap_err();
                    if !doc.is_char_boundary(offset) {
                        assert_eq!(err, PositionError::NotOnCharBoundary { offset });
                    } else {
                        assert_eq!(err, PositionError::OffsetInsideCrlf { offset });
                    }
                }
            }
        }

        // Check range roundtrips across sampled pairs.
        for _ in 0..16 {
            let a = valid_offsets[rng.gen_range(valid_offsets.len())];
            let b = valid_offsets[rng.gen_range(valid_offsets.len())];
            let (start, end) = if a <= b { (a, b) } else { (b, a) };
            let range = ByteRange::new(start, end).expect("start <= end");
            let lsp_range = index
                .utf8_range_to_lsp_strict(range)
                .expect("utf8->lsp range");
            let back = index
                .lsp_range_to_utf8_strict(lsp_range)
                .expect("lsp->utf8 range");
            assert_eq!(back, range);
            assert_eq!(back.slice(doc).expect("slice"), &doc[start..end]);
        }
    }
}

#[test]
fn prop_utf8_lean_json_codepoint_roundtrip_and_oracle_agreement() {
    let mut rng = Rng::new(SEED_JSON);
    let fixed_cases = [
        "",
        "\n",
        "\r\n",
        "def \u{1d53d} := \u{2115}\nlet x := \"a\u{0301}\"\r\n\u{1f9ee}",
    ];
    let mut docs: Vec<String> = fixed_cases.iter().map(|s| (*s).to_owned()).collect();
    for _ in 0..CORPUS_ITERATIONS {
        docs.push(generate_document(&mut rng, true));
    }

    for doc in &docs {
        let index = SourceIndex::new(doc.as_str()).expect("valid utf8");
        let mut valid_offsets = Vec::new();
        for offset in 0..=doc.len() {
            match oracle_offset_to_lean_json(doc, offset) {
                Some(expected_pos) => {
                    let actual = index
                        .utf8_offset_to_lean_json_strict(offset)
                        .expect("strict utf8->json");
                    assert_eq!(actual, expected_pos, "doc={doc:?} offset={offset}");
                    let back = index
                        .lean_json_to_utf8_offset_strict(actual)
                        .expect("strict json->utf8 roundtrip");
                    assert_eq!(back, offset, "doc={doc:?} pos={actual:?}");
                    assert_eq!(oracle_lean_json_to_offset(doc, actual), Some(offset));
                    let lenient = index.lean_json_to_utf8_offset_lenient(actual);
                    assert_eq!(lenient.value, offset);
                    assert!(lenient.is_exact());
                    valid_offsets.push(offset);
                }
                None => {
                    assert!(index.utf8_offset_to_lean_json_strict(offset).is_err());
                }
            }
        }

        // Strict rejects line 0; lenient clamps line 0 to line 1.
        assert_eq!(
            index.lean_json_to_utf8_offset_strict(LeanJsonPosition::new(0, 0)),
            Err(PositionError::LeanJsonLineZero)
        );
        let zero_lenient = index.lean_json_to_utf8_offset_lenient(LeanJsonPosition::new(0, 0));
        assert_eq!(zero_lenient.value, 0);
        assert!(
            zero_lenient
                .adjustments
                .contains(&LenientAdjustment::JsonLineZeroClamped)
        );

        for _ in 0..16 {
            let a = valid_offsets[rng.gen_range(valid_offsets.len())];
            let b = valid_offsets[rng.gen_range(valid_offsets.len())];
            let (start, end) = if a <= b { (a, b) } else { (b, a) };
            let range = ByteRange::new(start, end).expect("start <= end");
            let jrange = index
                .utf8_range_to_lean_json_strict(range)
                .expect("utf8->json range");
            let back = index
                .lean_json_range_to_utf8_strict(jrange)
                .expect("json->utf8 range");
            assert_eq!(back, range);
        }
    }
}

#[test]
fn prop_strict_rejects_invalid_boundaries_and_surrogate_middles() {
    let mut rng = Rng::new(SEED_STRICT_LENIENT);

    // Invalid UTF-8 rejected.
    assert_eq!(
        SourceIndex::from_utf8(&[0x61, 0xff, 0x62]),
        Err(PositionError::InvalidUtf8 { valid_up_to: 1 })
    );

    for _ in 0..CORPUS_ITERATIONS {
        let doc = generate_document(&mut rng, true);
        let index = SourceIndex::new(doc.as_str()).expect("valid utf8");
        let lines = oracle_split_lines(&doc);

        // Out-of-bounds byte offset.
        assert_eq!(
            index.utf8_offset_to_lsp_strict(doc.len() + 1),
            Err(PositionError::ByteOffsetOutOfBounds {
                offset: doc.len() + 1,
                len: doc.len(),
            })
        );

        // Out-of-bounds LSP line.
        let oob_line = lines.len() as u32;
        assert_eq!(
            index.lsp_to_utf8_offset_strict(LspPosition::new(oob_line, 0)),
            Err(PositionError::LspLineOutOfBounds {
                line: oob_line,
                max_line: oob_line - 1,
            })
        );

        // Out-of-bounds Lean --json line.
        let oob_jline = (lines.len() as u32) + 1;
        assert_eq!(
            index.lean_json_to_utf8_offset_strict(LeanJsonPosition::new(oob_jline, 0)),
            Err(PositionError::LeanJsonLineOutOfBounds {
                line: oob_jline,
                line_count: lines.len() as u32,
            })
        );

        // Every mid-surrogate-pair UTF-16 column is rejected in Strict and
        // advances to after the astral scalar in Lenient (matching Lean v4.37.1).
        for (line_idx, line) in lines.iter().enumerate() {
            let mut u16_col = 0u32;
            for (rel_byte, ch) in line.content.char_indices() {
                if ch.len_utf16() == 2 {
                    let mid = LspPosition::new(line_idx as u32, u16_col + 1);
                    assert_eq!(
                        index.lsp_to_utf8_offset_strict(mid),
                        Err(PositionError::MidSurrogatePair {
                            line: line_idx as u32,
                            character: u16_col + 1,
                        })
                    );
                    let lenient = index.lsp_to_utf8_offset_lenient(mid);
                    assert_eq!(lenient.value, line.start + rel_byte + ch.len_utf8());
                    assert_eq!(
                        lenient.adjustments,
                        vec![LenientAdjustment::MidSurrogatePairAdjusted {
                            line: line_idx as u32,
                            requested_character: u16_col + 1,
                            adjusted_character: u16_col + 2,
                        }]
                    );
                }
                u16_col += ch.len_utf16() as u32;
            }
        }
    }
}

#[test]
fn prop_lenient_clamps_oob_to_line_end_never_crosses_lf() {
    // Dedicated regression for the measured Lean v4.37.1 divergence:
    // On "def a := 1\ntheorem t : True := by\n  trivial\n", Lean walks LSP (0, 36)
    // across '\n' into line 2 col 2. krino's Lenient mode MUST clamp to line 0 end (byte 10).
    let regression_doc = "def a := 1\ntheorem t : True := by\n  trivial\n";
    let reg_idx = SourceIndex::new(regression_doc).expect("valid utf8");
    let reg_res = reg_idx.lsp_to_utf8_offset_lenient(LspPosition::new(0, 36));
    assert_eq!(reg_res.value, 10);
    assert_eq!(
        reg_res.adjustments,
        vec![LenientAdjustment::ColumnClampedToLineEnd {
            line: 0,
            requested_column: 36,
            line_length: 10,
        }]
    );

    // Out-of-bounds line clamps to EOF with LineClampedToEof.
    let oob_line_res = reg_idx.lsp_to_utf8_offset_lenient(LspPosition::new(99, 5));
    assert_eq!(oob_line_res.value, regression_doc.len());
    assert_eq!(
        oob_line_res.adjustments,
        vec![LenientAdjustment::LineClampedToEof {
            requested_line: 99,
            max_line: 3,
        }]
    );

    // Reversed range rejected in Strict, swapped with flag in Lenient.
    let rev_lsp = LspRange::new(LspPosition::new(1, 5), LspPosition::new(0, 3));
    assert!(matches!(
        reg_idx.lsp_range_to_utf8_strict(rev_lsp),
        Err(PositionError::ReversedRange { .. })
    ));
    let rev_lenient = reg_idx.lsp_range_to_utf8_lenient(rev_lsp);
    assert_eq!(rev_lenient.value, ByteRange::new(3, 16).unwrap());
    assert!(
        rev_lenient
            .adjustments
            .contains(&LenientAdjustment::ReversedRangeSwapped { start: 16, end: 3 })
    );

    let mut rng = Rng::new(SEED_STRICT_LENIENT ^ 0x55aa);
    for _ in 0..CORPUS_ITERATIONS {
        let doc = generate_document(&mut rng, true);
        let index = SourceIndex::new(doc.as_str()).expect("valid utf8");
        let lines = oracle_split_lines(&doc);
        for (line_idx, line) in lines.iter().enumerate() {
            let line_u16 = oracle_utf16_len(line.content);
            let line_cp = line.content.chars().count() as u32;
            for extra in [1u32, 5, 50, 500] {
                let lsp_oob = LspPosition::new(line_idx as u32, line_u16 + extra);
                assert_eq!(
                    index.lsp_to_utf8_offset_strict(lsp_oob),
                    Err(PositionError::LspColumnOutOfBounds {
                        line: line_idx as u32,
                        character: line_u16 + extra,
                        line_utf16_len: line_u16,
                    })
                );
                let res = index.lsp_to_utf8_offset_lenient(lsp_oob);
                assert_eq!(
                    res.value, line.content_end,
                    "lenient LSP column must clamp to line {line_idx} content_end, never cross LF"
                );
                assert_eq!(
                    res.adjustments,
                    vec![LenientAdjustment::ColumnClampedToLineEnd {
                        line: line_idx as u32,
                        requested_column: line_u16 + extra,
                        line_length: line_u16,
                    }]
                );

                let json_oob = LeanJsonPosition::new((line_idx as u32) + 1, line_cp + extra);
                assert_eq!(
                    index.lean_json_to_utf8_offset_strict(json_oob),
                    Err(PositionError::LeanJsonColumnOutOfBounds {
                        line: (line_idx as u32) + 1,
                        column: line_cp + extra,
                        line_codepoint_len: line_cp,
                    })
                );
                let jres = index.lean_json_to_utf8_offset_lenient(json_oob);
                assert_eq!(jres.value, line.content_end);
                assert_eq!(
                    jres.adjustments,
                    vec![LenientAdjustment::ColumnClampedToLineEnd {
                        line: (line_idx as u32) + 1,
                        requested_column: line_cp + extra,
                        line_length: line_cp,
                    }]
                );
            }
        }
    }
}

#[test]
fn prop_lenient_utf8_offset_and_range_conversions_and_adjustments() {
    let mut rng = Rng::new(SEED_STRICT_LENIENT ^ 0xa55a);
    let fixed_cases = [
        "",
        "\r\n",
        "a\r\n\u{1d53d}b\r\n",
        "def \u{1d53d} := \"a\u{0301}\"\r\n\u{2115}",
    ];
    let mut docs: Vec<String> = fixed_cases.iter().map(|s| (*s).to_owned()).collect();
    for _ in 0..CORPUS_ITERATIONS {
        docs.push(generate_document(&mut rng, true));
    }

    let oracle_lenient_offset = |doc: &str, offset: usize| -> (usize, Vec<LenientAdjustment>) {
        let mut adj = Vec::new();
        let mut eff = offset;
        if eff > doc.len() {
            adj.push(LenientAdjustment::ByteOffsetClampedToEof {
                requested: offset,
                len: doc.len(),
            });
            eff = doc.len();
        }
        if !doc.is_char_boundary(eff) {
            let requested = eff;
            while eff > 0 && !doc.is_char_boundary(eff) {
                eff -= 1;
            }
            adj.push(LenientAdjustment::NonCharBoundaryFloored {
                requested,
                floored: eff,
            });
        }
        let lines = oracle_split_lines(doc);
        // Check if `eff` sits on the `\n` of a `\r\n` terminator (i.e. not inside any line's [start, content_end]).
        if !lines.iter().any(|l| eff >= l.start && eff <= l.content_end) {
            let clamped = lines
                .iter()
                .rev()
                .find(|l| l.content_end < eff)
                .map(|l| l.content_end)
                .unwrap_or(0);
            adj.push(LenientAdjustment::OffsetInsideCrlfClamped {
                requested: eff,
                clamped,
            });
            eff = clamped;
        }
        (eff, adj)
    };

    let mut seen_eof = 0usize;
    let mut seen_non_char = 0usize;
    let mut seen_crlf = 0usize;

    for doc in &docs {
        let index = SourceIndex::new(doc.as_str()).expect("valid utf8");
        for offset in 0..=(doc.len() + 3) {
            let (exp_eff, exp_adj) = oracle_lenient_offset(doc, offset);
            for a in &exp_adj {
                match a {
                    LenientAdjustment::ByteOffsetClampedToEof { .. } => seen_eof += 1,
                    LenientAdjustment::NonCharBoundaryFloored { .. } => seen_non_char += 1,
                    LenientAdjustment::OffsetInsideCrlfClamped { .. } => seen_crlf += 1,
                    _ => {}
                }
            }
            let exp_lsp = oracle_offset_to_lsp(doc, exp_eff).expect("valid eff lsp");
            let exp_json = oracle_offset_to_lean_json(doc, exp_eff).expect("valid eff json");

            let got_lsp = index.utf8_offset_to_lsp_lenient(offset);
            assert_eq!(got_lsp.value, exp_lsp, "doc={doc:?} offset={offset}");
            assert_eq!(got_lsp.adjustments, exp_adj, "doc={doc:?} offset={offset}");

            let got_json = index.utf8_offset_to_lean_json_lenient(offset);
            assert_eq!(got_json.value, exp_json, "doc={doc:?} offset={offset}");
            assert_eq!(got_json.adjustments, exp_adj, "doc={doc:?} offset={offset}");
        }

        // Range lenient conversions: utf8 -> LSP and utf8 -> Lean --json.
        for _ in 0..12 {
            let a = rng.gen_range(doc.len() + 4);
            let b = rng.gen_range(doc.len() + 4);
            let (start, end) = if a <= b { (a, b) } else { (b, a) };
            let range = ByteRange::new(start, end).unwrap();

            let (s_eff, mut exp_adj) = oracle_lenient_offset(doc, start);
            let (e_eff, e_adj) = oracle_lenient_offset(doc, end);
            exp_adj.extend(e_adj);

            let exp_lsp_range = LspRange::new(
                oracle_offset_to_lsp(doc, s_eff).unwrap(),
                oracle_offset_to_lsp(doc, e_eff).unwrap(),
            );
            let got_lsp_range = index.utf8_range_to_lsp_lenient(range);
            assert_eq!(got_lsp_range.value, exp_lsp_range);
            assert_eq!(got_lsp_range.adjustments, exp_adj);

            let exp_json_range = LeanJsonRange::new(
                oracle_offset_to_lean_json(doc, s_eff).unwrap(),
                oracle_offset_to_lean_json(doc, e_eff).unwrap(),
            );
            let got_json_range = index.utf8_range_to_lean_json_lenient(range);
            assert_eq!(got_json_range.value, exp_json_range);
            assert_eq!(got_json_range.adjustments, exp_adj);
        }
    }

    assert!(seen_eof > 0, "must exercise ByteOffsetClampedToEof");
    assert!(seen_non_char > 0, "must exercise NonCharBoundaryFloored");
    assert!(seen_crlf > 0, "must exercise OffsetInsideCrlfClamped");

    // Exercise `lean_json_range_to_utf8_lenient`, `lsp_range_to_mapping_lenient`,
    // and `lean_json_range_to_mapping_lenient` on reversed, line-0, OOB-col, and OOB-line inputs.
    let hdr = "import Init\n";
    let sent = "section _krino_hdr\nend _krino_hdr\n";
    let u1_txt = "def \u{1d53d} := 1\n";
    let vsrc = format!("{hdr}{sent}{u1_txt}");
    let u1_start = hdr.len() + sent.len();
    let u1 = UnitId::new("u1").unwrap();
    let vmod = VirtualModuleIndex::new(
        SourceIndex::new(vsrc.as_str()).unwrap(),
        SegmentTable::new(
            vsrc.len(),
            vec![
                ModuleSegment::header(ByteRange::new(0, hdr.len()).unwrap()),
                ModuleSegment::synthetic(ByteRange::new(hdr.len(), u1_start).unwrap()),
                ModuleSegment::unit(ByteRange::new(u1_start, vsrc.len()).unwrap(), u1.clone(), 0),
            ],
        )
        .unwrap(),
    )
    .unwrap();

    // Reversed Lean --json range with line 0 and OOB column clamps & swaps cleanly.
    let j_rev = LeanJsonRange::new(LeanJsonPosition::new(4, 99), LeanJsonPosition::new(0, 0));
    let j_utf8 = vmod.source().lean_json_range_to_utf8_lenient(j_rev);
    let expected_line4_end = u1_start + u1_txt.len() - 1;
    assert_eq!(j_utf8.value, ByteRange::new(0, expected_line4_end).unwrap());
    assert!(
        j_utf8
            .adjustments
            .contains(&LenientAdjustment::JsonLineZeroClamped)
    );
    assert!(
        j_utf8
            .adjustments
            .iter()
            .any(|a| matches!(a, LenientAdjustment::ColumnClampedToLineEnd { line: 4, .. }))
    );
    assert!(
        j_utf8
            .adjustments
            .iter()
            .any(|a| matches!(a, LenientAdjustment::ReversedRangeSwapped { .. }))
    );

    // Lenient LSP range inside unit 1 (line 3, mid-surrogate col 5 -> col 6, OOB col 99 -> line end).
    let lsp_lenient = vmod.lsp_range_to_mapping_lenient(LspRange::new(
        LspPosition::new(3, 5),
        LspPosition::new(3, 99),
    ));
    assert_eq!(
        lsp_lenient.value,
        VirtualRangeMapping::SingleUnit(UnitByteRange::new(
            u1.clone(),
            ByteRange::new(8, u1_txt.len() - 1).unwrap()
        ))
    );
    assert_eq!(
        lsp_lenient.adjustments,
        vec![
            LenientAdjustment::MidSurrogatePairAdjusted {
                line: 3,
                requested_character: 5,
                adjusted_character: 6,
            },
            LenientAdjustment::ColumnClampedToLineEnd {
                line: 3,
                requested_column: 99,
                line_length: 11,
            },
        ]
    );

    // Lenient Lean --json range mapping into unit 1 with OOB line clamping to EOF.
    let json_lenient = vmod.lean_json_range_to_mapping_lenient(LeanJsonRange::new(
        LeanJsonPosition::new(4, 4),
        LeanJsonPosition::new(99, 0),
    ));
    assert_eq!(
        json_lenient.value,
        VirtualRangeMapping::SingleUnit(UnitByteRange::new(
            u1,
            ByteRange::new(4, u1_txt.len()).unwrap()
        ))
    );
    assert_eq!(
        json_lenient.adjustments,
        vec![LenientAdjustment::LineClampedToEof {
            requested_line: 99,
            max_line: 5,
        }]
    );
}

#[test]
fn prop_virtual_module_segment_table_bidirectional_roundtrip() {
    let mut rng = Rng::new(SEED_SEGMENTS);

    for iter in 0..SEGMENT_ITERATIONS {
        let mut virtual_src = String::new();
        let mut segments = Vec::new();
        let mut units: Vec<(UnitId, String, usize)> = Vec::new();

        // Optional header.
        if rng.coin() {
            let hdr = "import Init\n";
            let start = virtual_src.len();
            virtual_src.push_str(hdr);
            segments.push(ModuleSegment::header(
                ByteRange::new(start, virtual_src.len()).unwrap(),
            ));
        }

        // Synthetic header-closing sentinel.
        let sentinel = "section _krino_hdr\nend _krino_hdr\n";
        let sent_start = virtual_src.len();
        virtual_src.push_str(sentinel);
        segments.push(ModuleSegment::synthetic(
            ByteRange::new(sent_start, virtual_src.len()).unwrap(),
        ));

        let unit_count = 1 + rng.gen_range(5);
        for u_idx in 0..unit_count {
            let unit_id = UnitId::new(format!("u{iter}_{u_idx}")).unwrap();
            let unit_src = generate_document(&mut rng, false);
            let v_start = virtual_src.len();
            virtual_src.push_str(&unit_src);
            let v_end = virtual_src.len();
            segments.push(ModuleSegment::unit(
                ByteRange::new(v_start, v_end).unwrap(),
                unit_id.clone(),
                0,
            ));
            units.push((unit_id, unit_src, v_start));

            if u_idx + 1 < unit_count {
                let sep = "\nsection _krino_sep\nend _krino_sep\n";
                let sep_start = virtual_src.len();
                virtual_src.push_str(sep);
                segments.push(ModuleSegment::synthetic(
                    ByteRange::new(sep_start, virtual_src.len()).unwrap(),
                ));
            }
        }

        let source_index = SourceIndex::new(virtual_src.as_str()).unwrap();
        let table = SegmentTable::new(virtual_src.len(), segments).unwrap();
        let vmod = VirtualModuleIndex::new(source_index, table).unwrap();

        // Every valid offset in every unit roundtrips cleanly through both
        // SegmentTable and LSP/LeanJson coordinates.
        for (unit_id, unit_src, v_start) in &units {
            let char_offsets: Vec<usize> = unit_src
                .char_indices()
                .map(|(i, _)| i)
                .chain(std::iter::once(unit_src.len()))
                .collect();

            for &u_off in &char_offsets {
                let forward = vmod
                    .segments()
                    .unit_offset_to_virtual(&UnitByteOffset::new(unit_id.clone(), u_off))
                    .unwrap();
                assert_eq!(forward, v_start + u_off);

                let back = vmod.segments().virtual_offset_to_unit(forward).unwrap();
                assert_eq!(back, Some(UnitByteOffset::new(unit_id.clone(), u_off)));

                let lsp = vmod
                    .unit_offset_to_lsp_strict(&UnitByteOffset::new(unit_id.clone(), u_off))
                    .unwrap();
                let back_off = vmod.source().lsp_to_utf8_offset_strict(lsp).unwrap();
                assert_eq!(back_off, forward);
            }

            // Sample non-empty ranges inside the unit.
            if char_offsets.len() >= 2 {
                let a = char_offsets[rng.gen_range(char_offsets.len())];
                let b = char_offsets[rng.gen_range(char_offsets.len())];
                let (s, e) = if a <= b { (a, b) } else { (b, a) };
                let u_range = UnitByteRange::new(unit_id.clone(), ByteRange::new(s, e).unwrap());
                let lsp_range = vmod.unit_range_to_lsp_strict(&u_range).unwrap();
                let mapped = vmod.lsp_range_to_mapping_strict(lsp_range).unwrap();
                assert_eq!(mapped, VirtualRangeMapping::SingleUnit(u_range.clone()));

                let v_range = vmod.segments().unit_range_to_virtual(&u_range).unwrap();
                let j_range = vmod
                    .source()
                    .utf8_range_to_lean_json_strict(v_range)
                    .unwrap();
                let j_mapped = vmod.lean_json_range_to_mapping_strict(j_range).unwrap();
                assert_eq!(j_mapped, VirtualRangeMapping::SingleUnit(u_range));
            }
        }

        // Synthetic sentinel bytes belong to no unit.
        let sent_mid = sent_start + 3;
        assert_eq!(
            vmod.segments().virtual_offset_to_unit(sent_mid).unwrap(),
            None
        );
        let sent_range = ByteRange::new(sent_start, sent_start + 7).unwrap();
        assert_eq!(
            vmod.segments()
                .virtual_range_to_mapping(sent_range)
                .unwrap(),
            VirtualRangeMapping::SyntheticOnly(sent_range)
        );

        // Cross-boundary range spanning sentinel + start of unit 0.
        if !units[0].1.is_empty() {
            let first_char_len = units[0].1.chars().next().unwrap().len_utf8();
            let cross = ByteRange::new(sent_start + 1, units[0].2 + first_char_len).unwrap();
            let mapped = vmod.segments().virtual_range_to_mapping(cross).unwrap();
            match mapped {
                VirtualRangeMapping::CrossBoundary {
                    virtual_range,
                    touched_units,
                } => {
                    assert_eq!(virtual_range, cross);
                    assert_eq!(
                        touched_units,
                        vec![UnitByteRange::new(
                            units[0].0.clone(),
                            ByteRange::new(0, first_char_len).unwrap()
                        )]
                    );
                }
                other => panic!("expected CrossBoundary, got {other:?}"),
            }
        }
    }
}

// ---------------------------------------------------------------------------
// Source text ingestion & LF normalization tests
// ---------------------------------------------------------------------------

#[test]
fn normalized_source_accepts_lf_normalizes_crlf_and_rejects_lone_cr() {
    // Pure LF: unmodified, digests equal.
    let lf = NormalizedSource::ingest_unit_bytes(b"def \xf0\x9d\x94\xbd := 1\n").unwrap();
    assert!(!lf.crlf_normalized());
    assert_eq!(lf.crlf_count(), 0);
    assert_eq!(lf.raw_sha256(), lf.snapshot_sha256());
    assert_eq!(lf.text(), "def \u{1d53d} := 1\n");

    // CRLF: normalized to LF, flag set, raw_sha256 != snapshot_sha256.
    let raw_crlf = b"def a := 1\r\ndef b := 2\r\n";
    let norm = NormalizedSource::ingest_unit_bytes(raw_crlf).unwrap();
    assert!(norm.crlf_normalized());
    assert_eq!(norm.crlf_count(), 2);
    assert_eq!(norm.text(), "def a := 1\ndef b := 2\n");
    assert_ne!(norm.raw_sha256(), norm.snapshot_sha256());
    assert_eq!(norm.raw_sha256_hex().len(), 64);
    assert_eq!(norm.snapshot_sha256_hex().len(), 64);
    // Positions index against normalized snapshot bytes ("def b" starts at 11, not 12).
    let pos_b = norm
        .index()
        .lsp_to_utf8_offset_strict(LspPosition::new(1, 0))
        .unwrap();
    assert_eq!(pos_b, 11);
    assert_eq!(&norm.text()[pos_b..pos_b + 5], "def b");

    // Standalone CR rejected (middle of file and at EOF).
    assert_eq!(
        NormalizedSource::ingest_unit_bytes(b"def a := 1\rdef b := 2\n"),
        Err(SourceTextError::StandaloneCarriageReturn {
            byte_offset: 10,
            line: 1,
        })
    );
    assert_eq!(
        NormalizedSource::ingest_unit_bytes(b"def a := 1\nline2\r"),
        Err(SourceTextError::StandaloneCarriageReturn {
            byte_offset: 16,
            line: 2,
        })
    );

    // Invalid UTF-8 rejected.
    assert_eq!(
        NormalizedSource::ingest_unit_bytes(&[b'x', 0x80, b'\n']),
        Err(SourceTextError::InvalidUtf8 { valid_up_to: 1 })
    );

    // Size caps reject without truncation.
    let small = SourceTextLimits {
        max_bytes: 16,
        max_line_bytes: 8,
    };
    assert_eq!(
        NormalizedSource::ingest_bytes(b"123456789\n", small),
        Err(SourceTextError::LineExceedsMaxBytes {
            line: 1,
            len: 9,
            max_line_bytes: 8,
        })
    );
    assert_eq!(
        NormalizedSource::ingest_bytes(b"1234567\n1234567\n1234", small),
        Err(SourceTextError::ExceedsMaxBytes {
            len: 20,
            max_bytes: 16,
        })
    );
    assert_eq!(MAX_UNIT_BYTES, 1024 * 1024);
    assert_eq!(MAX_LINE_BYTES, 16 * 1024);
}

#[test]
fn segment_table_rejects_gaps_overlaps_and_mismatched_lengths() {
    let u0 = UnitId::new("u0").unwrap();
    assert_eq!(UnitId::new(""), Err(PositionError::InvalidUnitId));

    // Gap at start.
    assert!(matches!(
        SegmentTable::new(
            10,
            vec![ModuleSegment::unit(
                ByteRange::new(2, 10).unwrap(),
                u0.clone(),
                0
            )]
        ),
        Err(PositionError::InvalidSegmentTable { .. })
    ));

    // Short coverage.
    assert!(matches!(
        SegmentTable::new(
            10,
            vec![ModuleSegment::unit(
                ByteRange::new(0, 8).unwrap(),
                u0.clone(),
                0
            )]
        ),
        Err(PositionError::InvalidSegmentTable { .. })
    ));

    // Directly adjacent unit segments with no intervening non-unit segment are rejected.
    let u1 = UnitId::new("u1").unwrap();
    assert!(matches!(
        SegmentTable::new(
            10,
            vec![
                ModuleSegment::unit(ByteRange::new(0, 5).unwrap(), u0.clone(), 0),
                ModuleSegment::unit(ByteRange::new(5, 10).unwrap(), u1, 0),
            ]
        ),
        Err(PositionError::InvalidSegmentTable { .. })
    ));
    assert!(matches!(
        SegmentTable::new(
            10,
            vec![
                ModuleSegment::unit(ByteRange::new(0, 5).unwrap(), u0.clone(), 0),
                ModuleSegment::unit(ByteRange::new(5, 10).unwrap(), u0.clone(), 5),
            ]
        ),
        Err(PositionError::InvalidSegmentTable { .. })
    ));

    // Overlapping unit ranges for same unit (even when separated by synthetic bytes).
    assert!(matches!(
        SegmentTable::new(
            11,
            vec![
                ModuleSegment::unit(ByteRange::new(0, 6).unwrap(), u0.clone(), 0),
                ModuleSegment::synthetic(ByteRange::new(6, 7).unwrap()),
                ModuleSegment::unit(ByteRange::new(7, 11).unwrap(), u0.clone(), 4),
            ]
        ),
        Err(PositionError::InvalidSegmentTable { .. })
    ));

    // Segment boundary splitting a multi-byte UTF-8 char rejected by VirtualModuleIndex.
    let src = SourceIndex::new("\u{1d53d}a").unwrap(); // 5 bytes: 0..4 is 𝔽, 4..5 is 'a'
    let bad_table = SegmentTable::new(
        5,
        vec![
            ModuleSegment::header(ByteRange::new(0, 2).unwrap()),
            ModuleSegment::unit(ByteRange::new(2, 5).unwrap(), u0, 0),
        ],
    )
    .unwrap();
    assert_eq!(
        VirtualModuleIndex::new(src, bad_table),
        Err(PositionError::NotOnCharBoundary { offset: 2 })
    );
}
