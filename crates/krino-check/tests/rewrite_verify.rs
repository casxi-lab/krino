#![forbid(unsafe_code)]

//! Unit and negative tests for pure-byte proof-span rewriting and independent
//! rewrite verification (`krino_check::rewrite`).

use std::collections::BTreeSet;

use krino_check::rewrite::{
    ALL_REWRITE_ERROR_KINDS, PROOF_REPLACEMENT, RewriteErrorKind, rewrite_proof_spans_to_sorry,
    validate_rewrite_spans, verify_rewritten_source,
};
use krino_check::seal::RewriteSpan;

fn span(start: usize, end: usize) -> RewriteSpan {
    RewriteSpan {
        start: start as u64,
        end: end as u64,
    }
}

#[test]
fn rewrites_and_verifies_single_multi_adjacent_and_multibyte_utf8_spans() {
    let src =
        "-- αβγ comment\ntheorem t1 : 1 = 1 := rfl\ntheorem t2 : ∀ n : Nat, n = n\n  | _ => rfl\n";
    let s1_start = src.find(":= rfl").unwrap();
    let s1_end = s1_start + ":= rfl".len();
    let s2_start = src.find("| _ => rfl").unwrap();
    let s2_end = s2_start + "| _ => rfl".len();
    let spans = [span(s1_start, s1_end), span(s2_start, s2_end)];

    validate_rewrite_spans(src.as_bytes(), &spans).unwrap();
    let rewritten = rewrite_proof_spans_to_sorry(src.as_bytes(), &spans).unwrap();
    let expected =
        "-- αβγ comment\ntheorem t1 : 1 = 1 := sorry\ntheorem t2 : ∀ n : Nat, n = n\n  := sorry\n";
    assert_eq!(rewritten, expected.as_bytes());
    verify_rewritten_source(src.as_bytes(), &rewritten, &spans).unwrap();

    // Adjacent spans (prev.end == next.start) and full-buffer boundaries are valid.
    let adj = "abcdef";
    let adj_spans = [span(0, 3), span(3, 6)];
    let adj_out = rewrite_proof_spans_to_sorry(adj.as_bytes(), &adj_spans).unwrap();
    assert_eq!(adj_out, [PROOF_REPLACEMENT, PROOF_REPLACEMENT].concat());
}

#[test]
fn rejects_all_rewrite_error_kinds_and_covers_exhaustive_list() {
    let mut seen = BTreeSet::new();

    // 1. InvalidUtf8 (original and rewritten)
    let bad_utf8 = b"theorem t : True := \xFF\n";
    let err = rewrite_proof_spans_to_sorry(bad_utf8, &[span(17, 21)]).unwrap_err();
    assert_eq!(err.kind(), RewriteErrorKind::InvalidUtf8);
    assert!(!err.to_string().is_empty());
    seen.insert(err.kind());

    let ok_src = b"theorem t : True := trivial\n";
    let ok_span = [span(17, 27)];
    let err_rew_utf8 =
        verify_rewritten_source(ok_src, b"theorem t : True := \xFF\n", &ok_span).unwrap_err();
    assert_eq!(err_rew_utf8.kind(), RewriteErrorKind::InvalidUtf8);

    // 2. CarriageReturn (CRLF in original and in rewritten)
    let crlf_src = b"theorem t : True := trivial\r\n";
    let err = rewrite_proof_spans_to_sorry(crlf_src, &[span(17, 27)]).unwrap_err();
    assert_eq!(err.kind(), RewriteErrorKind::CarriageReturn);
    assert!(err.message().contains("27"));
    seen.insert(err.kind());

    let cr_only = b"theorem t\r : True := trivial\n";
    assert_eq!(
        validate_rewrite_spans(cr_only, &[span(18, 28)])
            .unwrap_err()
            .kind(),
        RewriteErrorKind::CarriageReturn
    );
    assert_eq!(
        verify_rewritten_source(ok_src, b"theorem t : True := sorry\r\n", &ok_span)
            .unwrap_err()
            .kind(),
        RewriteErrorKind::CarriageReturn
    );

    // 3. EmptySpans
    let err = rewrite_proof_spans_to_sorry(ok_src, &[]).unwrap_err();
    assert_eq!(err.kind(), RewriteErrorKind::EmptySpans);
    seen.insert(err.kind());

    // 4. InvalidSpan: empty (start == end), inverted (start > end), out-of-bounds, u64::MAX
    for bad in [
        span(5, 5),
        span(10, 5),
        span(17, ok_src.len() + 1),
        RewriteSpan {
            start: 0,
            end: u64::MAX,
        },
    ] {
        let err = rewrite_proof_spans_to_sorry(ok_src, &[bad]).unwrap_err();
        assert_eq!(err.kind(), RewriteErrorKind::InvalidSpan);
        seen.insert(err.kind());
    }

    // 5. UnsortedOrOverlappingSpans: unsorted and overlapping
    for bad in [
        [span(10, 15), span(2, 5)],
        [span(5, 12), span(11, 16)],
        [span(5, 12), span(5, 12)],
    ] {
        let err = rewrite_proof_spans_to_sorry(ok_src, &bad).unwrap_err();
        assert_eq!(err.kind(), RewriteErrorKind::UnsortedOrOverlappingSpans);
        seen.insert(err.kind());
    }

    // 6. NonCharBoundary: cutting inside a 3-byte UTF-8 character (`∀` = E2 88 80)
    let utf8_src = "theorem t : ∀ x : Nat, x = x := rfl\n";
    let forall_pos = utf8_src.find('∀').unwrap();
    for bad in [
        span(forall_pos + 1, forall_pos + 3),
        span(forall_pos, forall_pos + 2),
    ] {
        let err = rewrite_proof_spans_to_sorry(utf8_src.as_bytes(), &[bad]).unwrap_err();
        assert_eq!(err.kind(), RewriteErrorKind::NonCharBoundary);
        seen.insert(err.kind());
    }

    // 7. UnexpectedDiff: tampered prefix, wrong replacement, tampered tail, truncated, extended
    let valid_rew = rewrite_proof_spans_to_sorry(ok_src, &ok_span).unwrap();
    let mut bad_prefix = valid_rew.clone();
    bad_prefix[0] = b'T';
    let err = verify_rewritten_source(ok_src, &bad_prefix, &ok_span).unwrap_err();
    assert_eq!(err.kind(), RewriteErrorKind::UnexpectedDiff);
    seen.insert(err.kind());

    let bad_rep = b"theorem t : True := admit\n";
    assert_eq!(
        verify_rewritten_source(ok_src, bad_rep, &ok_span)
            .unwrap_err()
            .kind(),
        RewriteErrorKind::UnexpectedDiff
    );

    let mut bad_tail = valid_rew.clone();
    bad_tail.push(b' ');
    assert_eq!(
        verify_rewritten_source(ok_src, &bad_tail, &ok_span)
            .unwrap_err()
            .kind(),
        RewriteErrorKind::UnexpectedDiff
    );

    // Truncated before span and inside replacement
    assert_eq!(
        verify_rewritten_source(ok_src, &valid_rew[..5], &ok_span)
            .unwrap_err()
            .kind(),
        RewriteErrorKind::UnexpectedDiff
    );
    assert_eq!(
        verify_rewritten_source(ok_src, &valid_rew[..20], &ok_span)
            .unwrap_err()
            .kind(),
        RewriteErrorKind::UnexpectedDiff
    );

    // Multi-span gap modification
    let multi = b"theorem a : True := trivial\ntheorem b : True := trivial\n";
    let mspans = [span(17, 27), span(45, 55)];
    let mut mrew = rewrite_proof_spans_to_sorry(multi, &mspans).unwrap();
    let b_pos = mrew.windows(9).position(|w| w == b"theorem b").unwrap();
    mrew[b_pos + 8] = b'c';
    assert_eq!(
        verify_rewritten_source(multi, &mrew, &mspans)
            .unwrap_err()
            .kind(),
        RewriteErrorKind::UnexpectedDiff
    );

    let exhaustive_tag = |k: RewriteErrorKind| -> &'static str {
        match k {
            RewriteErrorKind::InvalidUtf8 => "InvalidUtf8",
            RewriteErrorKind::CarriageReturn => "CarriageReturn",
            RewriteErrorKind::EmptySpans => "EmptySpans",
            RewriteErrorKind::InvalidSpan => "InvalidSpan",
            RewriteErrorKind::UnsortedOrOverlappingSpans => "UnsortedOrOverlappingSpans",
            RewriteErrorKind::NonCharBoundary => "NonCharBoundary",
            RewriteErrorKind::UnexpectedDiff => "UnexpectedDiff",
        }
    };
    let all_set: BTreeSet<_> = ALL_REWRITE_ERROR_KINDS.into_iter().collect();
    assert_eq!(all_set.len(), ALL_REWRITE_ERROR_KINDS.len());
    for &k in &ALL_REWRITE_ERROR_KINDS {
        assert!(!exhaustive_tag(k).is_empty());
    }
    assert_eq!(seen, all_set);
}
