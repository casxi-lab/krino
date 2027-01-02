//! Portable tests for Layer-2 version filtering (including bounded
//! all-permutations interleaving), per-unit elaboration progress (including
//! 256-range coalescing, truncation, crash/RPC-error separation, and frozen
//! progress samples), and problem-wide staleness evaluation (including frozen
//! staleness samples and reserved unevaluated slots).

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use krino_source::{
    ActiveProgressRanges, ContextVersion, DepDigest, DependencyProvenance, DiagnosticBucket,
    FileProgressKind, FileProgressNotification, FileProgressRange, FilterDecision, Freshness,
    HeaderFingerprint, ImportClosureDigest, LSP_ERROR_WORKER_CRASHED, LSP_ERROR_WORKER_EXITED,
    LeanOption, LspPosition, LspRange, LspVersionMap, MAX_ACTIVE_PROGRESS_RANGES,
    MAX_DIAGNOSTICS_PER_UNIT, NormalizedSource, ProblemHeader, ProblemProgressTracker,
    ProblemSnapshot, ProblemUnit, PublishDiagnosticsNotification, RawLspDiagnostic,
    ReservedStalenessSlot, SourceVersion, StaleReason, ToolchainIdentity, UnitElabState,
    UnitFailureReason, UnitId, VersionAdmission, VersionError, VersionFilter, VersionStamp,
    Versioned, admit_version, assemble_problem, evaluate_freshness, evaluate_problem_freshness,
};

fn unit_id(s: &str) -> UnitId {
    UnitId::new(s).expect("valid unit id")
}

fn make_assembled(units: &[(&str, &str)]) -> krino_source::AssembledModule {
    let header = ProblemHeader::new(vec!["Init".to_owned()], vec![], None).unwrap();
    let units = units
        .iter()
        .map(|(id, src)| {
            ProblemUnit::new(
                id,
                None,
                NormalizedSource::ingest_unit_bytes(src.as_bytes()).unwrap(),
            )
            .unwrap()
        })
        .collect();
    let snap = ProblemSnapshot::from_parts(header, units).unwrap();
    assemble_problem(&snap).unwrap()
}

fn unit_sources_map(pairs: &[(&str, u64)]) -> BTreeMap<UnitId, SourceVersion> {
    pairs
        .iter()
        .map(|(id, v)| (unit_id(id), SourceVersion::new(*v)))
        .collect()
}

fn empty_progress(version: Option<i64>) -> FileProgressNotification {
    FileProgressNotification {
        uri: "file:///work/Problem.lean".to_owned(),
        version,
        processing: Vec::new(),
    }
}

fn lsp_range_for_unit(
    assembled: &krino_source::AssembledModule,
    unit_idx: usize,
    rel_start: usize,
    rel_end: usize,
) -> LspRange {
    let b = &assembled.unit_bounds()[unit_idx];
    let s = b.unit_virtual_range.start() + rel_start;
    let e = b.unit_virtual_range.start() + rel_end;
    let vr = krino_source::ByteRange::new(s, e).unwrap();
    assembled
        .index()
        .source()
        .utf8_range_to_lsp_strict(vr)
        .unwrap()
}

fn permute<T: Clone>(items: &mut [T], start: usize, out: &mut Vec<Vec<T>>) {
    if start == items.len() {
        out.push(items.to_vec());
        return;
    }
    for i in start..items.len() {
        items.swap(start, i);
        permute(items, start + 1, out);
        items.swap(start, i);
    }
}

#[test]
fn version_stamps_lsp_map_monotonicity_and_restart_clearing() {
    let deps_a = DepDigest::sha256_of(b"deps-a");
    let deps_b = DepDigest::sha256_of(b"deps-b");
    let u1 = unit_id("u1");
    let u2 = unit_id("u2");

    let cur_u1 = VersionStamp::new(
        u1.clone(),
        SourceVersion::new(2),
        ContextVersion::new(1),
        deps_a,
    );
    let wrapped = Versioned::new(cur_u1.clone(), 42usize);
    assert_eq!(wrapped.stamp(), &cur_u1);
    assert_eq!(*wrapped.value(), 42);
    let mapped = wrapped.map(|x| x + 1);
    assert_eq!(mapped.stamp(), &cur_u1);
    assert_eq!(*mapped.value(), 43);

    assert_eq!(
        admit_version(&cur_u1, &cur_u1),
        Ok(VersionAdmission::Current)
    );
    let older_src = VersionStamp::new(
        u1.clone(),
        SourceVersion::new(1),
        ContextVersion::new(1),
        deps_a,
    );
    assert_eq!(
        admit_version(&older_src, &cur_u1),
        Ok(VersionAdmission::Stale)
    );
    let other_deps = VersionStamp::new(
        u1.clone(),
        SourceVersion::new(2),
        ContextVersion::new(1),
        deps_b,
    );
    assert_eq!(
        admit_version(&other_deps, &cur_u1),
        Ok(VersionAdmission::Stale)
    );
    let future_src = VersionStamp::new(
        u1.clone(),
        SourceVersion::new(3),
        ContextVersion::new(1),
        deps_a,
    );
    assert_eq!(
        admit_version(&future_src, &cur_u1),
        Ok(VersionAdmission::Future)
    );
    let future_ctx = VersionStamp::new(
        u1.clone(),
        SourceVersion::new(2),
        ContextVersion::new(2),
        deps_a,
    );
    assert_eq!(
        admit_version(&future_ctx, &cur_u1),
        Ok(VersionAdmission::Future)
    );
    let wrong_unit = VersionStamp::new(
        u2.clone(),
        SourceVersion::new(2),
        ContextVersion::new(1),
        deps_a,
    );
    assert_eq!(
        admit_version(&wrong_unit, &cur_u1),
        Err(VersionError::UnitMismatch {
            expected: u1.clone(),
            found: u2.clone(),
        })
    );

    let mut map = LspVersionMap::new();
    assert_eq!(
        map.record(
            0,
            ContextVersion::new(1),
            deps_a,
            unit_sources_map(&[("u1", 1)])
        ),
        Err(VersionError::NonPositiveLspVersion { found: 0 })
    );
    assert_eq!(
        map.record(1, ContextVersion::new(1), deps_a, BTreeMap::new()),
        Err(VersionError::EmptyUnitSet)
    );
    map.record(
        1,
        ContextVersion::new(1),
        deps_a,
        unit_sources_map(&[("u1", 1), ("u2", 1)]),
    )
    .unwrap();
    assert_eq!(
        map.record(
            1,
            ContextVersion::new(1),
            deps_a,
            unit_sources_map(&[("u1", 1), ("u2", 1)])
        ),
        Err(VersionError::NonMonotonicLspVersion {
            previous: 1,
            found: 1
        })
    );
    assert_eq!(
        map.record(
            2,
            ContextVersion::new(0),
            deps_a,
            unit_sources_map(&[("u1", 1), ("u2", 2)])
        ),
        Err(VersionError::NonMonotonicContext {
            previous: ContextVersion::new(1),
            found: ContextVersion::new(0),
        })
    );
    assert_eq!(
        map.record(
            2,
            ContextVersion::new(1),
            deps_a,
            unit_sources_map(&[("u1", 1), ("u2", 0)])
        ),
        Err(VersionError::NonMonotonicUnitSource {
            unit: u2.clone(),
            previous: SourceVersion::new(1),
            found: SourceVersion::new(0),
        })
    );
    // Only u2 edited: u1 stays at s1 while u2 advances to s2.
    map.record(
        2,
        ContextVersion::new(1),
        deps_a,
        unit_sources_map(&[("u1", 1), ("u2", 2)]),
    )
    .unwrap();
    let v1_u1 = map.unit_stamp(1, &u1).unwrap();
    let v1_u2 = map.unit_stamp(1, &u2).unwrap();
    let mut filter = VersionFilter::new();
    filter
        .record_edit(
            1,
            ContextVersion::new(1),
            deps_a,
            unit_sources_map(&[("u1", 1), ("u2", 1)]),
        )
        .unwrap();
    filter
        .record_edit(
            2,
            ContextVersion::new(1),
            deps_a,
            unit_sources_map(&[("u1", 1), ("u2", 2)]),
        )
        .unwrap();
    assert_eq!(
        filter.check_unit_response(&v1_u1),
        Ok(VersionAdmission::Current)
    );
    assert_eq!(
        filter.check_unit_response(&v1_u2),
        Ok(VersionAdmission::Stale)
    );

    // Restart clears LspVersionMap, preserves restart_floor_lsp_version so trailing
    // notifications from the crashed incarnation drop as stale instead of FutureLspVersion,
    // invalidates pre-restart generation responses, and requires post-restart edits > floor.
    let gen0 = filter.generation();
    filter.reset_for_restart();
    assert_eq!(filter.generation(), gen0 + 1);
    assert!(filter.map().is_empty());
    assert_eq!(filter.latest_lsp_version(), None);
    assert_eq!(filter.map().restart_floor_lsp_version(), Some(2));
    assert_eq!(
        filter.check_notification_version(Some(2)),
        Ok(FilterDecision::DroppedStale {
            found: 2,
            current: 2
        })
    );
    assert_eq!(
        filter.check_notification_version(Some(1)),
        Ok(FilterDecision::DroppedStale {
            found: 1,
            current: 2
        })
    );
    assert_eq!(
        filter.check_notification_version(Some(3)),
        Err(VersionError::FutureLspVersion {
            found: 3,
            current: Some(2),
        })
    );
    assert_eq!(
        filter.record_edit(
            2,
            ContextVersion::new(1),
            deps_a,
            unit_sources_map(&[("u1", 1), ("u2", 2)]),
        ),
        Err(VersionError::NonMonotonicLspVersion {
            previous: 2,
            found: 2,
        })
    );
    assert_eq!(
        filter.check_response_version(2, gen0),
        Ok(FilterDecision::DroppedStaleGeneration {
            found_generation: gen0,
            current_generation: gen0 + 1,
        })
    );
    assert_eq!(
        filter.check_response_version(1, gen0 + 2),
        Err(VersionError::FutureGeneration {
            found: gen0 + 2,
            current: gen0 + 1,
        })
    );
    filter
        .record_edit(
            3,
            ContextVersion::new(1),
            deps_a,
            unit_sources_map(&[("u1", 1), ("u2", 3)]),
        )
        .unwrap();
    assert_eq!(filter.latest_lsp_version(), Some(3));
}

#[test]
fn exhaustive_all_permutations_version_interleaving_never_displays_stale_or_future() {
    #[derive(Clone, Copy, Debug)]
    enum Event {
        Edit(i64),
        Notif(Option<i64>),
        Resp(i64),
    }

    // 7 events -> 7! = 5,040 full permutations covering 3 versions (v1, v2, v3),
    // notifications (v1, v2, v3, missing None), and responses (v1, v2, v3).
    // Filter to sequences where edits appear in monotonic order (Edit(2) before Edit(3)),
    // starting after initial Edit(1): 5,040 / 2 = 2,520 exhaustive valid schedules.
    let mut base = vec![
        Event::Edit(2),
        Event::Edit(3),
        Event::Notif(Some(1)),
        Event::Notif(Some(2)),
        Event::Notif(None),
        Event::Resp(1),
        Event::Resp(2),
    ];
    let mut perms = Vec::new();
    permute(&mut base, 0, &mut perms);
    assert_eq!(perms.len(), 5040);

    let deps = DepDigest::sha256_of(b"perm-deps");
    let mut checked_schedules = 0usize;
    let mut total_stale_resp_drops = 0u64;
    let mut total_stale_notif_drops = 0u64;
    let mut total_missing_notif_drops = 0u64;
    let mut total_future_rejects = 0u64;

    for schedule in perms {
        let pos2 = schedule
            .iter()
            .position(|e| matches!(e, Event::Edit(2)))
            .unwrap();
        let pos3 = schedule
            .iter()
            .position(|e| matches!(e, Event::Edit(3)))
            .unwrap();
        if pos2 > pos3 {
            continue;
        }
        checked_schedules += 1;

        let mut filter = VersionFilter::new();
        filter
            .record_edit(
                1,
                ContextVersion::new(1),
                deps,
                unit_sources_map(&[("u1", 1)]),
            )
            .unwrap();
        let generation = filter.generation();
        let mut displayed_notif_version: Option<i64> = None;
        let mut displayed_resp_version: Option<i64> = None;

        for ev in schedule {
            match ev {
                Event::Edit(v) => {
                    filter
                        .record_edit(
                            v,
                            ContextVersion::new(1),
                            deps,
                            unit_sources_map(&[("u1", v as u64)]),
                        )
                        .unwrap();
                    // On edit, UI hides prior version results immediately.
                    displayed_notif_version = None;
                    displayed_resp_version = None;
                }
                Event::Notif(ver) => {
                    let cur = filter.latest_lsp_version().unwrap();
                    match filter.check_notification_version(ver) {
                        Ok(FilterDecision::Admit) => {
                            assert_eq!(ver, Some(cur));
                            displayed_notif_version = ver;
                        }
                        Ok(FilterDecision::DroppedMissingVersion) => {
                            assert_eq!(ver, None);
                        }
                        Ok(FilterDecision::DroppedStale { found, current }) => {
                            assert_eq!(current, cur);
                            assert!(found < cur);
                        }
                        Ok(FilterDecision::DroppedStaleGeneration { .. }) => {
                            unreachable!("single generation")
                        }
                        Err(VersionError::FutureLspVersion { found, current }) => {
                            assert_eq!(current, Some(cur));
                            assert!(found > cur);
                        }
                        Err(other) => panic!("unexpected notification error: {other:?}"),
                    }
                }
                Event::Resp(ver) => {
                    let cur = filter.latest_lsp_version().unwrap();
                    match filter.check_response_version(ver, generation) {
                        Ok(FilterDecision::Admit) => {
                            assert_eq!(ver, cur);
                            displayed_resp_version = Some(ver);
                        }
                        Ok(FilterDecision::DroppedStale { found, current }) => {
                            assert_eq!(current, cur);
                            assert!(found < cur);
                        }
                        Ok(FilterDecision::DroppedStaleGeneration { .. })
                        | Ok(FilterDecision::DroppedMissingVersion) => unreachable!(),
                        Err(VersionError::FutureLspVersion { found, current }) => {
                            assert_eq!(current, Some(cur));
                            assert!(found > cur);
                        }
                        Err(other) => panic!("unexpected response error: {other:?}"),
                    }
                }
            }
            // Invariant at every single step: displayed version is ALWAYS None or current.
            let cur = filter.latest_lsp_version().unwrap();
            if let Some(dv) = displayed_notif_version {
                assert_eq!(dv, cur);
            }
            if let Some(dv) = displayed_resp_version {
                assert_eq!(dv, cur);
            }
        }

        let st = filter.stats();
        total_stale_resp_drops += st.dropped_stale_responses();
        total_stale_notif_drops += st.dropped_stale_notifications();
        total_missing_notif_drops += st.dropped_missing_version_notifications();
        total_future_rejects += st.rejected_future_notifications() + st.rejected_future_responses();
    }

    assert_eq!(checked_schedules, 2520);
    assert!(total_stale_resp_drops > 0);
    assert!(total_stale_notif_drops > 0);
    assert_eq!(total_missing_notif_drops, 2520);
    assert!(total_future_rejects > 0);
}

fn lsp_json_range(r: LspRange) -> krino_source::JsonValue {
    krino_source::lsp::json_obj(vec![
        (
            "start",
            krino_source::lsp::json_obj(vec![
                (
                    "line",
                    krino_source::JsonValue::uint(u64::from(r.start.line)),
                ),
                (
                    "character",
                    krino_source::JsonValue::uint(u64::from(r.start.character)),
                ),
            ]),
        ),
        (
            "end",
            krino_source::lsp::json_obj(vec![
                ("line", krino_source::JsonValue::uint(u64::from(r.end.line))),
                (
                    "character",
                    krino_source::JsonValue::uint(u64::from(r.end.character)),
                ),
            ]),
        ),
    ])
}

fn valid_document_symbols(assembled: &krino_source::AssembledModule) -> krino_source::JsonValue {
    let hdr_lsp = assembled
        .index()
        .source()
        .utf8_range_to_lsp_strict(assembled.header_sentinel_range())
        .unwrap();
    let mut items = vec![krino_source::lsp::json_obj(vec![
        ("name", krino_source::JsonValue::String("_krino_hdr".into())),
        ("range", lsp_json_range(hdr_lsp)),
    ])];
    let bounds = assembled.unit_bounds();
    for k in 1..bounds.len() {
        let sep_vr = krino_source::ByteRange::new(
            bounds[k - 1].unit_virtual_range.end(),
            bounds[k].unit_virtual_range.start(),
        )
        .unwrap();
        let sep_lsp = assembled
            .index()
            .source()
            .utf8_range_to_lsp_strict(sep_vr)
            .unwrap();
        items.push(krino_source::lsp::json_obj(vec![
            ("name", krino_source::JsonValue::String("_krino_sep".into())),
            ("range", lsp_json_range(sep_lsp)),
        ]));
    }
    krino_source::JsonValue::Array(items)
}

#[test]
fn progress_tracker_completion_orders_old_wait_rejection_and_256_coalescing() {
    let assembled = make_assembled(&[
        ("u1", "theorem a : True := trivial\n"),
        ("u2", "theorem b : True := trivial\n"),
    ]);
    let syms = valid_document_symbols(&assembled);
    let deps = DepDigest::sha256_of(b"prog-deps");

    // Order A: fileProgress [] -> waitForDiagnostics -> documentSymbol -> Elaborated only after all 3.
    let mut t = ProblemProgressTracker::new();
    t.begin_version(
        1,
        ContextVersion::new(1),
        deps,
        assembled.clone(),
        unit_sources_map(&[("u1", 1), ("u2", 1)]),
    )
    .unwrap();
    let generation = t.filter().generation();
    assert_eq!(
        t.unit_progress(&unit_id("u1")).unwrap().value().state(),
        &UnitElabState::Pending
    );

    // Non-empty processing on u2 moves u2 to Processing while u1 stays Pending.
    t.on_file_progress(&FileProgressNotification {
        uri: "file:///work/Problem.lean".to_owned(),
        version: Some(1),
        processing: vec![FileProgressRange {
            range: lsp_range_for_unit(&assembled, 1, 0, 10),
            kind: FileProgressKind::Processing,
        }],
    })
    .unwrap();
    assert_eq!(
        t.unit_progress(&unit_id("u1")).unwrap().value().state(),
        &UnitElabState::Pending
    );
    assert_eq!(
        t.unit_progress(&unit_id("u2")).unwrap().value().state(),
        &UnitElabState::Processing
    );

    // Empty progress alone is NOT sufficient for Elaborated: u1 (never processed) stays
    // Pending, while u2 (previously Processing) remains Processing rather than regressing.
    t.on_file_progress(&empty_progress(Some(1))).unwrap();
    assert_eq!(
        t.unit_progress(&unit_id("u1")).unwrap().value().state(),
        &UnitElabState::Pending
    );
    assert_eq!(
        t.unit_progress(&unit_id("u2")).unwrap().value().state(),
        &UnitElabState::Processing
    );
    assert!(
        !t.unit_progress(&unit_id("u1"))
            .unwrap()
            .value()
            .diagnostics_complete()
    );
    assert!(
        !t.unit_progress(&unit_id("u2"))
            .unwrap()
            .value()
            .diagnostics_complete()
    );

    // waitForDiagnostics WITHOUT positive documentSymbol verification is STILL NOT sufficient.
    assert_eq!(
        t.on_wait_for_diagnostics(1, generation).unwrap(),
        FilterDecision::Admit
    );
    assert_eq!(
        t.unit_progress(&unit_id("u1")).unwrap().value().state(),
        &UnitElabState::Pending
    );
    assert_eq!(
        t.unit_progress(&unit_id("u2")).unwrap().value().state(),
        &UnitElabState::Processing
    );
    assert!(
        !t.unit_progress(&unit_id("u1"))
            .unwrap()
            .value()
            .diagnostics_complete()
    );

    // documentSymbol arrives with valid sentinels -> both units become Elaborated.
    assert_eq!(
        t.on_document_symbols(1, generation, &syms).unwrap(),
        FilterDecision::Admit
    );
    for up in t.all_unit_progress() {
        assert_eq!(up.value().state(), &UnitElabState::Elaborated);
        assert!(up.value().diagnostics_complete());
        assert_eq!(up.stamp().source(), SourceVersion::new(1));
    }

    // Order B on v2: old-version replies MUST NOT mark v2 Elaborated;
    // v2 waitForDiagnostics + documentSymbol before fileProgress [] waits until fileProgress [] arrives.
    t.begin_version(
        2,
        ContextVersion::new(1),
        deps,
        assembled.clone(),
        unit_sources_map(&[("u1", 1), ("u2", 2)]),
    )
    .unwrap();
    assert_eq!(
        t.on_wait_for_diagnostics(1, generation).unwrap(),
        FilterDecision::DroppedStale {
            found: 1,
            current: 2
        }
    );
    assert_eq!(
        t.on_document_symbols(1, generation, &syms).unwrap(),
        FilterDecision::DroppedStale {
            found: 1,
            current: 2
        }
    );
    assert_eq!(
        t.on_file_progress(&empty_progress(Some(1))).unwrap(),
        FilterDecision::DroppedStale {
            found: 1,
            current: 2
        }
    );
    assert_eq!(
        t.on_file_progress(&empty_progress(None)).unwrap(),
        FilterDecision::DroppedMissingVersion
    );
    assert_eq!(
        t.unit_progress(&unit_id("u2")).unwrap().value().state(),
        &UnitElabState::Pending
    );

    // Current-version waitForDiagnostics + documentSymbol arrive FIRST -> still Pending until fileProgress [].
    assert_eq!(
        t.on_wait_for_diagnostics(2, generation).unwrap(),
        FilterDecision::Admit
    );
    assert_eq!(
        t.on_document_symbols(2, generation, &syms).unwrap(),
        FilterDecision::Admit
    );
    assert_eq!(
        t.unit_progress(&unit_id("u2")).unwrap().value().state(),
        &UnitElabState::Pending
    );
    assert!(
        !t.unit_progress(&unit_id("u2"))
            .unwrap()
            .value()
            .diagnostics_complete()
    );

    // Current-version fileProgress [] arrives LAST -> now Elaborated.
    assert_eq!(
        t.on_file_progress(&empty_progress(Some(2))).unwrap(),
        FilterDecision::Admit
    );
    assert_eq!(
        t.unit_progress(&unit_id("u1")).unwrap().value().state(),
        &UnitElabState::Elaborated
    );
    assert_eq!(
        t.unit_progress(&unit_id("u2")).unwrap().value().state(),
        &UnitElabState::Elaborated
    );

    // 256 active-range coalescing preserves full byte coverage and bounds len <= 256.
    let raw_300: Vec<krino_source::ByteRange> = (0..300usize)
        .map(|i| krino_source::ByteRange::new(i * 4, i * 4 + 2).unwrap())
        .collect();
    let coalesced = ActiveProgressRanges::from_raw(raw_300.clone());
    assert_eq!(coalesced.len(), MAX_ACTIVE_PROGRESS_RANGES);
    assert_eq!(
        coalesced.coalesced_count(),
        300 - MAX_ACTIVE_PROGRESS_RANGES
    );
    for orig in &raw_300 {
        assert!(
            coalesced
                .ranges()
                .iter()
                .any(|c| c.start() <= orig.start() && orig.end() <= c.end()),
            "coalesced ranges dropped original interval {orig:?}"
        );
    }

    let raw_1000: Vec<krino_source::ByteRange> = (0..1000usize)
        .map(|i| krino_source::ByteRange::new(i * 3, i * 3 + 1).unwrap())
        .collect();
    let coalesced_1000 = ActiveProgressRanges::from_raw(raw_1000.clone());
    assert!(coalesced_1000.len() <= MAX_ACTIVE_PROGRESS_RANGES);
    assert!(coalesced_1000.coalesced_count() >= 1000 - MAX_ACTIVE_PROGRESS_RANGES);
    for orig in &raw_1000 {
        assert!(
            coalesced_1000
                .ranges()
                .iter()
                .any(|c| c.start() <= orig.start() && orig.end() <= c.end())
        );
    }
}

#[test]
fn frozen_progress_samples_cover_fatal_truncation_swallowing_overflow_and_crash() {
    let assembled_3 = make_assembled(&[
        ("u0", "theorem z0 : True := trivial\n"),
        ("u1", "theorem z1 : True := trivial\n"),
        ("u2", "theorem z2 : True := trivial\n"),
    ]);
    let syms_3 = valid_document_symbols(&assembled_3);
    let deps = DepDigest::sha256_of(b"frozen-prog");
    let srcs = unit_sources_map(&[("u0", 1), ("u1", 1), ("u2", 1)]);

    // Sample 0: Ordinary non-fatal unit type error -> Elaborated (with error in unit_diagnostics),
    // and latest_diagnostics() exposes Header/CrossBoundary diagnostics paired with LspVersionEntry.
    let mut t0 = ProblemProgressTracker::new();
    t0.begin_version(
        1,
        ContextVersion::new(1),
        deps,
        assembled_3.clone(),
        srcs.clone(),
    )
    .unwrap();
    let cross_vr = krino_source::ByteRange::new(
        assembled_3.unit_bounds()[0].unit_virtual_range.start(),
        assembled_3.unit_bounds()[1].unit_virtual_range.end(),
    )
    .unwrap();
    let cross_lsp = assembled_3
        .index()
        .source()
        .utf8_range_to_lsp_strict(cross_vr)
        .unwrap();
    t0.on_diagnostics(&PublishDiagnosticsNotification {
        uri: "file:///work/Problem.lean".to_owned(),
        version: Some(1),
        diagnostics: vec![
            RawLspDiagnostic {
                range: lsp_range_for_unit(&assembled_3, 1, 0, 12),
                full_range: None,
                severity: Some(1),
                message: "type mismatch".to_owned(),
                is_silent: None,
                lean_tags: vec![],
            },
            RawLspDiagnostic {
                range: cross_lsp,
                full_range: None,
                severity: Some(2),
                message: "cross-unit warning".to_owned(),
                is_silent: None,
                lean_tags: vec![],
            },
        ],
    })
    .unwrap();
    t0.on_file_progress(&empty_progress(Some(1))).unwrap();
    t0.on_wait_for_diagnostics(1, t0.filter().generation())
        .unwrap();
    t0.on_document_symbols(1, t0.filter().generation(), &syms_3)
        .unwrap();
    for id in ["u0", "u1", "u2"] {
        let up = t0.unit_progress(&unit_id(id)).unwrap();
        assert_eq!(up.value().state(), &UnitElabState::Elaborated);
        assert!(up.value().diagnostics_complete());
    }
    let u1_err_diags = t0.unit_diagnostics(&unit_id("u1")).unwrap();
    assert_eq!(u1_err_diags.value().len(), 1);
    assert_eq!(u1_err_diags.value()[0].raw.message, "type mismatch");
    let stamped_batch = t0.latest_diagnostics().unwrap();
    assert_eq!(stamped_batch.version().lsp_version(), 1);
    assert_eq!(stamped_batch.version().context(), ContextVersion::new(1));
    assert_eq!(stamped_batch.version().deps(), deps);
    assert_eq!(stamped_batch.batch().diagnostics.len(), 2);
    assert!(
        stamped_batch
            .batch()
            .diagnostics
            .iter()
            .any(|d| matches!(d.owner, krino_source::DiagnosticOwner::CrossBoundary { .. }))
    );

    // Sample 1: Header fatal / missing import -> all units Failed(ImportOrHeaderFatal).
    let mut t1 = ProblemProgressTracker::new();
    t1.begin_version(
        1,
        ContextVersion::new(1),
        deps,
        assembled_3.clone(),
        srcs.clone(),
    )
    .unwrap();
    t1.on_diagnostics(&PublishDiagnosticsNotification {
        uri: "file:///work/Problem.lean".to_owned(),
        version: Some(1),
        diagnostics: vec![RawLspDiagnostic {
            range: LspRange::new(LspPosition::new(0, 0), LspPosition::new(0, 11)),
            full_range: None,
            severity: Some(1),
            message: "unknown module prefix 'MissingMod'".to_owned(),
            is_silent: None,
            lean_tags: vec![],
        }],
    })
    .unwrap();
    t1.on_file_progress(&empty_progress(Some(1))).unwrap();
    t1.on_wait_for_diagnostics(1, t1.filter().generation())
        .unwrap();
    for id in ["u0", "u1", "u2"] {
        assert!(matches!(
            t1.unit_progress(&unit_id(id)).unwrap().value().state(),
            UnitElabState::Failed(UnitFailureReason::ImportOrHeaderFatal { .. })
        ));
    }

    // Sample 2: `#exit` in u1 -> u0 Elaborated, u1 & u2 Failed(TruncatedByTerminalCommand).
    let mut t2 = ProblemProgressTracker::new();
    t2.begin_version(
        1,
        ContextVersion::new(1),
        deps,
        assembled_3.clone(),
        srcs.clone(),
    )
    .unwrap();
    t2.on_diagnostics(&PublishDiagnosticsNotification {
        uri: "file:///work/Problem.lean".to_owned(),
        version: Some(1),
        diagnostics: vec![RawLspDiagnostic {
            range: lsp_range_for_unit(&assembled_3, 1, 0, 5),
            full_range: None,
            severity: Some(2),
            message: "using 'exit' to interrupt Lean".to_owned(),
            is_silent: None,
            lean_tags: vec![],
        }],
    })
    .unwrap();
    t2.on_file_progress(&empty_progress(Some(1))).unwrap();
    t2.on_wait_for_diagnostics(1, t2.filter().generation())
        .unwrap();
    t2.on_document_symbols(1, t2.filter().generation(), &syms_3)
        .unwrap();
    assert_eq!(
        t2.unit_progress(&unit_id("u0")).unwrap().value().state(),
        &UnitElabState::Elaborated
    );
    for id in ["u1", "u2"] {
        assert_eq!(
            t2.unit_progress(&unit_id(id)).unwrap().value().state(),
            &UnitElabState::Failed(UnitFailureReason::TruncatedByTerminalCommand {
                source_unit: unit_id("u1"),
                command: "#exit",
            })
        );
    }

    // Sample 3: mid-file `import` in u1 -> u0 Elaborated, u1 & u2 Failed(TruncatedByTerminalCommand).
    let mut t3 = ProblemProgressTracker::new();
    t3.begin_version(
        1,
        ContextVersion::new(1),
        deps,
        assembled_3.clone(),
        srcs.clone(),
    )
    .unwrap();
    t3.on_diagnostics(&PublishDiagnosticsNotification {
        uri: "file:///work/Problem.lean".to_owned(),
        version: Some(1),
        diagnostics: vec![RawLspDiagnostic {
            range: lsp_range_for_unit(&assembled_3, 1, 0, 6),
            full_range: None,
            severity: Some(1),
            message: "invalid 'import' command, it must be used in the beginning of the file"
                .to_owned(),
            is_silent: None,
            lean_tags: vec![],
        }],
    })
    .unwrap();
    t3.on_file_progress(&empty_progress(Some(1))).unwrap();
    t3.on_wait_for_diagnostics(1, t3.filter().generation())
        .unwrap();
    t3.on_document_symbols(1, t3.filter().generation(), &syms_3)
        .unwrap();
    assert_eq!(
        t3.unit_progress(&unit_id("u0")).unwrap().value().state(),
        &UnitElabState::Elaborated
    );
    for id in ["u1", "u2"] {
        assert_eq!(
            t3.unit_progress(&unit_id(id)).unwrap().value().state(),
            &UnitElabState::Failed(UnitFailureReason::TruncatedByTerminalCommand {
                source_unit: unit_id("u1"),
                command: "import",
            })
        );
    }

    // Sample 4: unclosed string literal in u1 -> u0 Elaborated, u1 & u2 Failed(SwallowedByPriorUnit).
    let mut t4 = ProblemProgressTracker::new();
    t4.begin_version(
        1,
        ContextVersion::new(1),
        deps,
        assembled_3.clone(),
        srcs.clone(),
    )
    .unwrap();
    t4.on_diagnostics(&PublishDiagnosticsNotification {
        uri: "file:///work/Problem.lean".to_owned(),
        version: Some(1),
        diagnostics: vec![RawLspDiagnostic {
            range: lsp_range_for_unit(&assembled_3, 1, 0, 8),
            full_range: None,
            severity: Some(1),
            message: "unterminated string literal".to_owned(),
            is_silent: None,
            lean_tags: vec![],
        }],
    })
    .unwrap();
    t4.on_file_progress(&empty_progress(Some(1))).unwrap();
    t4.on_wait_for_diagnostics(1, t4.filter().generation())
        .unwrap();
    t4.on_document_symbols(1, t4.filter().generation(), &syms_3)
        .unwrap();
    assert_eq!(
        t4.unit_progress(&unit_id("u0")).unwrap().value().state(),
        &UnitElabState::Elaborated
    );
    for id in ["u1", "u2"] {
        assert_eq!(
            t4.unit_progress(&unit_id(id)).unwrap().value().state(),
            &UnitElabState::Failed(UnitFailureReason::SwallowedByPriorUnit {
                source_unit: unit_id("u1"),
                reason: "unterminated string literal",
            })
        );
    }

    // Sample 5: Symbol-localized `unterminated comment` boundary handling:
    // 5a: before documentSymbol arrives, fails conservatively across all units;
    // once documentSymbol shows `_krino_hdr` + sep1 present and sep2 missing, u0 becomes
    // Elaborated while u1 & u2 remain Failed(UnterminatedBlockComment).
    let hdr_lsp = assembled_3
        .index()
        .source()
        .utf8_range_to_lsp_strict(assembled_3.header_sentinel_range())
        .unwrap();
    let sep1_vr = krino_source::ByteRange::new(
        assembled_3.unit_bounds()[0].unit_virtual_range.end(),
        assembled_3.unit_bounds()[1].unit_virtual_range.start(),
    )
    .unwrap();
    let sep1_lsp = assembled_3
        .index()
        .source()
        .utf8_range_to_lsp_strict(sep1_vr)
        .unwrap();
    let sep2_vr = krino_source::ByteRange::new(
        assembled_3.unit_bounds()[1].unit_virtual_range.end(),
        assembled_3.unit_bounds()[2].unit_virtual_range.start(),
    )
    .unwrap();
    let sep2_lsp = assembled_3
        .index()
        .source()
        .utf8_range_to_lsp_strict(sep2_vr)
        .unwrap();

    let mut t5 = ProblemProgressTracker::new();
    t5.begin_version(
        1,
        ContextVersion::new(1),
        deps,
        assembled_3.clone(),
        srcs.clone(),
    )
    .unwrap();
    t5.on_diagnostics(&PublishDiagnosticsNotification {
        uri: "file:///work/Problem.lean".to_owned(),
        version: Some(1),
        diagnostics: vec![RawLspDiagnostic {
            range: lsp_range_for_unit(&assembled_3, 2, 28, 28),
            full_range: None,
            severity: Some(1),
            message: "unterminated comment".to_owned(),
            is_silent: None,
            lean_tags: vec![],
        }],
    })
    .unwrap();
    t5.on_file_progress(&empty_progress(Some(1))).unwrap();
    t5.on_wait_for_diagnostics(1, t5.filter().generation())
        .unwrap();
    for id in ["u0", "u1", "u2"] {
        assert_eq!(
            t5.unit_progress(&unit_id(id)).unwrap().value().state(),
            &UnitElabState::Failed(UnitFailureReason::UnterminatedBlockComment)
        );
    }
    let only_sep1_syms = krino_source::JsonValue::Array(vec![
        krino_source::lsp::json_obj(vec![
            ("name", krino_source::JsonValue::String("_krino_hdr".into())),
            ("range", lsp_json_range(hdr_lsp)),
        ]),
        krino_source::lsp::json_obj(vec![
            ("name", krino_source::JsonValue::String("_krino_sep".into())),
            ("range", lsp_json_range(sep1_lsp)),
        ]),
    ]);
    t5.on_document_symbols(1, t5.filter().generation(), &only_sep1_syms)
        .unwrap();
    assert_eq!(
        t5.unit_progress(&unit_id("u0")).unwrap().value().state(),
        &UnitElabState::Elaborated
    );
    for id in ["u1", "u2"] {
        assert_eq!(
            t5.unit_progress(&unit_id(id)).unwrap().value().state(),
            &UnitElabState::Failed(UnitFailureReason::UnterminatedBlockComment)
        );
    }

    // 5b: `unterminated comment` in last unit u2 (or user `throwError "unterminated comment"`
    // in u2) with ALL separators verified present -> u0 & u1 stay Elaborated, only u2 Failed.
    let mut t5b = ProblemProgressTracker::new();
    t5b.begin_version(
        1,
        ContextVersion::new(1),
        deps,
        assembled_3.clone(),
        srcs.clone(),
    )
    .unwrap();
    t5b.on_diagnostics(&PublishDiagnosticsNotification {
        uri: "file:///work/Problem.lean".to_owned(),
        version: Some(1),
        diagnostics: vec![RawLspDiagnostic {
            range: lsp_range_for_unit(&assembled_3, 2, 28, 28),
            full_range: None,
            severity: Some(1),
            message: "unterminated comment".to_owned(),
            is_silent: None,
            lean_tags: vec![],
        }],
    })
    .unwrap();
    t5b.on_file_progress(&empty_progress(Some(1))).unwrap();
    t5b.on_wait_for_diagnostics(1, t5b.filter().generation())
        .unwrap();
    t5b.on_document_symbols(1, t5b.filter().generation(), &syms_3)
        .unwrap();
    for id in ["u0", "u1"] {
        assert_eq!(
            t5b.unit_progress(&unit_id(id)).unwrap().value().state(),
            &UnitElabState::Elaborated
        );
    }
    assert_eq!(
        t5b.unit_progress(&unit_id("u2")).unwrap().value().state(),
        &UnitElabState::Failed(UnitFailureReason::UnterminatedBlockComment)
    );

    // Sample 6: Worker crash mid-elaboration -> all in-flight units Failed(WorkerCrashed), never Elaborated.
    let mut t6 = ProblemProgressTracker::new();
    t6.begin_version(
        1,
        ContextVersion::new(1),
        deps,
        assembled_3.clone(),
        srcs.clone(),
    )
    .unwrap();
    let gen6 = t6.filter().generation();
    t6.on_file_progress(&FileProgressNotification {
        uri: "file:///work/Problem.lean".to_owned(),
        version: Some(1),
        processing: vec![FileProgressRange {
            range: lsp_range_for_unit(&assembled_3, 1, 0, 10),
            kind: FileProgressKind::Processing,
        }],
    })
    .unwrap();
    t6.on_worker_crashed("lean --server exited with status 1");
    assert!(t6.filter().map().is_empty());
    assert_eq!(
        t6.on_wait_for_diagnostics(1, gen6).unwrap(),
        FilterDecision::DroppedStaleGeneration {
            found_generation: gen6,
            current_generation: gen6 + 1,
        }
    );
    for id in ["u0", "u1", "u2"] {
        assert_eq!(
            t6.unit_progress(&unit_id(id)).unwrap().value().state(),
            &UnitElabState::Failed(UnitFailureReason::WorkerCrashed {
                detail: "lean --server exited with status 1".to_owned(),
            })
        );
        assert!(
            !t6.unit_progress(&unit_id(id))
                .unwrap()
                .value()
                .diagnostics_complete()
        );
    }

    // Sample 7: Output-limit overflow -> all units Failed(OutputLimitExceeded), never Elaborated.
    let mut t7 = ProblemProgressTracker::new();
    t7.begin_version(
        1,
        ContextVersion::new(1),
        deps,
        assembled_3.clone(),
        srcs.clone(),
    )
    .unwrap();
    assert_eq!(
        t7.on_output_overflow("lsp_frame_limit", None).unwrap(),
        FilterDecision::Admit
    );
    t7.on_file_progress(&empty_progress(Some(1))).unwrap();
    t7.on_wait_for_diagnostics(1, t7.filter().generation())
        .unwrap();
    for id in ["u0", "u1", "u2"] {
        assert_eq!(
            t7.unit_progress(&unit_id(id)).unwrap().value().state(),
            &UnitElabState::Failed(UnitFailureReason::OutputLimitExceeded {
                method: "lsp_frame_limit".to_owned(),
            })
        );
    }

    // Sample 8: Stale versioned overflow (v1) does NOT poison v2, while current v2 overflow fails v2.
    let mut t8 = ProblemProgressTracker::new();
    t8.begin_version(
        1,
        ContextVersion::new(1),
        deps,
        assembled_3.clone(),
        srcs.clone(),
    )
    .unwrap();
    t8.begin_version(
        2,
        ContextVersion::new(1),
        deps,
        assembled_3.clone(),
        srcs.clone(),
    )
    .unwrap();
    assert_eq!(
        t8.on_output_overflow("textDocument/publishDiagnostics", Some(1))
            .unwrap(),
        FilterDecision::DroppedStale {
            found: 1,
            current: 2
        }
    );
    t8.on_file_progress(&empty_progress(Some(2))).unwrap();
    t8.on_wait_for_diagnostics(2, t8.filter().generation())
        .unwrap();
    t8.on_document_symbols(2, t8.filter().generation(), &syms_3)
        .unwrap();
    assert_eq!(
        t8.unit_progress(&unit_id("u0")).unwrap().value().state(),
        &UnitElabState::Elaborated
    );
    assert_eq!(
        t8.on_output_overflow("textDocument/publishDiagnostics", Some(2))
            .unwrap(),
        FilterDecision::Admit
    );
    assert!(matches!(
        t8.unit_progress(&unit_id("u0")).unwrap().value().state(),
        UnitElabState::Failed(UnitFailureReason::OutputLimitExceeded { .. })
    ));

    // Sample 9: Silent info diagnostic does NOT block Elaborated, while silent severity-1
    // header or unit cutoff errors still fail closed.
    let mut t9 = ProblemProgressTracker::new();
    t9.begin_version(
        1,
        ContextVersion::new(1),
        deps,
        assembled_3.clone(),
        srcs.clone(),
    )
    .unwrap();
    t9.on_diagnostics(&PublishDiagnosticsNotification {
        uri: "file:///work/Problem.lean".to_owned(),
        version: Some(1),
        diagnostics: vec![RawLspDiagnostic {
            range: lsp_range_for_unit(&assembled_3, 0, 0, 5),
            full_range: None,
            severity: Some(3),
            message: "Goals accomplished!".to_owned(),
            is_silent: Some(true),
            lean_tags: vec![2],
        }],
    })
    .unwrap();
    t9.on_file_progress(&empty_progress(Some(1))).unwrap();
    t9.on_wait_for_diagnostics(1, t9.filter().generation())
        .unwrap();
    t9.on_document_symbols(1, t9.filter().generation(), &syms_3)
        .unwrap();
    assert_eq!(
        t9.unit_progress(&unit_id("u0")).unwrap().value().state(),
        &UnitElabState::Elaborated
    );

    let mut t9_err = ProblemProgressTracker::new();
    t9_err
        .begin_version(
            1,
            ContextVersion::new(1),
            deps,
            assembled_3.clone(),
            srcs.clone(),
        )
        .unwrap();
    t9_err
        .on_diagnostics(&PublishDiagnosticsNotification {
            uri: "file:///work/Problem.lean".to_owned(),
            version: Some(1),
            diagnostics: vec![RawLspDiagnostic {
                range: LspRange::new(LspPosition::new(0, 0), LspPosition::new(0, 5)),
                full_range: None,
                severity: Some(1),
                message: "silent header error".to_owned(),
                is_silent: Some(true),
                lean_tags: vec![],
            }],
        })
        .unwrap();
    t9_err.on_file_progress(&empty_progress(Some(1))).unwrap();
    t9_err
        .on_wait_for_diagnostics(1, t9_err.filter().generation())
        .unwrap();
    t9_err
        .on_document_symbols(1, t9_err.filter().generation(), &syms_3)
        .unwrap();
    assert!(matches!(
        t9_err
            .unit_progress(&unit_id("u0"))
            .unwrap()
            .value()
            .state(),
        UnitElabState::Failed(UnitFailureReason::ImportOrHeaderFatal { .. })
    ));

    // Sample 9b: Silent severity-1 unit cutoff error STILL fails closed (is_silent never skips severity).
    let mut t9_unit_err = ProblemProgressTracker::new();
    t9_unit_err
        .begin_version(
            1,
            ContextVersion::new(1),
            deps,
            assembled_3.clone(),
            srcs.clone(),
        )
        .unwrap();
    t9_unit_err
        .on_diagnostics(&PublishDiagnosticsNotification {
            uri: "file:///work/Problem.lean".to_owned(),
            version: Some(1),
            diagnostics: vec![RawLspDiagnostic {
                range: lsp_range_for_unit(&assembled_3, 1, 0, 6),
                full_range: None,
                severity: Some(1),
                message: "invalid 'import' command".to_owned(),
                is_silent: Some(true),
                lean_tags: vec![],
            }],
        })
        .unwrap();
    t9_unit_err
        .on_file_progress(&empty_progress(Some(1)))
        .unwrap();
    t9_unit_err
        .on_wait_for_diagnostics(1, t9_unit_err.filter().generation())
        .unwrap();
    t9_unit_err
        .on_document_symbols(1, t9_unit_err.filter().generation(), &syms_3)
        .unwrap();
    assert_eq!(
        t9_unit_err
            .unit_progress(&unit_id("u0"))
            .unwrap()
            .value()
            .state(),
        &UnitElabState::Elaborated
    );
    for id in ["u1", "u2"] {
        assert_eq!(
            t9_unit_err
                .unit_progress(&unit_id(id))
                .unwrap()
                .value()
                .state(),
            &UnitElabState::Failed(UnitFailureReason::TruncatedByTerminalCommand {
                source_unit: unit_id("u1"),
                command: "import",
            })
        );
    }

    // Sample 10: Watchdog crash RPC error (-32902 / -32901) in BOTH arrival orders vs
    // non-crash RPC error (-32001 unknownErrorCode).
    // 10a: Order 1 — `-32902` (workerCrashed) arrives BEFORE v1 FatalError progress notification:
    // LspVersionMap clears retaining restart_floor_lsp_version = Some(1); trailing v1 FatalError
    // drops cleanly as DroppedStale with ZERO FutureLspVersion errors.
    let mut t10a = ProblemProgressTracker::new();
    t10a.begin_version(
        1,
        ContextVersion::new(1),
        deps,
        assembled_3.clone(),
        srcs.clone(),
    )
    .unwrap();
    let gen10a = t10a.filter().generation();
    let crash_settled = krino_source::SettledSourceResponse {
        request_id: krino_job::ElabRequestId::new(1).unwrap(),
        outcome: krino_job::ElabRequestOutcome::Completed {
            source_version: 1,
            payload: "v1:resp:resp-blob-1.json:2:0".to_owned(),
            worker_pid: Some(42),
            incremental_seq: 1,
        },
        body: Some(krino_source::lsp::json_obj(vec![
            ("lsp_version", krino_source::JsonValue::int(1)),
            ("result", krino_source::JsonValue::Null),
            (
                "error",
                krino_source::lsp::json_obj(vec![
                    (
                        "code",
                        krino_source::JsonValue::int(LSP_ERROR_WORKER_CRASHED),
                    ),
                    (
                        "message",
                        krino_source::JsonValue::String("workerCrashed".to_owned()),
                    ),
                ]),
            ),
        ])),
    };
    assert_eq!(
        t10a.on_wait_for_diagnostics_settled(&crash_settled, 1, gen10a)
            .unwrap(),
        FilterDecision::Admit
    );
    assert!(t10a.filter().map().is_empty());
    assert_eq!(t10a.filter().generation(), gen10a + 1);
    assert_eq!(t10a.filter().map().restart_floor_lsp_version(), Some(1));
    assert!(matches!(
        t10a.unit_progress(&unit_id("u0")).unwrap().value().state(),
        UnitElabState::Failed(UnitFailureReason::WorkerCrashed { .. })
    ));
    let v1_fatal_progress = FileProgressNotification {
        uri: "file:///work/Problem.lean".to_owned(),
        version: Some(1),
        processing: vec![FileProgressRange {
            range: lsp_range_for_unit(&assembled_3, 0, 0, 10),
            kind: FileProgressKind::FatalError,
        }],
    };
    assert_eq!(
        t10a.on_file_progress(&v1_fatal_progress).unwrap(),
        FilterDecision::DroppedStale {
            found: 1,
            current: 1,
        }
    );
    assert_eq!(t10a.filter().stats().rejected_future_notifications(), 0);
    assert_eq!(t10a.filter().stats().dropped_stale_notifications(), 1);
    // Post-restart edit must exceed floor (v1 rejected, v2 accepted).
    assert!(matches!(
        t10a.begin_version(
            1,
            ContextVersion::new(1),
            deps,
            assembled_3.clone(),
            srcs.clone(),
        ),
        Err(krino_source::ProgressError::Version(
            VersionError::NonMonotonicLspVersion {
                previous: 1,
                found: 1,
            }
        ))
    ));
    t10a.begin_version(
        2,
        ContextVersion::new(1),
        deps,
        assembled_3.clone(),
        unit_sources_map(&[("u0", 2), ("u1", 2), ("u2", 2)]),
    )
    .unwrap();

    // 10b: Order 2 — v1 FatalError progress arrives BEFORE `-32901` (workerExited):
    let mut t10b = ProblemProgressTracker::new();
    t10b.begin_version(
        1,
        ContextVersion::new(1),
        deps,
        assembled_3.clone(),
        srcs.clone(),
    )
    .unwrap();
    let gen10b = t10b.filter().generation();
    assert_eq!(
        t10b.on_file_progress(&v1_fatal_progress).unwrap(),
        FilterDecision::Admit
    );
    assert_eq!(
        t10b.unit_progress(&unit_id("u0")).unwrap().value().state(),
        &UnitElabState::Failed(UnitFailureReason::FatalProgressRange)
    );
    let exited_settled = krino_source::SettledSourceResponse {
        request_id: krino_job::ElabRequestId::new(2).unwrap(),
        outcome: krino_job::ElabRequestOutcome::Completed {
            source_version: 1,
            payload: "v1:resp:resp-blob-2.json:2:0".to_owned(),
            worker_pid: Some(42),
            incremental_seq: 1,
        },
        body: Some(krino_source::lsp::json_obj(vec![
            ("lsp_version", krino_source::JsonValue::int(1)),
            ("result", krino_source::JsonValue::Null),
            (
                "error",
                krino_source::lsp::json_obj(vec![
                    (
                        "code",
                        krino_source::JsonValue::int(LSP_ERROR_WORKER_EXITED),
                    ),
                    (
                        "message",
                        krino_source::JsonValue::String("workerExited".to_owned()),
                    ),
                ]),
            ),
        ])),
    };
    assert_eq!(
        t10b.on_wait_for_diagnostics_settled(&exited_settled, 1, gen10b)
            .unwrap(),
        FilterDecision::Admit
    );
    assert!(t10b.filter().map().is_empty());
    assert_eq!(t10b.filter().generation(), gen10b + 1);
    assert!(matches!(
        t10b.unit_progress(&unit_id("u0")).unwrap().value().state(),
        UnitElabState::Failed(UnitFailureReason::WorkerCrashed { .. })
    ));

    // 10c: Non-crash JSON-RPC error (`-32001` unknownErrorCode) fails incomplete units with
    // RequestFailed WITHOUT clearing LspVersionMap or advancing generation.
    let mut t10c = ProblemProgressTracker::new();
    t10c.begin_version(
        1,
        ContextVersion::new(1),
        deps,
        assembled_3.clone(),
        srcs.clone(),
    )
    .unwrap();
    let gen10c = t10c.filter().generation();
    let non_crash_settled = krino_source::SettledSourceResponse {
        request_id: krino_job::ElabRequestId::new(3).unwrap(),
        outcome: krino_job::ElabRequestOutcome::Completed {
            source_version: 1,
            payload: "v1:resp:resp-blob-3.json:2:0".to_owned(),
            worker_pid: Some(42),
            incremental_seq: 1,
        },
        body: Some(krino_source::lsp::json_obj(vec![
            ("lsp_version", krino_source::JsonValue::int(1)),
            ("result", krino_source::JsonValue::Null),
            (
                "error",
                krino_source::lsp::json_obj(vec![
                    ("code", krino_source::JsonValue::int(-32001)),
                    (
                        "message",
                        krino_source::JsonValue::String("unknownErrorCode".to_owned()),
                    ),
                ]),
            ),
        ])),
    };
    assert_eq!(
        t10c.on_wait_for_diagnostics_settled(&non_crash_settled, 1, gen10c)
            .unwrap(),
        FilterDecision::Admit
    );
    assert!(!t10c.filter().map().is_empty());
    assert_eq!(t10c.filter().generation(), gen10c);
    assert!(matches!(
        t10c.unit_progress(&unit_id("u0")).unwrap().value().state(),
        UnitElabState::Failed(UnitFailureReason::RequestFailed {
            code: Some(-32001),
            ..
        })
    ));

    // Sample 11: Recursive documentSymbol separator verification catches silently swallowed units
    // (zero diagnostics) and ignores user-spoofed `_krino_sep` starting inside a unit, while
    // admitting genuine `_krino_sep` nested inside `children` of an open user section.

    // 11a: Nested `_krino_sep` inside open section `children` -> all 3 units Elaborated.
    let nested_symbols = krino_source::JsonValue::Array(vec![
        krino_source::lsp::json_obj(vec![
            ("name", krino_source::JsonValue::String("_krino_hdr".into())),
            ("range", lsp_json_range(hdr_lsp)),
        ]),
        krino_source::lsp::json_obj(vec![
            ("name", krino_source::JsonValue::String("UserSec".into())),
            (
                "range",
                lsp_json_range(lsp_range_for_unit(&assembled_3, 0, 0, 10)),
            ),
            (
                "children",
                krino_source::JsonValue::Array(vec![
                    krino_source::lsp::json_obj(vec![
                        ("name", krino_source::JsonValue::String("_krino_sep".into())),
                        ("range", lsp_json_range(sep1_lsp)),
                    ]),
                    krino_source::lsp::json_obj(vec![
                        ("name", krino_source::JsonValue::String("_krino_sep".into())),
                        ("range", lsp_json_range(sep2_lsp)),
                    ]),
                ]),
            ),
        ]),
    ]);
    let mut t11a = ProblemProgressTracker::new();
    t11a.begin_version(
        1,
        ContextVersion::new(1),
        deps,
        assembled_3.clone(),
        srcs.clone(),
    )
    .unwrap();
    t11a.on_file_progress(&empty_progress(Some(1))).unwrap();
    t11a.on_wait_for_diagnostics(1, t11a.filter().generation())
        .unwrap();
    t11a.on_document_symbols(1, t11a.filter().generation(), &nested_symbols)
        .unwrap();
    for id in ["u0", "u1", "u2"] {
        assert_eq!(
            t11a.unit_progress(&unit_id(id)).unwrap().value().state(),
            &UnitElabState::Elaborated
        );
    }

    // 11b: Missing sep2 (e.g. `"unclosed` in u1 closed by `"` in u2 with zero diagnostics) +
    // spoofed `_krino_sep` starting inside u1 -> u0 Elaborated, u1 & u2 Failed(SwallowedByPriorUnit).
    let spoof_vr = krino_source::ByteRange::new(
        assembled_3.unit_bounds()[1].unit_virtual_range.start(),
        sep2_vr.end(),
    )
    .unwrap();
    let spoof_lsp = assembled_3
        .index()
        .source()
        .utf8_range_to_lsp_strict(spoof_vr)
        .unwrap();
    let missing_sep2_symbols = krino_source::JsonValue::Array(vec![
        krino_source::lsp::json_obj(vec![
            ("name", krino_source::JsonValue::String("_krino_hdr".into())),
            ("range", lsp_json_range(hdr_lsp)),
        ]),
        krino_source::lsp::json_obj(vec![
            ("name", krino_source::JsonValue::String("_krino_sep".into())),
            ("range", lsp_json_range(sep1_lsp)),
        ]),
        krino_source::lsp::json_obj(vec![
            ("name", krino_source::JsonValue::String("_krino_sep".into())),
            ("range", lsp_json_range(spoof_lsp)),
        ]),
    ]);
    let mut t11b = ProblemProgressTracker::new();
    t11b.begin_version(
        1,
        ContextVersion::new(1),
        deps,
        assembled_3.clone(),
        srcs.clone(),
    )
    .unwrap();
    t11b.on_file_progress(&empty_progress(Some(1))).unwrap();
    t11b.on_wait_for_diagnostics(1, t11b.filter().generation())
        .unwrap();
    t11b.on_document_symbols(1, t11b.filter().generation(), &missing_sep2_symbols)
        .unwrap();
    assert_eq!(
        t11b.unit_progress(&unit_id("u0")).unwrap().value().state(),
        &UnitElabState::Elaborated
    );
    for id in ["u1", "u2"] {
        assert_eq!(
            t11b.unit_progress(&unit_id(id)).unwrap().value().state(),
            &UnitElabState::Failed(UnitFailureReason::SwallowedByPriorUnit {
                source_unit: unit_id("u1"),
                reason: "unit separator symbol missing from document symbols",
            })
        );
    }

    // Sample 11c: decode/missing-result errors on documentSymbol latch DecodeOrAttributionFailed
    // so that version can NEVER reach Elaborated; `-32902` triggers WorkerCrashed (clearing map);
    // `-32603` triggers RequestFailed without clearing map.
    let mut t11c_missing = ProblemProgressTracker::new();
    t11c_missing
        .begin_version(
            1,
            ContextVersion::new(1),
            deps,
            assembled_3.clone(),
            srcs.clone(),
        )
        .unwrap();
    let gen11c_m = t11c_missing.filter().generation();
    let missing_result_settled = krino_source::SettledSourceResponse {
        request_id: krino_job::ElabRequestId::new(9).unwrap(),
        outcome: krino_job::ElabRequestOutcome::Completed {
            source_version: 1,
            payload: String::new(),
            worker_pid: Some(42),
            incremental_seq: 1,
        },
        body: Some(krino_source::lsp::json_obj(vec![
            ("lsp_version", krino_source::JsonValue::int(1)),
            ("error", krino_source::JsonValue::Null),
        ])),
    };
    assert!(matches!(
        t11c_missing.on_document_symbols_settled(&missing_result_settled, 1, gen11c_m),
        Err(krino_source::ProgressError::Lsp(_))
    ));
    t11c_missing
        .on_file_progress(&empty_progress(Some(1)))
        .unwrap();
    t11c_missing.on_wait_for_diagnostics(1, gen11c_m).unwrap();
    t11c_missing
        .on_document_symbols(1, gen11c_m, &syms_3)
        .unwrap();
    for id in ["u0", "u1", "u2"] {
        assert!(matches!(
            t11c_missing
                .unit_progress(&unit_id(id))
                .unwrap()
                .value()
                .state(),
            UnitElabState::Failed(UnitFailureReason::DecodeOrAttributionFailed { .. })
        ));
    }

    let mut t11c_bad_json = ProblemProgressTracker::new();
    t11c_bad_json
        .begin_version(
            1,
            ContextVersion::new(1),
            deps,
            assembled_3.clone(),
            srcs.clone(),
        )
        .unwrap();
    let gen11c_b = t11c_bad_json.filter().generation();
    assert!(matches!(
        t11c_bad_json.on_document_symbols(1, gen11c_b, &krino_source::JsonValue::int(7)),
        Err(krino_source::ProgressError::Lsp(_))
    ));
    t11c_bad_json
        .on_file_progress(&empty_progress(Some(1)))
        .unwrap();
    t11c_bad_json.on_wait_for_diagnostics(1, gen11c_b).unwrap();
    t11c_bad_json
        .on_document_symbols(1, gen11c_b, &syms_3)
        .unwrap();
    for id in ["u0", "u1", "u2"] {
        assert!(matches!(
            t11c_bad_json
                .unit_progress(&unit_id(id))
                .unwrap()
                .value()
                .state(),
            UnitElabState::Failed(UnitFailureReason::DecodeOrAttributionFailed { .. })
        ));
    }

    let mut t11c = ProblemProgressTracker::new();
    t11c.begin_version(
        1,
        ContextVersion::new(1),
        deps,
        assembled_3.clone(),
        srcs.clone(),
    )
    .unwrap();
    let gen11c = t11c.filter().generation();
    let rpc_err_settled = krino_source::SettledSourceResponse {
        request_id: krino_job::ElabRequestId::new(10).unwrap(),
        outcome: krino_job::ElabRequestOutcome::Completed {
            source_version: 1,
            payload: String::new(),
            worker_pid: Some(42),
            incremental_seq: 2,
        },
        body: Some(krino_source::lsp::json_obj(vec![
            ("lsp_version", krino_source::JsonValue::int(1)),
            (
                "error",
                krino_source::lsp::json_obj(vec![
                    (
                        "code",
                        krino_source::JsonValue::int(LSP_ERROR_WORKER_CRASHED),
                    ),
                    (
                        "message",
                        krino_source::JsonValue::String("workerCrashed".into()),
                    ),
                ]),
            ),
            ("result", krino_source::JsonValue::Null),
        ])),
    };
    assert_eq!(
        t11c.on_document_symbols_settled(&rpc_err_settled, 1, gen11c)
            .unwrap(),
        FilterDecision::Admit
    );
    assert!(t11c.filter().map().is_empty());
    for id in ["u0", "u1", "u2"] {
        assert!(matches!(
            t11c.unit_progress(&unit_id(id)).unwrap().value().state(),
            UnitElabState::Failed(UnitFailureReason::WorkerCrashed { .. })
        ));
    }

    let mut t11d = ProblemProgressTracker::new();
    t11d.begin_version(
        1,
        ContextVersion::new(1),
        deps,
        assembled_3.clone(),
        srcs.clone(),
    )
    .unwrap();
    let hdr_exit_range = assembled_3
        .index()
        .source()
        .utf8_range_to_lsp_strict(krino_source::ByteRange::new(0, 6).unwrap())
        .unwrap();
    t11d.on_diagnostics(&PublishDiagnosticsNotification {
        uri: "file:///work/Problem.lean".to_owned(),
        version: Some(1),
        diagnostics: vec![RawLspDiagnostic {
            range: hdr_exit_range,
            full_range: None,
            severity: Some(2),
            message: "using 'exit' to interrupt Lean".to_owned(),
            is_silent: None,
            lean_tags: vec![],
        }],
    })
    .unwrap();
    t11d.on_file_progress(&empty_progress(Some(1))).unwrap();
    t11d.on_wait_for_diagnostics(1, t11d.filter().generation())
        .unwrap();
    t11d.on_document_symbols(1, t11d.filter().generation(), &syms_3)
        .unwrap();
    for id in ["u0", "u1", "u2"] {
        assert!(matches!(
            t11d.unit_progress(&unit_id(id)).unwrap().value().state(),
            UnitElabState::Failed(UnitFailureReason::ImportOrHeaderFatal { .. })
        ));
    }

    // Sample 12: Both synthetic attribution markers (AttachedToPrecedingUnitEnd and
    // ExtendsIntoSeparator) are attributed as the preceding unit's own errors for both
    // unit_diagnostics and Failed classification (and FatalError progress on separator bytes).
    let mut t12a = ProblemProgressTracker::new();
    t12a.begin_version(
        1,
        ContextVersion::new(1),
        deps,
        assembled_3.clone(),
        srcs.clone(),
    )
    .unwrap();
    t12a.on_diagnostics(&PublishDiagnosticsNotification {
        uri: "file:///work/Problem.lean".to_owned(),
        version: Some(1),
        diagnostics: vec![RawLspDiagnostic {
            range: sep2_lsp,
            full_range: None,
            severity: Some(1),
            message: "unterminated string literal".to_owned(),
            is_silent: None,
            lean_tags: vec![],
        }],
    })
    .unwrap();
    t12a.on_file_progress(&empty_progress(Some(1))).unwrap();
    t12a.on_wait_for_diagnostics(1, t12a.filter().generation())
        .unwrap();
    t12a.on_document_symbols(1, t12a.filter().generation(), &syms_3)
        .unwrap();
    let u1_diags_a = t12a.unit_diagnostics(&unit_id("u1")).unwrap();
    assert_eq!(u1_diags_a.value().len(), 1);
    assert!(matches!(
        u1_diags_a.value()[0].owner,
        krino_source::DiagnosticOwner::Unit {
            attribution: krino_source::SyntheticAttribution::AttachedToPrecedingUnitEnd,
            ..
        }
    ));
    assert_eq!(
        t12a.unit_progress(&unit_id("u0")).unwrap().value().state(),
        &UnitElabState::Elaborated
    );
    for id in ["u1", "u2"] {
        assert_eq!(
            t12a.unit_progress(&unit_id(id)).unwrap().value().state(),
            &UnitElabState::Failed(UnitFailureReason::SwallowedByPriorUnit {
                source_unit: unit_id("u1"),
                reason: "unterminated string literal",
            })
        );
    }

    let u1_into_sep2_vr = krino_source::ByteRange::new(
        assembled_3.unit_bounds()[1].unit_virtual_range.start() + 8,
        sep2_vr.start() + 7,
    )
    .unwrap();
    let u1_into_sep2_lsp = assembled_3
        .index()
        .source()
        .utf8_range_to_lsp_strict(u1_into_sep2_vr)
        .unwrap();
    let mut t12b = ProblemProgressTracker::new();
    t12b.begin_version(
        1,
        ContextVersion::new(1),
        deps,
        assembled_3.clone(),
        srcs.clone(),
    )
    .unwrap();
    t12b.on_diagnostics(&PublishDiagnosticsNotification {
        uri: "file:///work/Problem.lean".to_owned(),
        version: Some(1),
        diagnostics: vec![RawLspDiagnostic {
            range: u1_into_sep2_lsp,
            full_range: None,
            severity: Some(1),
            message: "invalid 'import' command".to_owned(),
            is_silent: None,
            lean_tags: vec![],
        }],
    })
    .unwrap();
    t12b.on_file_progress(&empty_progress(Some(1))).unwrap();
    t12b.on_wait_for_diagnostics(1, t12b.filter().generation())
        .unwrap();
    t12b.on_document_symbols(1, t12b.filter().generation(), &syms_3)
        .unwrap();
    let u1_diags_b = t12b.unit_diagnostics(&unit_id("u1")).unwrap();
    assert_eq!(u1_diags_b.value().len(), 1);
    assert!(matches!(
        u1_diags_b.value()[0].owner,
        krino_source::DiagnosticOwner::Unit {
            attribution: krino_source::SyntheticAttribution::ExtendsIntoSeparator,
            ..
        }
    ));
    assert_eq!(
        t12b.unit_progress(&unit_id("u0")).unwrap().value().state(),
        &UnitElabState::Elaborated
    );
    for id in ["u1", "u2"] {
        assert_eq!(
            t12b.unit_progress(&unit_id(id)).unwrap().value().state(),
            &UnitElabState::Failed(UnitFailureReason::TruncatedByTerminalCommand {
                source_unit: unit_id("u1"),
                command: "import",
            })
        );
    }

    // FatalError progress range landing strictly on separator after u1 -> u1 Failed(FatalProgressRange).
    let mut t12c = ProblemProgressTracker::new();
    t12c.begin_version(
        1,
        ContextVersion::new(1),
        deps,
        assembled_3.clone(),
        srcs.clone(),
    )
    .unwrap();
    t12c.on_file_progress(&FileProgressNotification {
        uri: "file:///work/Problem.lean".to_owned(),
        version: Some(1),
        processing: vec![FileProgressRange {
            range: sep2_lsp,
            kind: FileProgressKind::FatalError,
        }],
    })
    .unwrap();
    t12c.on_file_progress(&empty_progress(Some(1))).unwrap();
    t12c.on_wait_for_diagnostics(1, t12c.filter().generation())
        .unwrap();
    t12c.on_document_symbols(1, t12c.filter().generation(), &syms_3)
        .unwrap();
    assert_eq!(
        t12c.unit_progress(&unit_id("u0")).unwrap().value().state(),
        &UnitElabState::Elaborated
    );
    assert_eq!(
        t12c.unit_progress(&unit_id("u1")).unwrap().value().state(),
        &UnitElabState::Failed(UnitFailureReason::FatalProgressRange)
    );

    // Sample 13: Diagnostic bucket truncation (> 1024) clears diagnostics_complete appropriately
    // and pre-truncation failure scan still catches `#exit` past diagnostic #1024.
    // 13a: Unit u1 truncated -> u1 diagnostics_complete == false, u0 & u2 remain true.
    let mut t13a = ProblemProgressTracker::new();
    t13a.begin_version(
        1,
        ContextVersion::new(1),
        deps,
        assembled_3.clone(),
        srcs.clone(),
    )
    .unwrap();
    let u1_many: Vec<RawLspDiagnostic> = (0..=MAX_DIAGNOSTICS_PER_UNIT)
        .map(|i| RawLspDiagnostic {
            range: lsp_range_for_unit(&assembled_3, 1, 0, 5),
            full_range: None,
            severity: Some(2),
            message: format!("warn {i}"),
            is_silent: None,
            lean_tags: vec![],
        })
        .collect();
    t13a.on_diagnostics(&PublishDiagnosticsNotification {
        uri: "file:///work/Problem.lean".to_owned(),
        version: Some(1),
        diagnostics: u1_many,
    })
    .unwrap();
    t13a.on_file_progress(&empty_progress(Some(1))).unwrap();
    t13a.on_wait_for_diagnostics(1, t13a.filter().generation())
        .unwrap();
    t13a.on_document_symbols(1, t13a.filter().generation(), &syms_3)
        .unwrap();
    assert!(
        t13a.latest_diagnostics()
            .unwrap()
            .batch()
            .truncated_buckets
            .contains_key(&DiagnosticBucket::Unit(unit_id("u1")))
    );
    assert!(
        t13a.unit_progress(&unit_id("u0"))
            .unwrap()
            .value()
            .diagnostics_complete()
    );
    assert_eq!(
        t13a.unit_progress(&unit_id("u1")).unwrap().value().state(),
        &UnitElabState::Elaborated
    );
    assert!(
        !t13a
            .unit_progress(&unit_id("u1"))
            .unwrap()
            .value()
            .diagnostics_complete()
    );
    assert!(
        t13a.unit_progress(&unit_id("u2"))
            .unwrap()
            .value()
            .diagnostics_complete()
    );

    // 13b: Header bucket truncated (non-fatal warnings) -> ALL units diagnostics_complete == false.
    let mut t13b = ProblemProgressTracker::new();
    t13b.begin_version(
        1,
        ContextVersion::new(1),
        deps,
        assembled_3.clone(),
        srcs.clone(),
    )
    .unwrap();
    let hdr_many: Vec<RawLspDiagnostic> = (0..=MAX_DIAGNOSTICS_PER_UNIT)
        .map(|i| RawLspDiagnostic {
            range: hdr_exit_range,
            full_range: None,
            severity: Some(2),
            message: format!("header warn {i}"),
            is_silent: None,
            lean_tags: vec![],
        })
        .collect();
    t13b.on_diagnostics(&PublishDiagnosticsNotification {
        uri: "file:///work/Problem.lean".to_owned(),
        version: Some(1),
        diagnostics: hdr_many,
    })
    .unwrap();
    t13b.on_file_progress(&empty_progress(Some(1))).unwrap();
    t13b.on_wait_for_diagnostics(1, t13b.filter().generation())
        .unwrap();
    t13b.on_document_symbols(1, t13b.filter().generation(), &syms_3)
        .unwrap();
    for id in ["u0", "u1", "u2"] {
        assert_eq!(
            t13b.unit_progress(&unit_id(id)).unwrap().value().state(),
            &UnitElabState::Elaborated
        );
        assert!(
            !t13b
                .unit_progress(&unit_id(id))
                .unwrap()
                .value()
                .diagnostics_complete()
        );
    }

    // 13c: CrossBoundary bucket truncated -> ALL units diagnostics_complete == false.
    let mut t13c = ProblemProgressTracker::new();
    t13c.begin_version(
        1,
        ContextVersion::new(1),
        deps,
        assembled_3.clone(),
        srcs.clone(),
    )
    .unwrap();
    let cross_many: Vec<RawLspDiagnostic> = (0..=MAX_DIAGNOSTICS_PER_UNIT)
        .map(|i| RawLspDiagnostic {
            range: cross_lsp,
            full_range: None,
            severity: Some(2),
            message: format!("cross warn {i}"),
            is_silent: None,
            lean_tags: vec![],
        })
        .collect();
    t13c.on_diagnostics(&PublishDiagnosticsNotification {
        uri: "file:///work/Problem.lean".to_owned(),
        version: Some(1),
        diagnostics: cross_many,
    })
    .unwrap();
    t13c.on_file_progress(&empty_progress(Some(1))).unwrap();
    t13c.on_wait_for_diagnostics(1, t13c.filter().generation())
        .unwrap();
    t13c.on_document_symbols(1, t13c.filter().generation(), &syms_3)
        .unwrap();
    for id in ["u0", "u1", "u2"] {
        assert!(
            !t13c
                .unit_progress(&unit_id(id))
                .unwrap()
                .value()
                .diagnostics_complete()
        );
    }

    // 13d: `#exit` placed at diagnostic #1025 (beyond MAX_DIAGNOSTICS_PER_UNIT cap) is STILL
    // detected by pre-truncation scanning -> u1 & u2 Failed(TruncatedByTerminalCommand).
    let mut t13d = ProblemProgressTracker::new();
    t13d.begin_version(1, ContextVersion::new(1), deps, assembled_3.clone(), srcs)
        .unwrap();
    let mut overflow_with_exit: Vec<RawLspDiagnostic> = (0..MAX_DIAGNOSTICS_PER_UNIT)
        .map(|i| RawLspDiagnostic {
            range: lsp_range_for_unit(&assembled_3, 1, 0, 5),
            full_range: None,
            severity: Some(2),
            message: format!("warn {i}"),
            is_silent: None,
            lean_tags: vec![],
        })
        .collect();
    overflow_with_exit.push(RawLspDiagnostic {
        range: lsp_range_for_unit(&assembled_3, 1, 0, 5),
        full_range: None,
        severity: Some(2),
        message: "using 'exit' to interrupt Lean".to_owned(),
        is_silent: None,
        lean_tags: vec![],
    });
    t13d.on_diagnostics(&PublishDiagnosticsNotification {
        uri: "file:///work/Problem.lean".to_owned(),
        version: Some(1),
        diagnostics: overflow_with_exit,
    })
    .unwrap();
    t13d.on_file_progress(&empty_progress(Some(1))).unwrap();
    t13d.on_wait_for_diagnostics(1, t13d.filter().generation())
        .unwrap();
    t13d.on_document_symbols(1, t13d.filter().generation(), &syms_3)
        .unwrap();
    assert_eq!(
        t13d.unit_progress(&unit_id("u0")).unwrap().value().state(),
        &UnitElabState::Elaborated
    );
    for id in ["u1", "u2"] {
        assert_eq!(
            t13d.unit_progress(&unit_id(id)).unwrap().value().state(),
            &UnitElabState::Failed(UnitFailureReason::TruncatedByTerminalCommand {
                source_unit: unit_id("u1"),
                command: "#exit",
            })
        );
    }
}

#[test]
fn frozen_staleness_samples_and_reserved_slots() {
    let tc_a = ToolchainIdentity::new(
        "4.37.1",
        "6be762c4573d467cf3159beda61a8e74cc269a36",
        "gmp",
        DepDigest::sha256_of(b"manifest-a"),
    );
    let tc_b = ToolchainIdentity::new(
        "4.37.2",
        "0000000000000000000000000000000000000000",
        "gmp",
        DepDigest::sha256_of(b"manifest-b"),
    );
    let tc_port = ToolchainIdentity::new(
        "4.37.1",
        "6be762c4573d467cf3159beda61a8e74cc269a36",
        "gmp",
        DepDigest::sha256_of(b"manifest-native-port"),
    );

    let hdr_a = HeaderFingerprint::from_header(
        &ProblemHeader::new(
            vec!["Init".to_owned()],
            vec![LeanOption::parse_whitelisted("pp.all=true").unwrap()],
            Some(b"def helper := 1\n"),
        )
        .unwrap(),
    );
    let hdr_opts = HeaderFingerprint::from_header(
        &ProblemHeader::new(
            vec!["Init".to_owned()],
            vec![LeanOption::parse_whitelisted("pp.all=false").unwrap()],
            Some(b"def helper := 1\n"),
        )
        .unwrap(),
    );
    let hdr_imports = HeaderFingerprint::from_header(
        &ProblemHeader::new(
            vec!["Init".to_owned(), "Std".to_owned()],
            vec![LeanOption::parse_whitelisted("pp.all=true").unwrap()],
            Some(b"def helper := 1\n"),
        )
        .unwrap(),
    );

    let mut mods_a = BTreeMap::new();
    mods_a.insert("Init".to_owned(), DepDigest::sha256_of(b"init-olean-v1"));
    mods_a.insert(
        "Init.Prelude".to_owned(),
        DepDigest::sha256_of(b"prelude-v1"),
    );
    let closure_a = ImportClosureDigest::new(mods_a.clone());

    let mut mods_b = mods_a;
    mods_b.insert("Init".to_owned(), DepDigest::sha256_of(b"init-olean-v2"));
    let closure_b = ImportClosureDigest::new(mods_b);

    let prov_a = DependencyProvenance::new(tc_a.clone(), hdr_a.clone(), closure_a.clone());
    assert_eq!(
        prov_a.library_set_slot(),
        ReservedStalenessSlot::Unimplemented
    );
    assert_eq!(
        prov_a.lake_manifest_slot(),
        ReservedStalenessSlot::Unimplemented
    );
    assert!(!prov_a.library_set_slot().is_evaluated());
    assert!(!prov_a.lake_manifest_slot().is_evaluated());

    let units = vec![unit_id("u1"), unit_id("u2")];

    // Sample 1: Identical content (regardless of file timestamps or outer package labels) -> Fresh.
    let prov_same = DependencyProvenance::new(tc_a.clone(), hdr_a.clone(), closure_a.clone());
    let rep_fresh = evaluate_problem_freshness(Some(&prov_a), Some(&prov_same), &units);
    assert_eq!(rep_fresh.freshness(), &Freshness::Fresh);
    assert!(rep_fresh.affected_units().is_empty());
    assert_eq!(
        rep_fresh.unevaluated_slots(),
        &["library_set", "lake_manifest"]
    );
    assert_eq!(prov_a.combined_digest(), prov_same.combined_digest());

    // Sample 2: Toolchain version changed -> Stale(ToolchainChanged), all units affected.
    let prov_tc = DependencyProvenance::new(tc_b.clone(), hdr_a.clone(), closure_a.clone());
    let rep_tc = evaluate_problem_freshness(Some(&prov_a), Some(&prov_tc), &units);
    assert_eq!(
        rep_tc.freshness(),
        &Freshness::Stale(vec![StaleReason::ToolchainChanged {
            previous: tc_a.clone(),
            current: tc_b.clone(),
        }])
    );
    assert_eq!(rep_tc.affected_units(), units.as_slice());
    assert_ne!(prov_a.combined_digest(), prov_tc.combined_digest());

    // Sample 3: Same Lean version + git commit, different artifact manifest -> Stale(ToolchainChanged).
    let prov_port = DependencyProvenance::new(tc_port.clone(), hdr_a.clone(), closure_a.clone());
    assert_eq!(
        evaluate_freshness(Some(&prov_a), Some(&prov_port)),
        Freshness::Stale(vec![StaleReason::ToolchainChanged {
            previous: tc_a.clone(),
            current: tc_port,
        }])
    );

    // Sample 4: Header option changed -> Stale(ProblemHeaderChanged { options_changed: true }).
    let prov_opt = DependencyProvenance::new(tc_a.clone(), hdr_opts, closure_a.clone());
    assert_eq!(
        evaluate_freshness(Some(&prov_a), Some(&prov_opt)),
        Freshness::Stale(vec![StaleReason::ProblemHeaderChanged {
            imports_changed: false,
            options_changed: true,
            preamble_changed: false,
        }])
    );

    // Sample 5: Import closure content changed -> Stale(DependenciesChanged(["Init"])).
    let prov_imp = DependencyProvenance::new(tc_a.clone(), hdr_a, closure_b.clone());
    assert_eq!(
        evaluate_freshness(Some(&prov_a), Some(&prov_imp)),
        Freshness::Stale(vec![StaleReason::DependenciesChanged {
            changed_modules: vec!["Init".to_owned()],
        }])
    );

    // Sample 6: Multi-dimension change reports all three reasons in deterministic order with
    // aligned machine-readable reason codes.
    let prov_all = DependencyProvenance::new(tc_b.clone(), hdr_imports, closure_b);
    let multi = evaluate_freshness(Some(&prov_a), Some(&prov_all));
    assert_eq!(
        multi,
        Freshness::Stale(vec![
            StaleReason::ToolchainChanged {
                previous: tc_a,
                current: tc_b,
            },
            StaleReason::ProblemHeaderChanged {
                imports_changed: true,
                options_changed: false,
                preamble_changed: false,
            },
            StaleReason::DependenciesChanged {
                changed_modules: vec!["Init".to_owned()],
            },
        ])
    );
    let Freshness::Stale(multi_reasons) = multi else {
        panic!("expected Stale");
    };
    let codes: Vec<&str> = multi_reasons.iter().map(StaleReason::code).collect();
    assert_eq!(
        codes,
        vec![
            "toolchain_changed",
            "problem_header_changed",
            "dependencies_changed",
        ]
    );

    // Sample 7: Missing recorded or current provenance -> Stale(UnknownProvenance).
    let rep_unknown_rec = evaluate_problem_freshness(None, Some(&prov_a), &units);
    assert_eq!(
        rep_unknown_rec.freshness(),
        &Freshness::Stale(vec![StaleReason::UnknownProvenance])
    );
    assert_eq!(StaleReason::UnknownProvenance.code(), "unknown_provenance");
    assert_eq!(rep_unknown_rec.affected_units(), units.as_slice());
    assert_eq!(
        evaluate_freshness(Some(&prov_a), None),
        Freshness::Stale(vec![StaleReason::UnknownProvenance])
    );
}
