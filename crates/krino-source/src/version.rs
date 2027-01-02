//! Immutable per-unit version stamps, monotonic LSP-to-unit version mapping,
//! and Layer-2 filtering for both request responses and server notifications.
//!
//! Lean's language server filters outdated notifications on its output channel
//! (`textDocument/publishDiagnostics`, `$/lean/fileProgress`), but never
//! filters responses to in-flight requests and allows optional version fields
//! on diagnostics. This module enforces krino-side filtering for both paths:
//! older versions are dropped and counted, missing notification versions are
//! dropped and counted (never displayed), and future versions return a typed
//! internal error (never displayed).

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::fmt;

use crate::segment::UnitId;
use crate::sha256::{format_hex, sha256_bytes};

/// Maximum historical LSP-version entries retained in [`LspVersionMap`].
pub const MAX_VERSION_MAP_ENTRIES: usize = 4096;

/// Monotonic source version counter for one proof unit.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct SourceVersion(u64);

impl SourceVersion {
    pub const fn new(value: u64) -> Self {
        Self(value)
    }

    pub const fn get(self) -> u64 {
        self.0
    }
}

impl fmt::Display for SourceVersion {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "s{}", self.0)
    }
}

/// Monotonic problem-context version counter (header imports, options, preamble).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ContextVersion(u64);

impl ContextVersion {
    pub const fn new(value: u64) -> Self {
        Self(value)
    }

    pub const fn get(self) -> u64 {
        self.0
    }
}

impl fmt::Display for ContextVersion {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "c{}", self.0)
    }
}

/// Immutable 32-byte SHA-256 dependency/content digest.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct DepDigest([u8; 32]);

impl DepDigest {
    pub const fn from_bytes(bytes: [u8; 32]) -> Self {
        Self(bytes)
    }

    pub fn sha256_of(data: &[u8]) -> Self {
        Self(sha256_bytes(data))
    }

    pub const fn as_bytes(&self) -> &[u8; 32] {
        &self.0
    }

    pub fn to_hex(&self) -> String {
        format_hex(&self.0)
    }
}

impl fmt::Display for DepDigest {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.to_hex())
    }
}

/// Mandatory, immutable version stamp attached to every unit-scoped diagnostic
/// batch and progress record (and future goal snapshots when added).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct VersionStamp {
    unit: UnitId,
    source: SourceVersion,
    context: ContextVersion,
    deps: DepDigest,
}

impl VersionStamp {
    pub const fn new(
        unit: UnitId,
        source: SourceVersion,
        context: ContextVersion,
        deps: DepDigest,
    ) -> Self {
        Self {
            unit,
            source,
            context,
            deps,
        }
    }

    pub fn unit(&self) -> &UnitId {
        &self.unit
    }

    pub const fn source(&self) -> SourceVersion {
        self.source
    }

    pub const fn context(&self) -> ContextVersion {
        self.context
    }

    pub const fn deps(&self) -> DepDigest {
        self.deps
    }
}

/// Wrapper binding a value permanently to its [`VersionStamp`] at the type level.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Versioned<T> {
    stamp: VersionStamp,
    value: T,
}

impl<T> Versioned<T> {
    pub const fn new(stamp: VersionStamp, value: T) -> Self {
        Self { stamp, value }
    }

    pub fn stamp(&self) -> &VersionStamp {
        &self.stamp
    }

    pub fn value(&self) -> &T {
        &self.value
    }

    pub fn map<U>(self, f: impl FnOnce(T) -> U) -> Versioned<U> {
        Versioned {
            stamp: self.stamp,
            value: f(self.value),
        }
    }
}

/// Result of comparing a candidate [`VersionStamp`] against the current unit stamp.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum VersionAdmission {
    Current,
    Stale,
    Future,
}

/// Typed errors returned by version mapping and Layer-2 admission checks.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum VersionError {
    UnitMismatch {
        expected: UnitId,
        found: UnitId,
    },
    NonPositiveLspVersion {
        found: i64,
    },
    NonMonotonicLspVersion {
        previous: i64,
        found: i64,
    },
    NonMonotonicContext {
        previous: ContextVersion,
        found: ContextVersion,
    },
    NonMonotonicUnitSource {
        unit: UnitId,
        previous: SourceVersion,
        found: SourceVersion,
    },
    EmptyUnitSet,
    FutureLspVersion {
        found: i64,
        current: Option<i64>,
    },
    FutureGeneration {
        found: u64,
        current: u64,
    },
    FutureStamp {
        unit: UnitId,
        found_source: SourceVersion,
        current_source: SourceVersion,
        found_context: ContextVersion,
        current_context: ContextVersion,
    },
    UnknownUnit {
        unit: UnitId,
    },
    NoActiveVersion,
}

impl fmt::Display for VersionError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::UnitMismatch { expected, found } => {
                write!(
                    f,
                    "version stamp unit mismatch: expected '{expected}', found '{found}'"
                )
            }
            Self::NonPositiveLspVersion { found } => {
                write!(f, "LSP document version must be positive, found {found}")
            }
            Self::NonMonotonicLspVersion { previous, found } => {
                write!(
                    f,
                    "LSP document version must strictly increase: previous {previous}, found {found}"
                )
            }
            Self::NonMonotonicContext { previous, found } => {
                write!(f, "context version regressed from {previous} to {found}")
            }
            Self::NonMonotonicUnitSource {
                unit,
                previous,
                found,
            } => {
                write!(
                    f,
                    "unit '{unit}' source version regressed from {previous} to {found}"
                )
            }
            Self::EmptyUnitSet => f.write_str("LSP version entry must contain at least one unit"),
            Self::FutureLspVersion { found, current } => {
                write!(
                    f,
                    "future LSP version {found} exceeds current version {current:?}"
                )
            }
            Self::FutureGeneration { found, current } => {
                write!(
                    f,
                    "future session generation {found} exceeds current generation {current}"
                )
            }
            Self::FutureStamp {
                unit,
                found_source,
                current_source,
                found_context,
                current_context,
            } => {
                write!(
                    f,
                    "future version stamp for unit '{unit}': found ({found_source}, {found_context}), current ({current_source}, {current_context})"
                )
            }
            Self::UnknownUnit { unit } => write!(f, "unit '{unit}' not present in current version"),
            Self::NoActiveVersion => f.write_str("no active LSP document version recorded"),
        }
    }
}

impl std::error::Error for VersionError {}

/// Compares a candidate [`VersionStamp`] against the current unit stamp.
pub fn admit_version(
    stamp: &VersionStamp,
    current: &VersionStamp,
) -> Result<VersionAdmission, VersionError> {
    if stamp.unit() != current.unit() {
        return Err(VersionError::UnitMismatch {
            expected: current.unit().clone(),
            found: stamp.unit().clone(),
        });
    }
    if stamp.source() > current.source() || stamp.context() > current.context() {
        return Ok(VersionAdmission::Future);
    }
    if stamp.source() == current.source()
        && stamp.context() == current.context()
        && stamp.deps() == current.deps()
    {
        return Ok(VersionAdmission::Current);
    }
    Ok(VersionAdmission::Stale)
}

/// Snapshot of unit source versions mapped to one virtual-module LSP version.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LspVersionEntry {
    lsp_version: i64,
    context: ContextVersion,
    deps: DepDigest,
    unit_sources: BTreeMap<UnitId, SourceVersion>,
}

impl LspVersionEntry {
    pub const fn lsp_version(&self) -> i64 {
        self.lsp_version
    }

    pub const fn context(&self) -> ContextVersion {
        self.context
    }

    pub const fn deps(&self) -> DepDigest {
        self.deps
    }

    pub fn unit_sources(&self) -> &BTreeMap<UnitId, SourceVersion> {
        &self.unit_sources
    }

    pub fn unit_stamp(&self, unit: &UnitId) -> Option<VersionStamp> {
        self.unit_sources
            .get(unit)
            .map(|&src| VersionStamp::new(unit.clone(), src, self.context, self.deps))
    }
}

/// Monotonic mapping between virtual-module LSP versions and per-unit
/// [`SourceVersion`]s. Cleared whenever the underlying server session restarts,
/// while preserving `restart_floor_lsp_version` so post-crash notifications from
/// the prior incarnation are dropped as stale rather than rejected as future.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct LspVersionMap {
    generation: u64,
    latest_lsp_version: Option<i64>,
    restart_floor_lsp_version: Option<i64>,
    entries: BTreeMap<i64, LspVersionEntry>,
}

impl LspVersionMap {
    pub fn new() -> Self {
        Self::default()
    }

    pub const fn generation(&self) -> u64 {
        self.generation
    }

    pub const fn latest_lsp_version(&self) -> Option<i64> {
        self.latest_lsp_version
    }

    pub const fn restart_floor_lsp_version(&self) -> Option<i64> {
        self.restart_floor_lsp_version
    }

    pub fn len(&self) -> usize {
        self.entries.len()
    }

    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    /// Records a strictly increasing LSP document version and validates that
    /// `context` and overlapping per-unit source versions never regress.
    ///
    /// After a restart, newly recorded versions must also strictly exceed
    /// `restart_floor_lsp_version` so queued notifications from the prior
    /// incarnation can never be mistaken for the new incarnation.
    pub fn record(
        &mut self,
        lsp_version: i64,
        context: ContextVersion,
        deps: DepDigest,
        unit_sources: BTreeMap<UnitId, SourceVersion>,
    ) -> Result<&LspVersionEntry, VersionError> {
        if lsp_version <= 0 {
            return Err(VersionError::NonPositiveLspVersion { found: lsp_version });
        }
        if unit_sources.is_empty() {
            return Err(VersionError::EmptyUnitSet);
        }
        if let Some(floor) = self.restart_floor_lsp_version
            && lsp_version <= floor
        {
            return Err(VersionError::NonMonotonicLspVersion {
                previous: floor,
                found: lsp_version,
            });
        }
        if let Some(prev_ver) = self.latest_lsp_version {
            if lsp_version <= prev_ver {
                return Err(VersionError::NonMonotonicLspVersion {
                    previous: prev_ver,
                    found: lsp_version,
                });
            }
            if let Some(prev) = self.entries.get(&prev_ver) {
                if context < prev.context {
                    return Err(VersionError::NonMonotonicContext {
                        previous: prev.context,
                        found: context,
                    });
                }
                for (unit, &src) in &unit_sources {
                    if let Some(&prev_src) = prev.unit_sources.get(unit)
                        && src < prev_src
                    {
                        return Err(VersionError::NonMonotonicUnitSource {
                            unit: unit.clone(),
                            previous: prev_src,
                            found: src,
                        });
                    }
                }
            }
        }
        let entry = LspVersionEntry {
            lsp_version,
            context,
            deps,
            unit_sources,
        };
        self.entries.insert(lsp_version, entry);
        self.latest_lsp_version = Some(lsp_version);
        while self.entries.len() > MAX_VERSION_MAP_ENTRIES {
            let Some(&oldest) = self.entries.keys().next() else {
                break;
            };
            if Some(oldest) == self.latest_lsp_version {
                break;
            }
            self.entries.remove(&oldest);
        }
        Ok(self.entries.get(&lsp_version).expect("just inserted"))
    }

    pub fn lookup(&self, lsp_version: i64) -> Option<&LspVersionEntry> {
        self.entries.get(&lsp_version)
    }

    pub fn current_entry(&self) -> Option<&LspVersionEntry> {
        self.latest_lsp_version.and_then(|v| self.entries.get(&v))
    }

    pub fn unit_stamp(&self, lsp_version: i64, unit: &UnitId) -> Option<VersionStamp> {
        self.entries.get(&lsp_version)?.unit_stamp(unit)
    }

    pub fn current_unit_stamp(&self, unit: &UnitId) -> Option<VersionStamp> {
        self.current_entry()?.unit_stamp(unit)
    }

    /// Clears all LSP version mappings on session restart, records the last
    /// known version as `restart_floor_lsp_version`, and advances the session
    /// generation counter.
    pub fn clear_on_restart(&mut self) {
        if let Some(latest) = self.latest_lsp_version {
            self.restart_floor_lsp_version = Some(
                self.restart_floor_lsp_version
                    .map_or(latest, |prev| prev.max(latest)),
            );
        }
        self.entries.clear();
        self.latest_lsp_version = None;
        self.generation = self.generation.saturating_add(1);
    }
}

/// Non-error outcome of a Layer-2 version admission check.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum FilterDecision {
    Admit,
    DroppedStale {
        found: i64,
        current: i64,
    },
    DroppedStaleGeneration {
        found_generation: u64,
        current_generation: u64,
    },
    DroppedMissingVersion,
}

/// Monotonic counters tracking Layer-2 admissions, stale drops, and future rejections.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct FilterStats {
    admitted_notifications: u64,
    dropped_stale_notifications: u64,
    dropped_missing_version_notifications: u64,
    rejected_future_notifications: u64,
    admitted_responses: u64,
    dropped_stale_responses: u64,
    rejected_future_responses: u64,
    restarts: u64,
}

impl FilterStats {
    pub const fn admitted_notifications(&self) -> u64 {
        self.admitted_notifications
    }

    pub const fn dropped_stale_notifications(&self) -> u64 {
        self.dropped_stale_notifications
    }

    pub const fn dropped_missing_version_notifications(&self) -> u64 {
        self.dropped_missing_version_notifications
    }

    pub const fn rejected_future_notifications(&self) -> u64 {
        self.rejected_future_notifications
    }

    pub const fn admitted_responses(&self) -> u64 {
        self.admitted_responses
    }

    pub const fn dropped_stale_responses(&self) -> u64 {
        self.dropped_stale_responses
    }

    pub const fn rejected_future_responses(&self) -> u64 {
        self.rejected_future_responses
    }

    pub const fn restarts(&self) -> u64 {
        self.restarts
    }
}

/// Layer-2 version filter gating both server notifications and request responses.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct VersionFilter {
    map: LspVersionMap,
    stats: FilterStats,
}

impl VersionFilter {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn map(&self) -> &LspVersionMap {
        &self.map
    }

    pub fn stats(&self) -> &FilterStats {
        &self.stats
    }

    pub const fn generation(&self) -> u64 {
        self.map.generation()
    }

    pub const fn latest_lsp_version(&self) -> Option<i64> {
        self.map.latest_lsp_version()
    }

    pub fn record_edit(
        &mut self,
        lsp_version: i64,
        context: ContextVersion,
        deps: DepDigest,
        unit_sources: BTreeMap<UnitId, SourceVersion>,
    ) -> Result<&LspVersionEntry, VersionError> {
        self.map.record(lsp_version, context, deps, unit_sources)
    }

    pub fn reset_for_restart(&mut self) {
        self.map.clear_on_restart();
        self.stats.restarts = self.stats.restarts.saturating_add(1);
    }

    /// Validates an inbound notification (`publishDiagnostics`, `$/lean/fileProgress`).
    ///
    /// - Missing `version` (`None`) is dropped and counted, never displayed.
    /// - Version older than current — or `<= restart_floor_lsp_version` after a
    ///   restart clears the active version — is dropped and counted.
    /// - Version greater than current (or greater than the restart floor, or
    ///   before any edit) is an internal error and never displayed.
    pub fn check_notification_version(
        &mut self,
        version: Option<i64>,
    ) -> Result<FilterDecision, VersionError> {
        let Some(found) = version else {
            self.stats.dropped_missing_version_notifications += 1;
            return Ok(FilterDecision::DroppedMissingVersion);
        };
        let Some(current) = self.map.latest_lsp_version() else {
            if let Some(floor) = self.map.restart_floor_lsp_version() {
                if found <= floor {
                    self.stats.dropped_stale_notifications += 1;
                    return Ok(FilterDecision::DroppedStale {
                        found,
                        current: floor,
                    });
                }
                self.stats.rejected_future_notifications += 1;
                return Err(VersionError::FutureLspVersion {
                    found,
                    current: Some(floor),
                });
            }
            self.stats.rejected_future_notifications += 1;
            return Err(VersionError::FutureLspVersion {
                found,
                current: None,
            });
        };
        if found > current {
            self.stats.rejected_future_notifications += 1;
            return Err(VersionError::FutureLspVersion {
                found,
                current: Some(current),
            });
        }
        if found < current {
            self.stats.dropped_stale_notifications += 1;
            return Ok(FilterDecision::DroppedStale { found, current });
        }
        self.stats.admitted_notifications += 1;
        Ok(FilterDecision::Admit)
    }

    /// Validates a response whose `(issued_lsp_version, issued_generation)` was
    /// captured when the request was sent.
    pub fn check_response_version(
        &mut self,
        issued_lsp_version: i64,
        issued_generation: u64,
    ) -> Result<FilterDecision, VersionError> {
        let cur_gen = self.map.generation();
        if issued_generation > cur_gen {
            self.stats.rejected_future_responses += 1;
            return Err(VersionError::FutureGeneration {
                found: issued_generation,
                current: cur_gen,
            });
        }
        if issued_generation < cur_gen {
            self.stats.dropped_stale_responses += 1;
            return Ok(FilterDecision::DroppedStaleGeneration {
                found_generation: issued_generation,
                current_generation: cur_gen,
            });
        }
        let Some(current) = self.map.latest_lsp_version() else {
            self.stats.rejected_future_responses += 1;
            return Err(VersionError::FutureLspVersion {
                found: issued_lsp_version,
                current: None,
            });
        };
        if issued_lsp_version > current {
            self.stats.rejected_future_responses += 1;
            return Err(VersionError::FutureLspVersion {
                found: issued_lsp_version,
                current: Some(current),
            });
        }
        if issued_lsp_version < current {
            self.stats.dropped_stale_responses += 1;
            return Ok(FilterDecision::DroppedStale {
                found: issued_lsp_version,
                current,
            });
        }
        self.stats.admitted_responses += 1;
        Ok(FilterDecision::Admit)
    }

    /// Validates a unit-scoped response carrying an explicit [`VersionStamp`].
    ///
    /// Returns `Err(VersionError::FutureStamp)` if the stamp exceeds the current
    /// unit version (never admitted or displayed).
    pub fn check_unit_response(
        &mut self,
        stamp: &VersionStamp,
    ) -> Result<VersionAdmission, VersionError> {
        let Some(entry) = self.map.current_entry() else {
            self.stats.rejected_future_responses += 1;
            return Err(VersionError::NoActiveVersion);
        };
        let Some(current) = entry.unit_stamp(stamp.unit()) else {
            self.stats.dropped_stale_responses += 1;
            return Err(VersionError::UnknownUnit {
                unit: stamp.unit().clone(),
            });
        };
        match admit_version(stamp, &current)? {
            VersionAdmission::Current => {
                self.stats.admitted_responses += 1;
                Ok(VersionAdmission::Current)
            }
            VersionAdmission::Stale => {
                self.stats.dropped_stale_responses += 1;
                Ok(VersionAdmission::Stale)
            }
            VersionAdmission::Future => {
                self.stats.rejected_future_responses += 1;
                Err(VersionError::FutureStamp {
                    unit: stamp.unit().clone(),
                    found_source: stamp.source(),
                    current_source: current.source(),
                    found_context: stamp.context(),
                    current_context: current.context(),
                })
            }
        }
    }

    /// Records a stale response dropped at the `krino-job` transport layer
    /// (for example, `ElabSessionNotice::StaleResponseDropped`).
    pub fn record_transport_stale_drop(&mut self) {
        self.stats.dropped_stale_responses += 1;
    }
}
