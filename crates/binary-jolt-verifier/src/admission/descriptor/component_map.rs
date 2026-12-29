//! The component map of the one scheduled zero-knowledge source, the single trace: its
//! general, advised and BitZ rows and the component ID and schedule record of each commitment
//! site, all generated from the certified manifest and its records. A committed program's join with
//! its static table derives its sites from these records ([`joins`]) until joined-site
//! records come with the joint certificate. Advice records attach with the advised routes
//! and BitZ records with the integer auxiliary commitments.

use binary_jolt_arith::family::planner::PLACEMENT_RULE_VERSION;
use thiserror::Error;

use super::{contains, RegistrationDescriptor, Route, ZkProfile, ZK_BACKEND, ZK_SETS};
use crate::whir::error::WhirError;
use crate::whir::lanes::{
    priced_padding_runs, private_trace_carry, private_trace_mu, private_trace_sheets, CarryMode,
    FinalizerSites, LaneDimensions, LaneRows,
};
use crate::whir::params::{
    schedule_grind_bits, Level, LevelKind, LevelParameters, Queries, Schedule,
};

include!("zk_schedule_generated.rs");

/// The version of the private schedule law that these checks implement.
const ZK_SCHEDULE_VERSION: u32 = 1;

/// A Theorem 4.10 witness `(m, D, B)`.
type Witness = (u64, u64, u64);

/// One private trace row: the opening's variable count `mu`, the fields carried after the
/// trace, its level count and the grinding bits of its closing rounds.
#[derive(Clone, Copy, Debug)]
struct ZkTraceRow {
    log_T: u32,
    mu: u32,
    carry: u64,
    levels: u32,
    closing_g: &'static [u8],
}

/// One commitment site of a row and the component that schedules it.
#[derive(Clone, Copy, Debug)]
struct ZkSite {
    log_T: u32,
    level: u32,
    component: u8,
    record: ZkLevel,
}

/// A record's identity: its set, trace exponent and level, the role being the trace.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct ZkRecordId {
    set: u8,
    log_T: u32,
    level: u32,
}

/// How a level's domain follows from the one before: the rate exponent `d - c` of level 0
/// or the shrink of the domain bits at a transition.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ZkEntry {
    Rate(u32),
    Shrink(u32),
}

/// A site's schedule record: its identity, entry, neighbours, admitted hash suites and
/// placement and schedule versions; then fold rounds `k`, row bits `c`, domain bits `d`,
/// the starting agreement of a Johnson level, the grinding bits of its entry phases in
/// event order (level 0's padding runs among them), query grinding and count, whether it
/// opens every leaf, the fold grinding bits and witnesses, and the lanes of a private level.
#[derive(Clone, Copy, Debug)]
struct ZkLevel {
    id: ZkRecordId,
    entry: ZkEntry,
    predecessor: Option<ZkRecordId>,
    successor: Option<ZkRecordId>,
    suites: &'static [u16],
    placement: u32,
    schedule: u32,
    kind: LevelKind,
    k: u32,
    c: u32,
    d: u32,
    #[expect(dead_code, reason = "the body reader consumes the schedule records")]
    a0: Option<u64>,
    ge: &'static [u8],
    gq: u8,
    q: u64,
    all: bool,
    gf: &'static [u8],
    #[expect(dead_code, reason = "the body reader consumes the schedule records")]
    mca: &'static [Witness],
    lanes: Option<ZkLanes>,
}

impl ZkLevel {
    /// The record's `(k, c, d)` and queries in the opening's types, unless one does not fit.
    fn geometry(&self) -> Option<(usize, usize, usize, Queries)> {
        let size = |value: u32| usize::try_from(value).ok();
        let queries = if self.all {
            Some(Queries::All)
        } else {
            u32::try_from(self.q).ok().map(Queries::Count)
        };
        Some((size(self.k)?, size(self.c)?, size(self.d)?, queries?))
    }
}

/// The lane layout of a private level; the last level also draws the affine base pair.
#[derive(Clone, Copy, Debug)]
struct ZkLanes {
    carry: u64,
    a_used: u64,
    m: u64,
    p: u64,
    b: u64,
    r: u64,
    len: u64,
    last: bool,
    base: Option<(u8, Witness)>,
}

/// Why the component map refuses a scheduled zero-knowledge row.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Error)]
pub enum ComponentMapError {
    #[error("two schedule rows for log T = {log_T}")]
    AmbiguousRow { log_T: u32 },
    #[error("no component for log T = {log_T}, level {level}")]
    Absent { log_T: u32, level: u32 },
    #[error("two components for log T = {log_T}, level {level}")]
    Ambiguous { log_T: u32, level: u32 },
    #[error("the component for log T = {log_T}, level {level} names no scheduled site")]
    Stale { log_T: u32, level: u32 },
    #[error("the record for log T = {log_T}, level {level} is not its site's private level")]
    Incompatible { log_T: u32, level: u32 },
    #[error("component {component} is not the admitted Single set")]
    Ineligible { component: u8 },
}

/// The row at trace exponent `log_T`, or `None` when the schedule has none.
fn row(rows: &[ZkTraceRow], log_T: u32) -> Result<Option<&ZkTraceRow>, ComponentMapError> {
    let mut matching = rows.iter().filter(|row| row.log_T == log_T);
    let row = matching.next();
    match matching.next() {
        Some(_) => Err(ComponentMapError::AmbiguousRow { log_T }),
        None => Ok(row),
    }
}

/// The rows and sites of `mode`'s private trace schedule on `2^sheets` committed sheets
/// ([`private_trace_sheets`]): the one-sheet rows, or those of more sheets.
fn schedule(mode: CarryMode, sheets: u32) -> (&'static [ZkTraceRow], &'static [ZkSite]) {
    match (mode, sheets) {
        (CarryMode::Public, 0) => (ZK_PUBLIC_ROWS, ZK_PUBLIC_SITES),
        (CarryMode::Committed, 0) => (ZK_COMMITTED_ROWS, ZK_COMMITTED_SITES),
        (CarryMode::Advised, 0) => (ZK_ADVISED_ROWS, ZK_ADVISED_SITES),
        (CarryMode::BitzPublic, 0) => (ZK_BITZ_PUBLIC_ROWS, ZK_BITZ_PUBLIC_SITES),
        (CarryMode::BitzCommitted, 0) => (ZK_BITZ_COMMITTED_ROWS, ZK_BITZ_COMMITTED_SITES),
        (CarryMode::Public, _) => (ZK_PUBLIC_SHEETED_ROWS, ZK_PUBLIC_SHEETED_SITES),
        (CarryMode::Committed, _) => (ZK_COMMITTED_SHEETED_ROWS, ZK_COMMITTED_SHEETED_SITES),
        (CarryMode::Advised, _) => (ZK_ADVISED_SHEETED_ROWS, ZK_ADVISED_SHEETED_SITES),
        (CarryMode::BitzPublic, _) => (ZK_BITZ_PUBLIC_SHEETED_ROWS, ZK_BITZ_PUBLIC_SHEETED_SITES),
        (CarryMode::BitzCommitted, _) => (
            ZK_BITZ_COMMITTED_SHEETED_ROWS,
            ZK_BITZ_COMMITTED_SHEETED_SITES,
        ),
    }
}

/// The carry mode of a single on `route` with program modes `program_modes`: a single
/// with advice opens the advised rows, and otherwise the program kind picks the rows, the
/// BitZ rows when `bitz`.
pub(super) fn carry_mode(route: Route, program_modes: u8, bitz: bool) -> CarryMode {
    match (route == Route::SingleAdvice, program_modes == 1, bitz) {
        (true, _, _) => CarryMode::Advised,
        (false, true, false) => CarryMode::Public,
        (false, false, false) => CarryMode::Committed,
        (false, true, true) => CarryMode::BitzPublic,
        (false, false, true) => CarryMode::BitzCommitted,
    }
}

/// Whether `mode`'s schedule on `2^sheets` sheets has a row for every trace exponent of
/// `trace_bits` (one bit per `log T`) under hash suite `suite`, after checking the map for
/// `set`.
pub(super) fn covers(
    (mode, sheets): (CarryMode, u32),
    set: u8,
    suite: u16,
    trace_bits: u64,
) -> Result<bool, ComponentMapError> {
    let tables = schedule(mode, sheets);
    check(tables, (mode, sheets), set, suite, trace_bits)
}

/// Whether a committed row can derive its join's sites from the trace schedule at every
/// trace exponent of `trace_bits`: level 0 folds [`Schedule::PRIVATE_STATIC_K`], and a
/// later level's entry gives the tail's (`specs/zk-whir.md`, "Joint entrance").
#[cfg(any(test, feature = "test-utils"))]
pub(super) fn joins(mode: CarryMode, trace_bits: u64) -> bool {
    let (rows, sites) = schedule(mode, 0);
    let mut requested = (0..u64::BITS).filter(|bit| trace_bits >> bit & 1 == 1);
    requested.all(|log_T| {
        let width = |s: &ZkSite| usize::try_from(s.record.k) == Ok(Schedule::PRIVATE_STATIC_K);
        let first = |s: &&ZkSite| (s.log_T, s.level) == (log_T, 0);
        let levels = rows.iter().any(|row| row.log_T == log_T && row.levels >= 2);
        levels && sites.iter().find(first).is_some_and(width)
    })
}

impl RegistrationDescriptor {
    /// The private trace schedule that this admitted zero-knowledge row opens at trace
    /// exponent `log_T` on `2^log_sheets` committed sheets, in the form the opening
    /// consumes: each level's geometry and query, fold and batch difficulties, the closing
    /// difficulties, level 0's carry, its finalizer ([`Schedule::finalizer_sites`]), `η`
    /// (bridge) and entry difficulties, and the base difficulty
    /// ([`Schedule::base_grind_bits`]). It leaves the fold witnesses and the resource fields
    /// unread. A placement on more sheets than [`private_trace_sheets`] prices is missing.
    pub fn private_trace_schedule(
        &self,
        log_T: u32,
        log_sheets: u32,
    ) -> Result<Schedule, WhirError> {
        let fields = &self.fields;
        let set = u8::try_from(fields.parameter_set).ok();
        let log_rows = usize::try_from(log_T).unwrap_or(usize::MAX);
        let missing = WhirError::MissingParameters {
            log_rows: log_rows.saturating_add(log_sheets as usize),
            parameter_set: set.unwrap_or(u8::MAX),
        };
        // The row admits the exponent, and the map schedules it for the row's set and suite.
        let route = self
            .route
            .filter(|r| matches!(r, Route::Single | Route::SingleAdvice));
        let bitz = fields.bitz();
        let mode = carry_mode(route.unwrap_or(Route::Single), fields.program_modes, bitz);
        let sheets = private_trace_sheets(log_T, log_sheets);
        let (rows, sites) = schedule(mode, sheets.unwrap_or_default());
        let admitted = fields.commitment_backend == ZK_BACKEND
            && route.is_some()
            && contains(fields.sizes.trace_bits, log_rows);
        let covered =
            |set, sheets| covers((mode, sheets), set, fields.hash_suite, 1 << log_T) == Ok(true);
        let row = set
            .zip(sheets)
            .filter(|&(set, sheets)| admitted && covered(set, sheets))
            .and_then(|_| row(rows, log_T).ok().flatten())
            .ok_or(missing)?;
        let record = |level| {
            let site = sites.iter().find(|s| (s.log_T, s.level) == (log_T, level));
            site.map(|site| &site.record)
        };
        let invalid = |level| WhirError::InvalidSchedule { level };
        let size = |value: u64, level| usize::try_from(value).map_err(|_| invalid(level));
        let mut levels = Vec::new();
        for (level, index) in (0..row.levels).zip(0_usize..) {
            let this = record(level).ok_or(invalid(index))?;
            // A later level's entry is its zero-bit samples and then its batch site.
            let next_batch_bits = match record(level + 1).map(|next| next.ge) {
                None => 0,
                Some(&[0, bits]) => bits,
                Some(_) => return Err(invalid(index + 1)),
            };
            let (k, c, d, queries) = this.geometry().ok_or(invalid(index))?;
            let level = LevelParameters {
                k,
                c,
                d,
                queries,
                grind_bits: schedule_grind_bits(this.gq)?,
                fold_bits: this.gf,
                next_batch_bits,
            };
            levels.push((this.kind, level));
        }
        // Level 0's entry sites are its samples, a site for each padding run that draws, in
        // the order of the priced runs, then the joint weights, `δ`, `η` (the opening's
        // bridge) and the entry.
        let last = row.levels.checked_sub(1).and_then(record);
        let base = last.and_then(|last| last.lanes?.base);
        let ge = record(0).map(|first| first.ge).unwrap_or_default();
        let (&[0, ref padding @ .., joint, delta, bridge, entry], Some((base, _))) = (ge, base)
        else {
            return Err(invalid(0));
        };
        let mu = levels.first().map(|(_, level)| level.k + level.c);
        let runs = mu
            .and_then(|mu| priced_padding_runs((log_T, sheets?), u32::try_from(mu).ok()?, mode))
            .ok_or(invalid(0))?;
        let mut finalizer = FinalizerSites {
            joint: schedule_grind_bits(joint)?,
            delta: schedule_grind_bits(delta)?,
            ..FinalizerSites::default()
        };
        let drawing = runs.iter().filter(|(_, run)| run.draws() > 0);
        if drawing.clone().count() != padding.len() {
            return Err(invalid(0));
        }
        for ((advice, run), &bits) in drawing.zip(padding) {
            *finalizer.padding_mut(run, *advice) = schedule_grind_bits(bits)?;
        }
        Schedule::private_trace(
            size(row.mu.into(), 0)?,
            levels.iter().map(|(kind, level)| (*kind, level)),
            row.closing_g,
            size(row.carry, 0)?,
            ([bridge, entry, base], finalizer),
        )
    }
}

/// Every site names an existing level of a unique row through a Single component equal to
/// `set`, at most once, and every level of every row has a site whose record [`follows`]
/// the level before it.
fn check(
    (rows, sites): (&[ZkTraceRow], &[ZkSite]),
    mode: (CarryMode, u32),
    set: u8,
    suite: u16,
    trace_bits: u64,
) -> Result<bool, ComponentMapError> {
    if set != ZK_SCHEDULED_SET {
        return Ok(false);
    }
    for site in sites {
        let (log_T, level) = (site.log_T, site.level);
        if site.component != set || !ZK_SETS.contains(&(site.component, ZkProfile::Single)) {
            return Err(ComponentMapError::Ineligible {
                component: site.component,
            });
        }
        if row(rows, log_T)?.is_none_or(|row| level >= row.levels) {
            return Err(ComponentMapError::Stale { log_T, level });
        }
        let same = |other: &&ZkSite| (other.log_T, other.level) == (log_T, level);
        if sites.iter().filter(same).count() > 1 {
            return Err(ComponentMapError::Ambiguous { log_T, level });
        }
    }
    for row in rows {
        let log_T = row.log_T;
        let incompatible = |level| ComponentMapError::Incompatible { log_T, level };
        let mut records = Vec::new();
        for level in 0..row.levels.max(1) {
            let site = sites.iter().find(|s| (s.log_T, s.level) == (log_T, level));
            let site = site.ok_or(ComponentMapError::Absent { log_T, level })?;
            if !follows((row, mode), records.last().copied(), site, suite) {
                return Err(incompatible(level));
            }
            records.push(&site.record);
        }
        private_layout(row, &records).map_err(incompatible)?;
    }
    let mut requested = (0..u64::BITS).filter(|bit| trace_bits >> bit & 1 == 1);
    Ok(requested.all(|log_T| rows.iter().any(|row| row.log_T == log_T)))
}

/// The record of `site` names its site and its neighbours, admits `suite` and the current
/// versions, and has lanes in the layout of its stored carry, with `last` and the base pair
/// on the row's last level only. Level 0 opens the `mu` variables and carries the fields
/// of its trace exponent and carry mode at the set's rate, on the rows of its sheets; each
/// later level shrinks the domain by the set's shrink.
fn follows(
    (row, (mode, sheets)): (&ZkTraceRow, (CarryMode, u32)),
    previous: Option<&ZkLevel>,
    site: &ZkSite,
    suite: u16,
) -> bool {
    let (record, level) = (&site.record, site.level);
    let last = level + 1 == row.levels;
    let id = |level| ZkRecordId {
        set: site.component,
        log_T: site.log_T,
        level,
    };
    let (rate, shrink) = ZK_RATES;
    let (k, c, d) = (record.k, record.c, record.d);
    let bound = record.id == id(level)
        && record.predecessor == level.checked_sub(1).map(id)
        && record.successor == (!last).then(|| id(level + 1))
        && record.suites.contains(&suite)
        && record.placement == PLACEMENT_RULE_VERSION
        && record.schedule == ZK_SCHEDULE_VERSION
        && record.lanes.is_some_and(|lanes| {
            lanes.last == last && lanes.base.is_some() == last && laid_out(record, &lanes)
        });
    bound
        && match previous {
            None => {
                record.entry == ZkEntry::Rate(rate)
                    && d.checked_sub(c) == Some(rate)
                    && k + c == row.mu
                    && Some(row.mu) == row.log_T.checked_add(sheets).map(private_trace_mu)
                    && private_trace_carry(row.log_T, mode) == Some(row.carry)
            }
            Some(p) => {
                record.entry == ZkEntry::Shrink(shrink) && p.d.checked_sub(d) == Some(shrink)
            }
        }
}

/// Whether `lanes` are the verifier's lane layout of their carry at the record's `(k, c, q)`.
fn laid_out(record: &ZkLevel, lanes: &ZkLanes) -> bool {
    let size = |value: u64| usize::try_from(value).ok();
    let law = || {
        let (k, c) = (size(record.k.into())?, size(record.c.into())?);
        LaneRows::new(k, c, size(lanes.carry)?, size(record.q)?, lanes.last)
    };
    law().is_some_and(|rows| {
        [lanes.a_used, lanes.m, lanes.p, lanes.b, lanes.r, lanes.len].map(size)
            == [
                rows.a_used,
                rows.m,
                rows.p,
                rows.b,
                rows.r,
                rows.coefficients,
            ]
            .map(Some)
    })
}

/// The private schedule checks of the opening ([`LaneDimensions::private`]) over the
/// geometry of `records`, the levels of `row` in order, from the row's carry: each record's
/// stored carry is the one they derive. The level that fails, if one does.
fn private_layout(row: &ZkTraceRow, records: &[&ZkLevel]) -> Result<(), u32> {
    let mut levels = Vec::new();
    for (level, record) in (0_u32..).zip(records) {
        let Some((k, c, d, queries)) = record.geometry() else {
            return Err(level);
        };
        // The checks read the geometry alone.
        levels.push(Level {
            kind: record.kind,
            k,
            c,
            d,
            queries,
            grind_bits: None,
            fold_grind_bits: Vec::new(),
            next_batch_grind_bits: None,
            leaf_bytes: 0,
        });
    }
    let carry = usize::try_from(row.carry).map_err(|_| 0_u32)?;
    let lanes = LaneDimensions::private(&levels, carry).map_err(|error| {
        let WhirError::InvalidSchedule { level } = error else {
            return 0;
        };
        u32::try_from(level).unwrap_or(u32::MAX)
    })?;
    for ((level, record), lanes) in (0_u32..).zip(records).zip(&lanes) {
        let stored = record.lanes.map(|stored| stored.carry);
        if stored != u64::try_from(lanes.carry()).ok() {
            return Err(level);
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests;
