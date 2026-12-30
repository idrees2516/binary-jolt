//! Exact bytes-first schedule search over the geometry and agreement grid.

use std::cmp::Reverse;
use std::collections::{BTreeMap, HashMap};
use std::sync::Arc;

use binary_jolt_arith::LOG_T_MAX;
use binary_jolt_verifier::grinding::policy::DEFAULT_MAX_BITS;
use binary_jolt_verifier::whir::lanes::{
    private_trace_carry, private_trace_sheets, CarryMode, PRICED_LOG_SHEETS,
};
use binary_jolt_verifier::whir::params::LevelKind;
use binary_jolt_verifier::whir::params::{ParameterSet, MAX_DOMAIN_VARIABLES};
use num::bigint::BigUint;
use num::One;
use rayon::prelude::*;
use std::ops::RangeInclusive;
use thiserror::Error;

use crate::candidates::Candidates;
use crate::cost::{Wire, MAX_BITS, STATIC_ROW_EXPONENTS, TRACE_EXPONENTS};
use crate::exact::{Bytes, Dyadic};
use crate::geometry::{level0_layout, successors, Shape, LEAF_WIDTH_MAX};
use crate::levels::{level_options, Body, Kinds};
use crate::phases::{
    entry_cost, entry_phases, fixed_part, Phase, Site, COMMIT_SAMPLE_ERROR_BITS,
    SAMPLED_SNAPSHOT_FROM,
};
use crate::row::{Role, Row, RowId};
/// Snapshot exponents `s`.
pub const SNAPSHOT_EXPONENTS: RangeInclusive<u32> = 3..=29;

/// Bytes first, with total difficulty bits as the tie breaker.
#[derive(Clone, Copy, Default, PartialEq, Eq, PartialOrd, Ord, Debug)]
struct Score(Bytes, u64);

impl Score {
    fn plus(self, bytes: Bytes, bits: u64) -> Self {
        Self(self.0 + bytes, self.1 + bits)
    }
}

type Path = Option<Arc<PathLevel>>;

struct PathLevel {
    body: Arc<Body>,
    previous: Path,
}

#[derive(Clone, Default)]
struct Prefix {
    score: Score,
    path: Path,
}

/// Prefixes by the last level's `(Q, E)`: its position count and, on a private level, the
/// fields it carries into the next (zero on a clear level).
type ByQueries = BTreeMap<(u64, u64), Prefix>;
type Pending = BTreeMap<(Reverse<u32>, Shape, usize), ByQueries>;

pub(crate) struct LevelCaps {
    pub site: u32,
    pub positions: u32,
}

pub(crate) fn level_caps(id: RowId, index: usize, max_bits: u32) -> LevelCaps {
    let (RowId::Trace { t, .. } | RowId::Private { t, .. }) = id else {
        return LevelCaps {
            site: max_bits,
            positions: max_bits,
        };
    };
    let i = u32::try_from(index).unwrap_or(u32::MAX);
    let site = DEFAULT_MAX_BITS
        .saturating_sub(i.saturating_mul(2))
        .min(t.saturating_sub(4).max(12))
        .min(max_bits);
    let positions = match index {
        1 => site.min(16),
        2 => site.min(14),
        3 => site.min(12),
        _ => site,
    };
    LevelCaps { site, positions }
}

#[derive(Clone, Copy)]
struct Search {
    id: RowId,
    cap: u32,
    kinds0: Kinds,
    step: u32,
    reset_rate: Option<u32>,
    /// The fields level 0 of a private row carries.
    private: Option<u64>,
}

impl Search {
    fn wire(self) -> Wire {
        Wire::of(self.private.is_some())
    }

    /// Whether `(score, path)` ranks before `old`: by score and, on a private row, then by
    /// the numeric fields of its levels in order.
    fn before(self, score: Score, path: &Path, old: &Prefix) -> bool {
        score < old.score
            || self.private.is_some() && score == old.score && fields(path) < fields(&old.path)
    }

    fn keep(self, out: &mut ByQueries, key: (u64, u64), score: Score, path: impl FnOnce() -> Path) {
        let old = out.get(&key);
        if old.is_some_and(|old| score > old.score || score == old.score && self.private.is_none())
        {
            return;
        }
        let path = path();
        if old.is_none_or(|old| self.before(score, &path, old)) {
            let _ = out.insert(key, Prefix { score, path });
        }
    }

    fn entry(
        self,
        body: &Body,
        index: usize,
        cap: u32,
        prefix: &[((u64, u64), Prefix)],
    ) -> Option<Prefix> {
        let first = index == 0;
        let mut best: Option<Prefix> = None;
        let previous = prefix.iter().map(|((q, _), p)| (Some(*q), p.clone()));
        let first_entry = first.then(|| (None, Prefix::default()));
        for (q, p) in first_entry.into_iter().chain(previous) {
            let (phases, samples) = entry_phases(&body.level, index, q, self.id);
            if first && self.id.role() == Role::Snapshot {
                let ceiling = Dyadic::new(BigUint::one(), COMMIT_SAMPLE_ERROR_BITS);
                if phases
                    .iter()
                    .any(|p| p.site == Site::CommitSamples && p.error > ceiling)
                {
                    continue;
                }
            }
            if phases.iter().any(|p| p.bits > cap) {
                // Later entry difficulty is nondecreasing in the previous query count.
                break;
            }
            let Some((_, bytes)) = entry_cost(&phases, samples, index, self.wire()) else {
                continue;
            };
            let score = p.score.plus(bytes, bit_sum(&phases));
            if best
                .as_ref()
                .is_none_or(|best| self.before(score, &p.path, best))
            {
                best = Some(Prefix {
                    score,
                    path: p.path,
                });
            }
        }
        best
    }

    /// The best prefixes through a level of `shape`; on a private row, `last` selects the
    /// closing level's lanes and base pair.
    fn at_shape(self, shape: Shape, index: usize, incoming: ByQueries, last: bool) -> ByQueries {
        let first = index == 0;
        let caps = level_caps(self.id, index, self.cap);
        // A shorter/equal prefix with fewer queries and no more carried fields stays
        // shorter/equal through any next entry. Only the batching loss depends on the
        // previous query count. A private tie stays for the field rule.
        let mut least: Vec<(u64, Score)> = Vec::new();
        let ties = self.private.is_some();
        let prefix: Vec<_> = incoming
            .into_iter()
            .filter(|((_, e), p)| {
                if least
                    .iter()
                    .any(|&(le, ls)| le <= *e && (ls < p.score || ls == p.score && !ties))
                {
                    return false;
                }
                least.push((*e, p.score));
                true
            })
            .collect();
        let (k, c, d) = shape;
        let kinds = match (first, self.private) {
            (true, _) => self.kinds0,
            (false, None) => Role::Trace.kinds0(),
            (false, Some(_)) => Kinds::Only(LevelKind::Johnson),
        };
        let mut carries: Vec<u64> = prefix.iter().map(|((_, e), _)| *e).collect();
        carries.sort_unstable();
        carries.dedup();
        if first {
            carries = vec![self.private.unwrap_or(0)];
        }
        let mut out = ByQueries::new();
        for carry in carries {
            let group: Vec<_> = prefix
                .iter()
                .filter(|((_, e), _)| first || *e == carry)
                .cloned()
                .collect();
            let private = self.private.map(|_| (carry, last));
            let mut entries: HashMap<_, Option<Prefix>> = HashMap::new();
            for body in level_options(k, c, d, kinds, private) {
                let v = &body.level;
                if v.gq > caps.positions || v.sites().any(|g| g > caps.site) {
                    continue;
                }
                let prefix = entries
                    .entry((v.kind, v.entry_list(), v.prefix()))
                    .or_insert_with(|| self.entry(&body, index, caps.site, &group));
                let Some(prefix) = prefix else { continue };
                // A later level's root and count word.
                let overhead = if first { 0 } else { 32 + self.wire().count() };
                let score = prefix
                    .score
                    .plus(body.bytes + Bytes::whole(overhead), v.bits());
                self.keep(&mut out, (v.q, v.extra()), score, || {
                    Some(Arc::new(PathLevel {
                        body,
                        previous: prefix.path.clone(),
                    }))
                });
            }
        }
        out
    }

    fn best(self, roots: &[Shape]) -> Option<(Score, Path)> {
        let key = |shape: Shape, index| (Reverse(shape.1), shape, index);
        let mut pending: Pending = roots
            .iter()
            .map(|&root| (key(root, 0), ByQueries::new()))
            .collect();
        let mut best: Option<Prefix> = None;
        while let Some(((_, shape, index), incoming)) = pending.pop_first() {
            let closing = self
                .private
                .map(|_| self.at_shape(shape, index, incoming.clone(), true));
            let outgoing = self.at_shape(shape, index, incoming, false);
            let (closing_g, _, bytes) = fixed_part(self.id.mu(), &[shape], self.wire());
            let ends = closing.as_ref().unwrap_or(&outgoing).values();
            for p in ends.filter(|_| closing_g.iter().all(|&g| g <= self.cap)) {
                let score = p
                    .score
                    .plus(bytes, closing_g.iter().copied().map(u64::from).sum());
                if best
                    .as_ref()
                    .is_none_or(|old| self.before(score, &p.path, old))
                {
                    best = Some(Prefix {
                        score,
                        path: p.path.clone(),
                    });
                }
            }
            if outgoing.is_empty() {
                continue;
            }
            for next in successors(shape, self.reset_rate.filter(|_| index == 0), self.step) {
                let dest = pending.entry(key(next, index + 1)).or_default();
                for (&key, p) in &outgoing {
                    self.keep(dest, key, p.score, || p.path.clone());
                }
            }
        }
        best.map(|p| (p.score, p.path))
    }
}

/// The numeric fields of a path's levels, from level 0.
fn fields(path: &Path) -> Vec<u64> {
    let mut levels = Vec::new();
    let mut next = path.as_deref();
    while let Some(node) = next {
        levels.push(node.body.level.fields());
        next = node.previous.as_deref();
    }
    levels.into_iter().rev().flatten().collect()
}

fn bit_sum(phases: &[Phase]) -> u64 {
    phases.iter().map(|p| u64::from(p.bits)).sum()
}

/// Find the smallest row over the planner's geometry and agreement grid, with
/// the row policy and per-site maximum. The checked schedule has per-phase error at most 2^-128.
pub fn search_row(id: RowId, max_bits: u32) -> Option<Row> {
    let supported = match id {
        RowId::Trace { t, set } => TRACE_EXPONENTS.contains(&t) && has_row(t, set),
        RowId::Static { b_s } => STATIC_ROW_EXPONENTS.contains(&b_s),
        RowId::Snapshot { s } => SNAPSHOT_EXPONENTS.contains(&s),
        RowId::AuxiliaryPricing { t, rate } => (1..=22).contains(&t) && (9..=10).contains(&rate),
        RowId::Private { .. } => false,
    };
    if max_bits > MAX_BITS || !supported {
        return None;
    }
    let (r0, shrink) = rates(id);
    let (role, mu) = (id.role(), id.mu());
    let kinds0 = match id {
        RowId::Snapshot { s } if s >= SAMPLED_SNAPSHOT_FROM => Kinds::Only(LevelKind::Johnson),
        RowId::Snapshot { .. } => Kinds::Only(LevelKind::Exact),
        _ => role.kinds0(),
    };
    let root = level0_layout(mu, r0);
    let variants: Vec<_> = if role.reset() {
        (1..=3).flat_map(|r| [(Some(r), 1), (Some(r), 2)]).collect()
    } else {
        vec![(None, shrink)]
    };
    let best = variants
        .into_iter()
        .filter_map(|(reset_rate, step)| {
            Search {
                id,
                cap: max_bits,
                kinds0,
                step,
                reset_rate,
                private: None,
            }
            .best(&[root])
        })
        .min_by_key(|(score, _)| *score)?;
    finish(id, max_bits, best)
}

/// The smallest private (zero-knowledge) trace row at logical size `t` on `2^sheets`
/// committed sheets with the carry of `mode` after the trace at level 0, over every root width `3 <= k_0 <= LEAF_WIDTH_MAX`, the
/// geometry and the agreement grid of the first trace set's rate and shrink: every level
/// folds at least three variables, samples fewer positions than it has leaves and sizes
/// its lanes from its queries. Ties in bytes and bits go to the lexicographically least
/// fields.
pub fn search_private_row(t: u32, mode: CarryMode, sheets: u32, keccak: bool) -> Option<Row> {
    let carry = private_trace_carry(t, mode, keccak)?;
    let id = RowId::Private {
        t,
        carry,
        mode,
        sheets,
        keccak,
    };
    let (r0, step) = rates(id);
    let mu = id.mu();
    let roots: Vec<Shape> = (3..=LEAF_WIDTH_MAX.min(mu - 1))
        .map(|k| (k, mu - k, mu - k + r0))
        .filter(|&(_, _, d)| d as usize <= MAX_DOMAIN_VARIABLES)
        .collect();
    let search = Search {
        id,
        cap: DEFAULT_MAX_BITS,
        kinds0: Kinds::Only(LevelKind::Johnson),
        step,
        reset_rate: None,
        private: Some(carry),
    };
    let best = search.best(&roots)?;
    finish(id, DEFAULT_MAX_BITS, best)
}

fn finish(id: RowId, max_bits: u32, (score, path): (Score, Path)) -> Option<Row> {
    let mut levels = Vec::new();
    let mut next = path.as_deref();
    while let Some(node) = next {
        levels.push(Arc::clone(&node.body));
        next = node.previous.as_deref();
    }
    levels.reverse();
    let row = make_row(id, levels)?;
    assert!(row
        .levels
        .iter()
        .all(|body| body.level.well_formed().is_ok()));
    let opening = row.opening_phases(false);
    assert_eq!(score, Score(row.bytes, bit_sum(&opening)));
    assert!(opening
        .iter()
        .chain(&row.commit_phases())
        .all(|p| p.within_target() && p.bits <= max_bits));
    Some(row)
}

/// Whether `set` has a trace-role row at `t`: its level-0 domain fits
/// [`MAX_DOMAIN_VARIABLES`]. Every trace set has a row at every `t`.
pub fn has_row(t: u32, set: ParameterSet) -> bool {
    let (_, _, d) = level0_layout(t + 1, u32::from(set.log_inverse_rate()));
    d as usize <= MAX_DOMAIN_VARIABLES
}

/// Every row of the manifest of `candidates`, in manifest order: trace-role rows by
/// (t, set), statics by `b_s`, snapshots by `s`; or, for the zero-knowledge list, one
/// private trace row per carry mode, sheets and `log T` in `1..=LOG_T_MAX`, without and then
/// with the Keccak pads of an Xkeccak configuration: one sheet
/// at every `log T`, and up to [`PRICED_LOG_SHEETS`] where the one-sheet row's level 0
/// cannot hold them ([`private_trace_sheets`]) and the rows stay within `LOG_T_MAX`.
pub fn jobs(candidates: &Candidates) -> Vec<RowId> {
    if candidates.zk_set().is_some() {
        let (modes, sheets) = (CarryMode::ALL.into_iter(), 0..=PRICED_LOG_SHEETS);
        let pairs = sheets.flat_map(|sheets| modes.clone().map(move |mode| (sheets, mode)));
        let keys = [false, true]
            .into_iter()
            .flat_map(|keccak| pairs.clone().map(move |pair| (pair, keccak)));
        return keys
            .flat_map(|((sheets, mode), keccak)| {
                (1..=u32::from(LOG_T_MAX)).filter_map(move |t| {
                    let priced = t + sheets <= u32::from(LOG_T_MAX);
                    let carry = private_trace_carry(t, mode, keccak)?;
                    let id = RowId::Private {
                        t,
                        carry,
                        mode,
                        sheets,
                        keccak,
                    };
                    (priced && private_trace_sheets(t, sheets) == Some(sheets)).then_some(id)
                })
            })
            .collect();
    }
    let mut out = Vec::new();
    for t in TRACE_EXPONENTS {
        for &set in candidates.sets() {
            if has_row(t, set) {
                out.push(RowId::Trace { t, set });
            }
        }
    }
    out.extend(STATIC_ROW_EXPONENTS.map(|b_s| RowId::Static { b_s }));
    out.extend(SNAPSHOT_EXPONENTS.map(|s| RowId::Snapshot { s }));
    out.extend(
        (1..=22).flat_map(|t| (9..=10).map(move |rate| RowId::AuxiliaryPricing { t, rate })),
    );
    out
}

#[derive(Debug, Error)]
#[error("no schedule within the default grinding class for {0}")]
pub struct NoSchedule(pub RowId);

/// Searches the current rayon pool, largest jobs first, and returns the rows
/// in manifest order. `progress` sees each finished job.
pub fn generate(
    candidates: &Candidates,
    progress: impl Fn(RowId) + Sync,
) -> Result<Vec<Row>, NoSchedule> {
    let ids = jobs(candidates);
    let weight = |id: RowId| match id {
        RowId::Trace { t, .. } | RowId::AuxiliaryPricing { t, .. } | RowId::Private { t, .. } => t,
        RowId::Static { b_s } => b_s + 2,
        RowId::Snapshot { s } => s + 2,
    };
    let mut order: Vec<usize> = (0..ids.len()).collect();
    order.sort_by_key(|&i| Reverse(weight(ids[i])));
    let rows: Result<Vec<(usize, Row)>, NoSchedule> = order
        .par_iter()
        .with_max_len(1)
        .map(|&i| {
            let id = ids[i];
            let row = match id {
                RowId::Private {
                    t,
                    mode,
                    sheets,
                    keccak,
                    ..
                } => search_private_row(t, mode, sheets, keccak),
                _ => search_row(id, DEFAULT_MAX_BITS),
            }
            .ok_or(NoSchedule(id))?;
            progress(id);
            Ok((i, row))
        })
        .collect();
    let mut rows = rows?;
    rows.sort_by_key(|r| r.0);
    Ok(rows.into_iter().map(|r| r.1).collect())
}

/// `(r0, shrink)` of an opening's geometries.
pub(crate) fn rates(id: RowId) -> (u32, u32) {
    match id {
        RowId::Trace { set, .. } => (u32::from(set.log_inverse_rate()), u32::from(set.shrink())),
        RowId::AuxiliaryPricing { rate, .. } => (rate, 1),
        RowId::Private { .. } => (1, 2),
        RowId::Static { .. } => (3, 1),
        RowId::Snapshot { .. } => (1, 1),
    }
}

/// A row from its chosen levels, with exact wire and reporting totals.
pub fn make_row(id: RowId, levels: Vec<Arc<Body>>) -> Option<Row> {
    let bodies: Vec<&Body> = levels.iter().map(Arc::as_ref).collect();
    let ev = crate::phases::evaluate(id.mu(), &bodies, id)?;
    Some(Row {
        id,
        levels,
        closing_g: ev.closing,
        bytes: ev.bytes,
        seconds: ev.seconds,
        ps: ev.ps,
        commit_sample_bytes: ev.commit_sample_bytes,
    })
}

#[cfg(test)]
#[expect(clippy::unwrap_used, reason = "tests")]
mod tests {
    use super::*;
    use crate::candidates::CandidatesError;
    use crate::certificate::check_trace;
    use crate::emit::parse_manifest;
    use binary_jolt_arith::MAX_LOG_K_BYTECODE;
    use binary_jolt_verifier::whir::lanes::{
        padding_runs, priced_padding_runs, single_shape_bits, PaddingRun, PRICED_ADVICE_BYTES,
        PRICED_BYTECODE_EXPONENT,
    };

    fn padding_draws(t: u32, mu: u32, stream_bits: u64) -> Vec<(bool, u32)> {
        let runs = padding_runs(t, mu, stream_bits).unwrap();
        runs.iter().map(|run| (run.bits, run.draws())).collect()
    }

    // keep: (d) The default trace set has a certified row at every supported exponent.
    #[test]
    fn default_trace_grinding_limits() {
        let set = ParameterSet::default();
        assert_eq!((set.id(), set.name()), (5, "r1-s2"));
        let manifest = parse_manifest(
            include_str!("../../../scripts/binary_jolt_johnson_schedules.json"),
            &Candidates::legacy(),
        )
        .unwrap();
        for t in TRACE_EXPONENTS {
            let row = check_trace(&manifest, RowId::Trace { t, set }).unwrap();
            if t <= 16 {
                assert!(row.levels.iter().all(|body| body.level.gq <= 12));
            }
            for (body, limit) in row.levels.iter().zip([20, 16, 14, 12]) {
                assert!(body.level.gq <= limit, "t={t}");
            }
        }
    }

    #[test]
    fn reference_row() {
        let set = ParameterSet::new(1).unwrap();
        let id = RowId::Trace { t: 22, set };
        let manifest = parse_manifest(
            include_str!("../../../scripts/binary_jolt_johnson_schedules.json"),
            &Candidates::legacy(),
        )
        .unwrap();
        let expected = check_trace(&manifest, id).unwrap();
        let row = search_row(id, DEFAULT_MAX_BITS).unwrap();
        assert_eq!(row.bytes, expected.bytes);
        assert_eq!(row.closing_g, expected.closing_g);
        let levels = |row: &Row| {
            row.levels
                .iter()
                .map(|body| body.level.clone())
                .collect::<Vec<_>>()
        };
        assert_eq!(levels(&row), levels(&expected));
    }

    // keep: (b) a private trace below 2^16 cycles keeps the 2^17-cell encoder capacity, and
    // its padding sites follow the public layout: S3's fixture at 15, and the shape stream's
    // unused bits at every size
    #[test]
    fn small_private_traces_take_the_cutoff_capacity() {
        let fixture = [(false, 1 << 16, 1 << 16), (true, (1 << 17) * 128 + 383, 1)];
        let fixture = fixture.map(|(bits, start, len)| PaddingRun { bits, start, len });
        assert_eq!(padding_runs(15, 17, 383).unwrap(), fixture);
        assert_eq!(padding_draws(15, 17, 383), [(false, 16), (true, 0)]);
        assert_eq!(padding_draws(16, 17, 0), []);
        for t in [11, 12, 15, 16] {
            let row = search_private_row(t, CarryMode::Committed, 0, false).unwrap();
            let level0 = &row.levels[0].level;
            assert_eq!(level0.k + level0.c, 17, "t={t}");
            let (phases, _) = entry_phases(level0, 0, None, row.id);
            let padding: Vec<_> = phases
                .iter()
                .filter(|p| matches!(p.site, Site::Padding(_)))
                .map(|p| (p.site, p.error.clone()))
                .collect();
            match t {
                15 => assert_eq!(
                    padding,
                    [
                        (Site::Padding(false), Dyadic::units(16_u32)),
                        (Site::Padding(true), Dyadic::units(6_u32))
                    ]
                ),
                16 => assert_eq!(padding, [(Site::Padding(true), Dyadic::units(6_u32))]),
                _ => {}
            }
        }
    }

    // keep: (c) one private row per log T serves every admitted bytecode size: each fills
    // the same shape cells and has the same padding sites, with no more draws than priced,
    // and an advised row's trace runs, with the prefix column `z` of any capacity, draw no
    // more than its priced runs
    #[test]
    fn the_priced_shape_stream_covers_every_bytecode_size() {
        assert_eq!(
            (single_shape_bits(5, 1), single_shape_bits(5, 28)),
            (Some(481), Some(508))
        );
        assert_eq!(padding_draws(5, 17, 508), [(false, 17), (true, 2)]);
        for t in 1..=u32::from(LOG_T_MAX) {
            let (stream, mu) = (|n| single_shape_bits(t, n).unwrap(), t.max(16) + 1);
            let sites = |bits| -> Vec<_> {
                let draws = padding_draws(t, mu, bits);
                draws.into_iter().filter(|&(_, h)| h > 0).collect()
            };
            let priced = sites(stream(PRICED_BYTECODE_EXPONENT));
            let advised = priced_padding_runs((t, 0), mu, CarryMode::Advised).unwrap();
            let advised = advised.iter().filter(|(advice, _)| !advice);
            let advised: Vec<_> = advised.map(|(_, run)| (run.bits, run.draws())).collect();
            for n in 1..=MAX_LOG_K_BYTECODE {
                let cells = |n| stream(n).div_ceil(128);
                assert_eq!(cells(n), cells(PRICED_BYTECODE_EXPONENT), "t={t} n={n}");
                let other = sites(stream(n));
                assert_eq!(other.len(), priced.len(), "t={t} n={n}");
                assert!(other
                    .iter()
                    .zip(&priced)
                    .all(|(o, p)| o.0 == p.0 && o.1 <= p.1));
                for z in (3..=PRICED_ADVICE_BYTES.ilog2()).map(|a| 1 << a) {
                    let covered = sites(stream(n) + z).into_iter().all(|(bits, h)| {
                        advised.iter().any(|&(priced, p)| priced == bits && h <= p)
                    });
                    assert!(covered, "t={t} n={n} A={z}");
                }
            }
        }
    }

    // keep: (e) a gap in the candidate ids drops only that set's rows, and a malformed list is refused
    #[test]
    fn a_gap_in_the_candidates_drops_only_its_rows() {
        let gap = Candidates::new(&[1, 2, 3, 4, 5, 7, 8, 9, 10]).unwrap();
        let six = ParameterSet::new(6).unwrap();
        let mut expected = jobs(&Candidates::legacy());
        expected.retain(|id| !matches!(id, RowId::Trace { set, .. } if *set == six));
        assert_eq!(jobs(&gap), expected);
        assert_eq!(Candidates::new(&[2, 1]), Err(CandidatesError::Order(1)));
        assert_eq!(Candidates::new(&[1, 1]), Err(CandidatesError::Order(1)));
        assert_eq!(
            Candidates::new(&[11]),
            Err(CandidatesError::Unregistered(11))
        );
    }
}
