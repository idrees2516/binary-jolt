//! Zero-knowledge BitZ candidates (`specs/zk-bitz.md`, "Planner and admission"): steps 1 to 3
//! with the scaled work of "Scaled work". Step 4 does not exist yet, so neither do the key's
//! score, bytes `B`, symbols `Z` and S3 rank, and [`zk_schedule`] orders by its other fields.

use std::collections::BTreeMap;

use binary_jolt_arith::integer::MOpcode;

use super::super::catalog::IntegerClass;
use super::super::geometry::{ceil_log2, merged_rows, Level, Levels, PadBlock, PARTIAL_ROW_LOG};
use super::super::layout::Present;
use super::super::prime::{Charge, PrimeSource, ZkSites};
use super::super::{check_trace_length, present_records, schedule_request, IntegerShape};
use super::{expected_charge, fq_sends, weigh, BitzVersion, Counts, FqSites, PlanError};
use super::{Pricing, Schedule, ScheduleRequest};
use crate::bitz::piop::{IntegerPads, RESIDUAL_ROUNDS};
use crate::bitz::plan::AuxRoot;

/// The counts of the zero-knowledge price that no Rust code derives yet.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ZkInputs {
    /// The work cap in units: provisionally 160,000 with Xbigint and 262,144 without.
    pub work_cap: u64,
    /// `J`, the verifier permutations of the S7 event-table replay.
    pub permutations: u64,
    /// The least auxiliary bit capacity exponent that S3 supports.
    pub aux_floor: u8,
    /// The pieces of `X0`: `leaves/compile/sizes.rs::original_sizes` under S4 capacities.
    pub witness_pieces: u64,
    /// `T_e`, the sparse endpoint values.
    pub sparse_endpoints: u64,
}

/// The nonterminal row exponents of one block and the exponent it stops at.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Splits {
    pub rows: Vec<u8>,
    pub stop: u8,
}

/// A priced step 2 tuple.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ZkCandidate {
    pub r_max: u8,
    pub source: PrimeSource,
    /// The grind charge `G`.
    pub charge: Charge,
    pub witness: Splits,
    pub pad: Splits,
    /// The merged terminal column has `2^r` rows.
    pub r: u8,
    /// The auxiliary bit capacity exponent `a`.
    pub aux_log_capacity: u8,
    /// `U_s`, zero at a fixed prime.
    pub sampler_work: u64,
    pub work: u64,
}

impl ZkInputs {
    /// The spec's selector-vector stubs (`a = 17`, `J = 100`, four `X0` pieces, no sparse
    /// endpoints) under [`BitzVersion::zk_work_cap`], until S3, S4 and S7 derive them.
    pub const fn provisional(version: &BitzVersion) -> Self {
        Self {
            work_cap: version.zk_work_cap(),
            permutations: 100,
            aux_floor: 17,
            witness_pieces: 4,
            sparse_endpoints: 0,
        }
    }
}

/// The selected zero-knowledge schedule: the least candidate in key order whose pad-block
/// chain has an auxiliary root, the integer pads at its `r_max`, that chain and its root, and
/// the work cap it was priced under.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ZkSchedule {
    pub candidate: ZkCandidate,
    pub pads: IntegerPads,
    pub levels: Levels,
    pub aux: AuxRoot,
    pub work_cap: u64,
}

impl ZkSchedule {
    /// `clear`, the clear schedule of the same reservation, under this selection: its prime
    /// source and work, and its pad-block chain with that chain's auxiliary root. The sites,
    /// grind, byte and exponentiation estimates stay the clear schedule's.
    pub fn schedule(&self, clear: &Schedule) -> Schedule {
        Schedule {
            prime: self.candidate.source,
            sampler_work: self.candidate.sampler_work,
            work: self.candidate.work,
            aux: Some(self.aux),
            levels: self.levels.clone(),
            ..clear.clone()
        }
    }
}

/// Selects the zero-knowledge schedule of a reservation, or `None` without reserved records.
/// The caller checks the record law first, as admission does. [`PlanError::NoSchedule`] when
/// no candidate fits or no fitting candidate's chain has a feasible auxiliary root; every
/// pad-block chain commits a quotient, so each needs one.
pub fn zk_schedule(
    shape: &IntegerShape,
    version: &BitzVersion,
    inputs: &ZkInputs,
) -> Result<Option<ZkSchedule>, PlanError> {
    let present = reserved(shape, version)?;
    if present.is_empty() {
        return Ok(None);
    }
    let request = ZkRequest::new(&present, version)?;
    for candidate in request.candidates(version, inputs, true)? {
        let pads = request.pads(candidate.r_max)?;
        let rows = (
            candidate.witness.rows.as_slice(),
            candidate.pad.rows.as_slice(),
        );
        let levels = Levels::blocks(request.request.log_N, rows, &pads, version)?;
        let Some(aux) = AuxRoot::planned(&levels, version)? else {
            continue;
        };
        return Ok(Some(ZkSchedule {
            candidate,
            pads,
            levels,
            aux,
            work_cap: inputs.work_cap,
        }));
    }
    Err(PlanError::NoSchedule)
}

/// Every reserved M and Xbigint record of `shape`, after the trace and model checks of the
/// clear planner. Unlike the clear fixture shape, any mix of classes is accepted.
fn reserved(shape: &IntegerShape, version: &BitzVersion) -> Result<Vec<Present>, PlanError> {
    check_trace_length(shape.log_T)?;
    version.check_execution_model()?;
    if !version.includes_xbigint() {
        return Present::all(&shape.counts);
    }
    let mut m_counts = shape.counts;
    for (count, class) in m_counts.iter_mut().zip(IntegerClass::ALL) {
        if !class.is_m() {
            *count = 0;
        }
    }
    let bigint = shape.counts.get(MOpcode::ALL.len()..).unwrap_or_default();
    present_records(&m_counts, bigint, shape.log_T)
}

/// The clear P5 inputs of a reservation and `E`, the most equations of one reserved record.
#[derive(Clone, Copy, Debug)]
pub(in crate::bitz::plan) struct ZkRequest {
    pub request: ScheduleRequest,
    pub equations: u64,
}

/// The candidates of one `r_max`: its pad block and its admissible prime source.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(in crate::bitz::plan) struct Bucket {
    pub r_max: u8,
    pub pad: PadBlock,
    pub source: PrimeSource,
    pub charge: Charge,
}

impl ZkRequest {
    fn new(present: &[Present], version: &BitzVersion) -> Result<Self, PlanError> {
        let (_, request) = schedule_request(present, version)?;
        let equations = present.iter().map(|p| p.descriptor.fq_rows).max();
        Ok(Self {
            request,
            equations: u64::from(equations.ok_or(PlanError::Overflow)?),
        })
    }

    /// `L = Q + 10`: the clear integer PIOP's sends with `E` triples, the residual pairs and
    /// the batch send `(a, d)`.
    pub fn sends(&self) -> Result<u64, PlanError> {
        let request = &self.request;
        fq_sends(request.log_records, request.log_N, self.equations, true)
    }

    /// The integer pads at `r_max`.
    pub fn pads(&self, r_max: u8) -> Result<IntegerPads, PlanError> {
        let equations = usize::try_from(self.equations).map_err(|_| PlanError::Overflow)?;
        let (m, n) = (self.request.log_records.into(), self.request.log_N.into());
        IntegerPads::new(m, equations, n, r_max).map_err(|_| PlanError::Overflow)
    }

    /// Steps 1 and 3: every `r_max` through `r_log_cap_for(n)`, not truncated at `n`, whose
    /// source meets the grind limits.
    pub fn buckets(&self, version: &BitzVersion) -> Result<Vec<Bucket>, PlanError> {
        let ScheduleRequest {
            log_N,
            log_records,
            guards,
            defect_bits,
            ..
        } = self.request;
        let sites = ZkSites(FqSites::new(log_records, log_N, guards));
        let mut buckets = Vec::new();
        for r_max in 1..=version.r_log_cap_for(log_N) {
            let pad = PadBlock::new(&self.pads(r_max)?)?;
            if let Some((source, charge)) = PrimeSource::choose_zk(defect_bits, r_max, sites)? {
                buckets.push(Bucket {
                    r_max,
                    pad,
                    source,
                    charge,
                });
            }
        }
        Ok(buckets)
    }

    /// The least-key tuple within the work cap of every class of equal `r_max`, stops and
    /// [`Shape`], in key order. With `prune` the witness lists come from their frontier,
    /// otherwise from every split list.
    pub fn candidates(
        &self,
        version: &BitzVersion,
        inputs: &ZkInputs,
        prune: bool,
    ) -> Result<Vec<ZkCandidate>, PlanError> {
        let pricing = Pricing::new(&version.weights)?;
        let cap = weigh(pricing.scale, inputs.work_cap)?;
        let fixed = self.fixed_work(inputs, &pricing)?;
        let mut best = BTreeMap::new();
        for bucket in self.buckets(version)? {
            let sampler_work = expected_charge(bucket.source, version)?;
            let fixed = fixed
                .checked_add(weigh(pricing.scale, sampler_work)?)
                .ok_or(PlanError::Overflow)?;
            let (r_max, pad) = (bucket.r_max, bucket.pad);
            let pads = Chain::block(pad.start, pad.least_split, r_max, &pricing, None)?;
            let partials: Vec<u64> = pads.iter().map(|y| y.partials).collect();
            let pruned = prune.then_some(partials.as_slice());
            let witness = Chain::block(self.request.log_N, 0, r_max, &pricing, pruned)?;
            for x in &witness {
                for y in &pads {
                    let r = merged_rows(x.splits.stop, y.splits.stop)?;
                    if x.max_row.max(y.max_row).max(r) != r_max {
                        continue;
                    }
                    let (scaled, shape) = tuple_work(x, y, r, version, inputs, &pricing)?;
                    let scaled = scaled.checked_add(fixed).ok_or(PlanError::Overflow)?;
                    if scaled > cap {
                        continue;
                    }
                    let candidate = ZkCandidate {
                        r_max,
                        source: bucket.source,
                        charge: bucket.charge.clone(),
                        witness: x.splits.clone(),
                        pad: y.splits.clone(),
                        r,
                        aux_log_capacity: shape.a,
                        sampler_work,
                        work: pricing.units(scaled)?,
                    };
                    let class = (r_max, shape, x.splits.stop, y.splits.stop);
                    let slot = best.entry(class).or_insert_with(|| candidate.clone());
                    if candidate.key() < slot.key() {
                        *slot = candidate;
                    }
                }
            }
        }
        let mut out: Vec<ZkCandidate> = best.into_values().collect();
        out.sort_by(|a, b| a.key().cmp(&b.key()));
        Ok(out)
    }

    /// The scaled work every tuple pays: the integer front end, the residual and its
    /// endpoints, the affine batch, the late batch, the sparse endpoints and `J`.
    fn fixed_work(&self, inputs: &ZkInputs, pricing: &Pricing) -> Result<u128, PlanError> {
        // Residual folds, the indicator tree, `E` weighted triples, two endpoints of `E + 1`
        // products and the public product; then `5(L + 1)` for the affine batch.
        let residual = self
            .equations
            .checked_mul(3)
            .map(|e| e + 2 * RESIDUAL_ROUNDS as u64 + 18);
        let batch = self.sends()?.checked_add(1).and_then(|l| l.checked_mul(5));
        let late = self.request.late.map_or(0, |late| late.elements());
        let counts = Counts {
            h: sum([late, inputs.sparse_endpoints])?,
            fq: sum([
                self.request.fq_multiplications,
                residual.ok_or(PlanError::Overflow)?,
                batch.ok_or(PlanError::Overflow)?,
            ])?,
            rounds: inputs.permutations,
            ..Counts::default()
        };
        counts.work(pricing)
    }
}

impl ZkCandidate {
    /// The key of `specs/zk-bitz.md` without its step 4 fields. One `r_max` has one source,
    /// so the source ordinal never decides.
    fn key(&self) -> impl Ord + '_ {
        let (x, y) = (&self.witness.rows, &self.pad.rows);
        let key = (self.work, &self.charge, x.len() + y.len());
        (key, x.len(), x, y.len(), y, self.r, self.r_max)
    }
}

/// One block's split list with the scaled work of its splits, its committed partial columns,
/// and its largest row and column exponents (zero without splits).
#[derive(Clone, Debug)]
pub(in crate::bitz::plan) struct Chain {
    pub splits: Splits,
    work: u128,
    partials: u64,
    max_row: u8,
    max_column: u8,
}

impl Chain {
    fn stop(t: u8) -> Self {
        Self {
            splits: Splits {
                rows: Vec::new(),
                stop: t,
            },
            work: 0,
            partials: 0,
            max_row: 0,
            max_column: 0,
        }
    }

    /// The split lists of a block of `2^start` terms whose first split has at least `least`
    /// rows. With `pads`, the pad lists' partial-column counts, [`frontier`] drops the lists
    /// that cannot win; without, every list stays.
    fn block(
        start: u8,
        least: u8,
        r_max: u8,
        pricing: &Pricing,
        pads: Option<&[u64]>,
    ) -> Result<Vec<Self>, PlanError> {
        // `rest[t]` holds the lists from `2^t` terms after a first split. Their columns sum
        // below `2^(t-7)`, the split's own column, so with a pad list of `p` columns they
        // change the block's top bit only by carrying into that column.
        let mut rest = Vec::with_capacity(usize::from(start));
        for t in 0..start {
            let options = Self::extend(t, 0, r_max, false, &rest, pricing)?;
            let unit = 1u64.checked_shl(u32::from(t.saturating_sub(PARTIAL_ROW_LOG)));
            let unit = unit.ok_or(PlanError::Overflow)?;
            let carries = pads.map(|pads| pads.iter().map(|p| unit - p % unit).collect());
            rest.push(frontier(options, carries));
        }
        let options = Self::extend(start, least, r_max, true, &rest, pricing)?;
        let powers = |p: u64| (0..u64::BITS).filter_map(move |k| (1u64 << k).checked_sub(p));
        Ok(frontier(
            options,
            pads.map(|pads| pads.iter().copied().flat_map(powers).collect()),
        ))
    }

    /// Stopping at `2^t` terms, or one split by step 2 followed by a list of `rest`.
    fn extend(
        t: u8,
        least: u8,
        r_max: u8,
        first: bool,
        rest: &[Vec<Self>],
        pricing: &Pricing,
    ) -> Result<Vec<Self>, PlanError> {
        let mut out = vec![Self::stop(t)];
        for s in least..=r_max {
            let Some(next) = Level::split(t, s, least, r_max) else {
                continue;
            };
            let work = split_work(s, first, pricing)?;
            let columns = 1u64
                .checked_shl(u32::from(t - s))
                .ok_or(PlanError::Overflow)?;
            for tail in rest.get(usize::from(next)).ok_or(PlanError::Overflow)? {
                let mut rows = vec![s];
                rows.extend(&tail.splits.rows);
                out.push(Self {
                    splits: Splits {
                        rows,
                        stop: tail.splits.stop,
                    },
                    work: work.checked_add(tail.work).ok_or(PlanError::Overflow)?,
                    partials: columns
                        .checked_add(tail.partials)
                        .ok_or(PlanError::Overflow)?,
                    max_row: s.max(tail.max_row),
                    max_column: (t - s).max(tail.max_column),
                });
            }
        }
        Ok(out)
    }

    /// The fields other than work, partials and rows that a tuple's key and work read.
    fn group(&self) -> (u8, usize, u8, u8) {
        let Splits { rows, stop } = &self.splits;
        (*stop, rows.len(), self.max_row, self.max_column)
    }
}

/// Drops a list when a smaller row list of its group has no more work and crosses no more
/// `thresholds` of the partial-column count. The thresholds are where a tuple's auxiliary
/// exponent `a`, or a prepended split's carry, can change. A tuple's work does not decrease with
/// either, and the key compares row lists after it, so the dropped list loses with every pad
/// list. The relation survives prepending a split, so pruning suffixes is also exact. Without
/// thresholds every list stays.
fn frontier(mut chains: Vec<Chain>, thresholds: Option<Vec<u64>>) -> Vec<Chain> {
    let Some(mut thresholds) = thresholds else {
        return chains;
    };
    thresholds.sort_unstable();
    let crossed = |chain: &Chain| thresholds.partition_point(|&t| t <= chain.partials);
    chains.sort_unstable_by(|a, b| (a.group(), &a.splits.rows).cmp(&(b.group(), &b.splits.rows)));
    let mut kept: Vec<(Chain, usize)> = Vec::with_capacity(chains.len());
    let mut start = 0;
    for chain in chains {
        if kept
            .last()
            .is_none_or(|(last, _)| last.group() != chain.group())
        {
            start = kept.len();
        }
        let rank = crossed(&chain);
        let mut group = kept.iter().skip(start);
        if !group.any(|(k, kr)| k.work <= chain.work && *kr <= rank) {
            kept.push((chain, rank));
        }
    }
    kept.into_iter().map(|(chain, _)| chain).collect()
}

/// The price table's split row: `3N + 3*128 + 3 + 2(N-u)` binary products, `u` prime products
/// and `u + [first]` exponentiations for `N = 2^s`, `u = N` at a block's first split and
/// `N/128` after it.
fn split_work(s: u8, first: bool, pricing: &Pricing) -> Result<u128, PlanError> {
    let n = 1u64.checked_shl(u32::from(s)).ok_or(PlanError::Overflow)?;
    let u = if first { n } else { n >> PARTIAL_ROW_LOG };
    let counts = Counts {
        h: 3 * n + 3 * (1 << PARTIAL_ROW_LOG) + 3 + 2 * (n - u),
        fq: u,
        exps: u + u64::from(first),
        ..Counts::default()
    };
    counts.work(pricing)
}

/// The fields besides a tuple's `r_max` and stops that group candidates: both list lengths,
/// the GKR column variables and layers, and the auxiliary capacity exponent `a`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct Shape {
    lens: (usize, usize),
    columns: u64,
    layers: u64,
    a: u8,
}

/// The scaled work a tuple adds to its blocks' splits, and its shape: the merged column, the
/// GKR of both blocks, and the split values, gammas and host rounds.
fn tuple_work(
    x: &Chain,
    y: &Chain,
    r: u8,
    version: &BitzVersion,
    inputs: &ZkInputs,
    pricing: &Pricing,
) -> Result<(u128, Shape), PlanError> {
    let lens = (x.splits.rows.len(), y.splits.rows.len());
    let rows = 1u64.checked_shl(u32::from(r)).ok_or(PlanError::Overflow)?;
    let leaves = rows + u64::from(r);
    let levels = (lens.0 + lens.1) as u64;
    // `F = 2D + 1` forests over `c` column and `v` slot variables, and `d/2` layers with
    // `d` the least even row exponent covering every forest.
    let c = u64::from(x.max_column.max(y.max_column));
    let v = u64::from(ceil_log2(u128::from(2 * levels + 1))?);
    let d = x.max_row.max(y.max_row).max(ceil_log2(u128::from(leaves))?);
    let layers = u64::from(d.div_ceil(2));
    let rounds = layers * (c + v) + layers * layers.saturating_sub(1);
    let partials = x
        .partials
        .checked_add(y.partials)
        .ok_or(PlanError::Overflow)?;
    let bits = u128::from(partials) * 128 + u128::from(r);
    let a = inputs.aux_floor.max(ceil_log2(bits)?);
    // Split values are the pieces of `X0`, then `X1..Xf`, `P0..Ph` and `K`: `D + 2` more.
    // `D + 1` gammas, two products per host round and 128 hosted partials follow.
    let gkr = version.gkr_round_h[1]
        .checked_mul(rounds)
        .zip(version.gkr_layer_h[1].checked_mul(layers));
    let (gkr_rounds, gkr_layers) = gkr.ok_or(PlanError::Overflow)?;
    let h = [
        3 * leaves + 2 + u64::from(r) - 1,
        gkr_rounds,
        gkr_layers,
        inputs.witness_pieces,
        2 * levels + 3 + 2 * u64::from(a) + 128,
    ];
    let counts = Counts {
        h: sum(h)?,
        fq: rows,
        exps: rows + 2,
        ..Counts::default()
    };
    let work = counts
        .work(pricing)?
        .checked_add(x.work)
        .and_then(|w| w.checked_add(y.work));
    let shape = Shape {
        lens,
        columns: c,
        layers,
        a,
    };
    Ok((work.ok_or(PlanError::Overflow)?, shape))
}

/// The checked sum of `counts`.
fn sum<const K: usize>(counts: [u64; K]) -> Result<u64, PlanError> {
    counts
        .iter()
        .try_fold(0u64, |acc, &x| acc.checked_add(x))
        .ok_or(PlanError::Overflow)
}

#[cfg(test)]
#[expect(
    clippy::unwrap_used,
    clippy::indexing_slicing,
    clippy::panic,
    reason = "the vectors index the fixed catalogue; a missing plan or other planner error fails the test"
)]
mod tests {
    use super::super::generate::candidates;
    use super::super::Tail;
    use super::*;
    use crate::bitz::plan::plan_present;
    use std::collections::BTreeMap;

    type Capacities = [u64; IntegerClass::COUNT];

    /// The `log_N` of a capacity vector and the work of its one-column schedule at `budget`.
    fn one_column(
        counts: &Capacities,
        xbigint: bool,
        budget: u64,
        buckets: &mut BTreeMap<(u8, u8), Vec<Tail>>,
    ) -> (u8, Option<u64>) {
        let base = [BitzVersion::DEFAULT, BitzVersion::XBIGINT][usize::from(xbigint)];
        let total: u64 = counts.iter().sum();
        let log_T = total.next_power_of_two().trailing_zeros().max(1) as u8;
        let shape = IntegerShape {
            counts: *counts,
            log_T,
        };
        let present = reserved(&shape, &base).unwrap();
        let version = BitzVersion {
            work_budget: budget,
            ..base
        };
        let mut log_N = 0;
        let plan = plan_present(&present, log_T, &version, None, |request, version| {
            log_N = request.log_N;
            request.select(version, None, |n, r_max, _| {
                let bucket = buckets.entry((n, r_max));
                // Both models share the weights that price a bucket.
                let tails = bucket.or_insert_with(|| candidates(n, r_max, version, true).unwrap());
                Ok(tails.clone())
            })
        });
        // The small vectors also go through the offline entry: M only, InvMod only and mixed.
        if log_N <= 14 {
            assert!(zk_schedule(&shape, &base, &OPEN).unwrap().is_some());
        }
        match plan {
            Ok(plan) => (log_N, Some(plan.unwrap().schedule.work)),
            Err(PlanError::NoSchedule) => (log_N, None),
            Err(error) => panic!("{error:?}"),
        }
    }

    // keep: (c) Under the clear pricing, the one-column stop reproduces the offline replay
    // population of `specs/zk-bitz.md`: four mixed minima, and fits for the other vectors.
    #[test]
    fn one_column_replay_reproduces_the_offline_minima() {
        use IntegerClass::{Bn254MulMod, Mul, Mulw, P256MulMod, P256ScalarMulMod, Rem};
        use IntegerClass::{Secp256k1InvMod, Secp256k1MulMod, Secp256k1ScalarMulMod};
        let at = |class: IntegerClass| IntegerClass::ALL.iter().position(|&c| c == class).unwrap();
        let only = |class, cap| -> Capacities {
            let mut counts = [0; IntegerClass::COUNT];
            counts[at(class)] = cap;
            counts
        };
        let every = |cap| -> Capacities { [cap; IntegerClass::COUNT] };
        let is_m = |i: usize| IntegerClass::ALL[i].is_m();
        let mut dm: Capacities = std::array::from_fn(|i| u64::from(is_m(i)) * ((1 << 22) - 1));
        dm[at(Rem)] += 1 << 23;
        let k: [u8; IntegerClass::COUNT] = [
            18, 18, 18, 18, 19, 20, 19, 20, 20, 21, 21, 20, 21, 18, 16, 18, 16, 18, 16, 18, 16, 18,
            16,
        ];
        let split = |s: u8| -> Capacities { std::array::from_fn(|i| (1u64 << (k[i] - s)) - 1) };
        let mut near_32 = every((1 << 18) - 1);
        near_32[at(Secp256k1MulMod)] = 685_145;
        let mut near_33: Capacities = std::array::from_fn(|i| match i {
            _ if is_m(i) => (1 << 17) - 1,
            _ if matches!(
                IntegerClass::ALL[i],
                Secp256k1MulMod
                    | Secp256k1ScalarMulMod
                    | P256MulMod
                    | P256ScalarMulMod
                    | Bn254MulMod
            ) =>
            {
                (1 << 20) - 1
            }
            _ => (1 << 18) - 1,
        });
        near_33[at(Secp256k1MulMod)] = 1_177_918;
        let mut dense = every(511);
        dense[at(Secp256k1MulMod)] += (1 << 24) - (1 << 20);
        let mut tiles: Capacities =
            std::array::from_fn(|i| if is_m(i) && i < 11 { 1023 } else { 511 });
        tiles[at(Secp256k1MulMod)] = (1 << 24) - (1 << 15) - 1;
        let mut mix = only(Rem, 1 << 24);
        mix[at(Secp256k1MulMod)] = 3 << 22;

        let mut fitting = Vec::new();
        for xbigint in [false, true] {
            fitting.extend((7..=34).map(|n| (xbigint, n, only(Mulw, 1 << (n - 7)))));
            fitting.extend((8..=35).map(|n| (xbigint, n, only(Mul, 1 << (n - 8)))));
            fitting.push((xbigint, 34, dm));
        }
        fitting.extend((9..=36).map(|n| (false, n, only(Rem, 1 << (n - 9)))));
        fitting.extend((10..=35).map(|n| (true, n, only(Secp256k1InvMod, 1 << (n - 10)))));
        fitting.extend((11..=35).map(|n| (true, n, only(Secp256k1MulMod, 1 << (n - 11)))));
        fitting.push((true, 14, every(1)));
        fitting.extend((2..=18).map(|k| (true, k + 14, every((1 << k) - 1))));
        fitting.extend([
            (true, 30, split(2)),
            (true, 31, split(1)),
            (true, 32, near_32),
        ]);
        fitting.push((true, 35, mix));
        // P25 and P26: the integer capacities of the prover's two distinct `RUN_PROFILES`
        // vectors, now at trace exponents 25 and 26, in record type order. The verifier
        // cannot depend on the prover, so the test copies them.
        let profile = |m: [u64; 13], b: [u64; 10]| -> Capacities {
            std::array::from_fn(|i| if i < 13 { m[i] } else { b[i - 13] })
        };
        let p25_m = [2_621_440, 1, 1, 2_621_440, 1, 8_192, 1, 96, 1, 1, 4, 1, 1];
        let p25_b = [458_752, 192, 1_536, 192, 5_120, 2, 2, 1, 458_752, 160];
        let p26_m = [5_242_880, 1, 1, 5_242_880, 1, 16_384, 1, 112, 1, 1, 4, 1, 1];
        let p26_b = [917_504, 384, 3_072, 384, 5_120, 2, 2, 1, 458_752, 160];
        fitting.push((true, 32, profile(p25_m, p25_b)));
        fitting.push((true, 33, profile(p26_m, p26_b)));
        assert_eq!(fitting.len(), 85 + 57 + 51 + 24);

        let mut buckets = BTreeMap::new();
        for (xbigint, n, counts) in &fitting {
            let budget = [BitzVersion::DEFAULT, BitzVersion::XBIGINT][usize::from(*xbigint)];
            let (log_N, work) = one_column(counts, *xbigint, budget.work_budget, &mut buckets);
            assert!(log_N == *n && work.is_some(), "{n} {counts:?}");
        }
        for (n, counts, minimum) in [
            (32, split(0), 134_255),
            (33, near_33, 136_682),
            (35, dense, 133_367),
            (35, tiles, 135_179),
        ] {
            let fit = one_column(&counts, true, minimum, &mut buckets);
            assert_eq!(fit, (n, Some(minimum)));
            assert_eq!(
                one_column(&counts, true, minimum - 1, &mut buckets),
                (n, None)
            );
        }
    }

    fn request(log_N: u8, log_records: u8, defect_bits: u32) -> ZkRequest {
        let request = ScheduleRequest {
            log_N,
            defect_bits,
            log_records,
            fq_rows: 1,
            fq_multiplications: 0,
            late: None,
            guards: false,
        };
        ZkRequest {
            request,
            equations: 1,
        }
    }

    const OPEN: ZkInputs = ZkInputs {
        work_cap: u64::MAX,
        permutations: 0,
        aux_floor: 0,
        witness_pieces: 1,
        sparse_endpoints: 0,
    };

    // keep: (c) The block frontiers select what every split list selects, ties included, at
    // fixed and sampled sources and beside a bucket the grind limit rejects. The unpruned
    // lists are every row sequence of step 2.
    #[test]
    fn priced_frontier_matches_exhaustive_selection() {
        // Every sequence of row exponents up to the row limit, kept when each split shrinks
        // its block and the first meets the least split.
        let mut sequences = vec![Vec::new()];
        for len in 0..5 {
            let longer: Vec<Vec<u8>> = sequences
                .iter()
                .filter(|rows| rows.len() == len)
                .flat_map(|rows| (1..=12).map(move |s| [rows.as_slice(), &[s]].concat()))
                .collect();
            sequences.extend(longer);
        }
        let direct = |start: u8, least: u8, r_max: u8| -> Vec<Splits> {
            let stop = |rows: &[u8]| {
                rows.iter().enumerate().try_fold(start, |t, (i, &s)| {
                    let allowed = s >= 8 && s < t && s <= r_max && (i > 0 || s >= least);
                    allowed.then(|| t + 7 - s)
                })
            };
            let splits = sequences.iter().filter_map(|rows| {
                stop(rows).map(|stop| Splits {
                    rows: rows.clone(),
                    stop,
                })
            });
            splits.collect()
        };
        // Five splits reach every stop of these pad blocks: 2^13 terms from r_max = 8, and no
        // split below it.
        let pricing = Pricing::new(&BitzVersion::DEFAULT.weights).unwrap();
        let lists = |start, least, r_max| {
            let chains = Chain::block(start, least, r_max, &pricing, None).unwrap();
            let mut splits: Vec<Splits> = chains.into_iter().map(|c| c.splits).collect();
            splits.sort();
            splits
        };
        for log_N in [7, 8, 9] {
            for bucket in request(log_N, 0, 64)
                .buckets(&BitzVersion::DEFAULT)
                .unwrap()
            {
                let (r_max, pad) = (bucket.r_max, bucket.pad);
                for (start, least) in [(log_N, 0), (pad.start, pad.least_split)] {
                    let mut expected = direct(start, least, r_max);
                    expected.sort();
                    assert_eq!(lists(start, least, r_max), expected, "{start} {r_max}");
                }
            }
        }

        // A defect bound of 4,096 samples every prime at `n = 10`, and the grind limit rejects
        // `r_max = 11` and 12 under the Xbigint version while lower buckets keep candidates.
        let sampled = request(10, 2, 4_096)
            .buckets(&BitzVersion::XBIGINT)
            .unwrap();
        assert_eq!(
            sampled.iter().map(|b| b.r_max).collect::<Vec<_>>(),
            (1..=10).collect::<Vec<_>>()
        );
        assert!(sampled
            .iter()
            .all(|b| matches!(b.source, PrimeSource::Sampled { .. })));
        for (log_N, log_records, defect_bits) in
            [(7, 0, 64), (10, 2, 4_096), (10, 2, 128), (14, 4, 64)]
        {
            let zk = request(log_N, log_records, defect_bits);
            for aux_floor in [0, 17] {
                for version in [BitzVersion::DEFAULT, BitzVersion::XBIGINT] {
                    let inputs = ZkInputs { aux_floor, ..OPEN };
                    let all =
                        |inputs: &ZkInputs, prune| zk.candidates(&version, inputs, prune).unwrap();
                    let exhaustive = all(&inputs, false);
                    assert_eq!(all(&inputs, true), exhaustive, "{log_N} {log_records}");
                    let tight = ZkInputs {
                        work_cap: exhaustive[0].work,
                        ..inputs
                    };
                    assert_eq!(all(&tight, true), all(&tight, false));
                }
            }
        }
    }

    // keep: (e) The offline entry refuses an invalid model and an oversized trace with the
    // clear planner's typed errors instead of dividing by zero or overflowing a shift, and a
    // reservation whose fitting candidates have no feasible auxiliary root with `NoSchedule`.
    #[test]
    fn offline_entry_checks_the_trace_and_the_model() {
        let mut version = BitzVersion::XBIGINT;
        version.weights.h.den = 0;
        let shape = IntegerShape::secp256k1_mulmod(1, 1);
        let refusal = zk_schedule(&shape, &version, &OPEN);
        assert!(matches!(refusal, Err(PlanError::InvalidVersion(_))));
        let long = IntegerShape::secp256k1_mulmod(1, 64);
        let refusal = zk_schedule(&long, &BitzVersion::XBIGINT, &OPEN);
        assert!(matches!(
            refusal,
            Err(PlanError::TraceExponentTooLarge { log_T: 64 })
        ));
        let wide = IntegerShape::secp256k1_mulmod(1 << 23, 23);
        let mut version = BitzVersion::XBIGINT;
        version.r_log_cap = 9;
        let request = ZkRequest::new(&reserved(&wide, &version).unwrap(), &version).unwrap();
        let candidates = request.candidates(&version, &OPEN, true).unwrap();
        assert_ne!(candidates, []);
        let refusal = zk_schedule(&wide, &version, &OPEN);
        assert!(matches!(refusal, Err(PlanError::NoSchedule)));
        version.r_log_cap = 10;
        assert!(zk_schedule(&wide, &version, &OPEN).unwrap().is_some());
    }

    // keep: (c) The price table reproduces the spec's two selector vectors and which of them
    // fits at the cap and one unit below under each injected sampler estimate, and the smallest
    // reservation, one MULW record, selects an unsplit witness and three pad splits.
    #[test]
    fn selector_vectors_and_the_smallest_reservation() {
        // The selector vectors take a front end of 100 prime products, for one MUL record
        // without witness splits.
        let version = BitzVersion::XBIGINT;
        let stubs = ZkInputs::provisional(&version);
        let mut mul = request(8, 0, 64);
        mul.request.fq_multiplications = 100;
        let pricing = Pricing::new(&version.weights).unwrap();
        let pad = PadBlock::new(&mul.pads(9).unwrap()).unwrap();
        let pads = Chain::block(pad.start, pad.least_split, 9, &pricing, None).unwrap();
        let fixed = mul.fixed_work(&stubs, &pricing).unwrap();
        let vectors = [[9, 9, 8], [8, 9, 9]].map(|rows| {
            let y = pads.iter().find(|y| y.splits.rows == rows).unwrap();
            let (work, _) = tuple_work(&Chain::stop(8), y, 9, &version, &stubs, &pricing).unwrap();
            work + fixed
        });
        assert_eq!(vectors, [732_199, 639_860]);
        let weight = |count| weigh(pricing.scale, count).unwrap();
        let fits = |sampler, cap| vectors.map(|work| work + weight(sampler) <= weight(cap));
        let cap = version.zk_work_cap();
        let sweep = [130_712, 134_405].map(|sampler| [cap, cap - 1].map(|c| fits(sampler, c)));
        let fit = [[[true; 2], [false, true]], [[false, true], [false; 2]]];
        assert_eq!(sweep, fit);

        let mut shape = IntegerShape {
            counts: [0; IntegerClass::COUNT],
            log_T: 1,
        };
        shape.counts[IntegerClass::ALL
            .iter()
            .position(|&c| c == IntegerClass::Mulw)
            .unwrap()] = 1;
        let version = BitzVersion::DEFAULT;
        let zk = ZkRequest::new(&reserved(&shape, &version).unwrap(), &version).unwrap();
        let ScheduleRequest {
            log_N,
            log_records,
            guards,
            ..
        } = zk.request;
        assert_eq!((log_N, log_records, guards, zk.equations), (7, 0, false, 1));
        let inputs = ZkInputs::provisional(&version);
        let selected = zk_schedule(&shape, &version, &inputs)
            .unwrap()
            .unwrap()
            .candidate;
        let splits = |rows: &[u8], stop| Splits {
            rows: rows.to_vec(),
            stop,
        };
        assert_eq!(
            (selected.witness, selected.pad),
            (splits(&[], 7), splits(&[8, 9, 9], 8))
        );
        assert!(matches!(selected.source, PrimeSource::Fixed { .. }));
        let summary = (
            selected.r,
            selected.r_max,
            selected.aux_log_capacity,
            selected.work,
        );
        assert_eq!(summary, (9, 9, 17, 25_467));
    }
}
