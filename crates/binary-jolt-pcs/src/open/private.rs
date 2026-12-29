//! The host program of a private opening (`specs/zk-whir.md`, "Opening event
//! order"): the bridge site and its draw `η`, then per level the entry, the
//! affine folds and either the transition to the next private root or the
//! base case, the level's positions and, after the last, the scalar close.
//! Several sources, with at most one static table, first enter one tail
//! through a join ("Joint entrance for several sources").

use super::static_open::static_queries;
use super::Oracle;
use crate::base::{bind_base, close_main};
use crate::commit::{
    commit_private_level, CommitCore, PrivateTree, ProverState, StaticProverState,
};
use crate::entry::{enter_joined_level, enter_private_level, grind, mask_claim, weigh, Queries};
use crate::merkle::MerkleTree;
use crate::rounds::{level_block_len, AffineLevel, AffineResponse, RoundState, ScalarLevel};
use binary_jolt_verifier::hash_suite::HashSuite;
use binary_jolt_verifier::transcript::{absorb, Digest256};
use binary_jolt_verifier::whir::challenge::{append_elements, draw_element, draw_positions};
use binary_jolt_verifier::whir::error::{WhirError, WhirPart};
use binary_jolt_verifier::whir::field::pack;
use binary_jolt_verifier::whir::fold::{FoldChallenges, RoundRecord};
use binary_jolt_verifier::whir::lanes::{LaneDimensions, PrivateJoin, SourceLanes};
use binary_jolt_verifier::whir::mask::absorb_claim;
use binary_jolt_verifier::whir::merkle::{DigestLanes, Leaves};
use binary_jolt_verifier::whir::params::{Level, ParameterSet, Schedule};
use binary_jolt_verifier::whir::sample::PaddedSamples;
use binary_jolt_verifier::whir::wire::{
    JoinEntrance, WhirLevelMessage, WhirLevelProof, WhirOpeningProof,
};
use jolt_field::{Zero, F128};
use jolt_transcript::{FieldTranscript, ProverTranscript};
use std::sync::Arc;

/// A later private level's tree and fresh fields: its two sample pads, then
/// lane by lane its `p` mask fields and its `r` seed fields.
pub struct FreshLevel {
    pub tree: PrivateTree,
    pub pads: [F128; 2],
    pub masks: Vec<F128>,
    pub seeds: Vec<F128>,
}

/// A private level's tree, symbols and Merkle tree.
type Committed = (PrivateTree, Vec<F128>, MerkleTree);

/// A tree's positions nonce, leaves and digests.
type Query = (Option<u32>, Leaves, Vec<DigestLanes>);

/// A private commitment ready to open: its level 0's coefficients `Z` in flat
/// order, its sample pads and its oracle.
struct Source {
    core: CommitCore<Arc<[[u64; 4]]>>,
    message: Vec<F128>,
    pads: Box<PaddedSamples>,
    oracle: Committed,
}

impl Source {
    fn new(state: ProverState) -> Result<Self, WhirError> {
        let ProverState {
            mut core,
            codeword,
            tree,
            private,
        } = state;
        let (Some(private), Some(pads), Some(code)) = (private, core.pads.take(), codeword) else {
            return Err(WhirError::InvalidSchedule { level: 0 });
        };
        let (first, extras) = *private;
        let mut message = packed_rows(&core.rows);
        message.extend_from_slice(&extras);
        Ok(Self {
            core,
            message,
            pads,
            oracle: (first, code, tree),
        })
    }
}

/// Opens private commitments from the weights that `packing` forms from `η`,
/// one per source on its level 0's first `N` flat coefficients (zero on the
/// fresh fields past them). A lone source runs its own schedule. Several
/// enter the tail of `join`, whose level 0 the [`FreshLevel`] commits, with
/// the key's static table where the join has a static source. Every later
/// level `i + 1` of the walk is committed from `later[i]`.
pub fn open_private<T: FieldTranscript<F128> + ProverTranscript>(
    sources: Vec<ProverState>,
    join: Option<(&PrivateJoin, FreshLevel, Option<&StaticProverState>)>,
    later: Vec<FreshLevel>,
    packing: impl FnOnce(F128) -> Result<Vec<Vec<F128>>, WhirError>,
    transcript: &mut T,
) -> Result<(Option<JoinEntrance>, WhirOpeningProof), WhirError> {
    let sources = sources.into_iter().map(Source::new);
    let sources = sources.collect::<Result<Vec<_>, _>>()?;
    if let Some(join) = join {
        return joined(sources, join, later, packing, transcript);
    }
    let [source] =
        <[Source; 1]>::try_from(sources).map_err(|_| WhirError::InvalidSchedule { level: 0 })?;
    let schedule = source.core.context.schedule();
    check_later(schedule, later.len())?;
    let bridge_nonce = grind(transcript, schedule.parameters().bridge_grind_bits)?;
    let weights = packing(draw_element(transcript)?)?;
    let [weight] = <[_; 1]>::try_from(weights).map_err(|weights| WhirError::Shape {
        part: WhirPart::LaneValues,
        expected: 1,
        actual: weights.len(),
    })?;
    let header = (
        source.core.context.parameters(),
        source.core.suite,
        bridge_nonce,
    );
    let start = (source.message, weight, source.pads, source.oracle);
    let proof = run_levels(schedule, header, start, later, None, transcript)?;
    Ok((None, proof))
}

fn check_later(schedule: &Schedule, later: usize) -> Result<(), WhirError> {
    let levels = schedule.levels().len();
    if later + 1 != levels {
        return Err(WhirError::Shape {
            part: WhirPart::Levels,
            expected: levels,
            actual: later + 1,
        });
    }
    Ok(())
}

/// A join source: a private commitment, or the key's static table.
enum Entering<'a> {
    Private(Box<Source>),
    Static(&'a StaticProverState),
}

/// A join source's fold through the common rounds: affine for a private
/// code, by `a` alone with zero correction fields for the static table.
enum Fold {
    Affine(Box<AffineLevel<F128>>),
    Scalar(ScalarLevel<F128>),
}

impl Fold {
    fn bind(
        &mut self,
        state: &mut RoundState,
        (a, b): (F128, F128),
    ) -> Result<Option<[F128; 4]>, WhirError> {
        let zero = F128::zero();
        match self {
            Self::Affine(step) => step.bind_round(state, AffineResponse { a, b }),
            Self::Scalar(step) => Ok(step.bind_round(state, a)?.map(|[u, v]| [u, v, zero, zero])),
        }
    }

    /// The source's overflow, none for the static table.
    fn finish(self, state: &mut RoundState) -> Vec<F128> {
        match self {
            Self::Affine(step) => step.finish(state).0,
            Self::Scalar(step) => {
                drop(step.finish(state));
                Vec::new()
            }
        }
    }
}

/// The entrance of `sources` and `statics` into the tail of `join`
/// (`specs/zk-whir.md`, "Opening event order"): every private mask claim, one
/// entry site, each private source's `γ` and `ε`, the common rounds on the
/// summed records, the tail's level 0 from the folded vectors at their slots,
/// then each source's positions. The tail's walk follows, with its level 0
/// weighing every source's queries.
fn joined<T: FieldTranscript<F128> + ProverTranscript>(
    sources: Vec<Source>,
    (join, fresh, statics): (&PrivateJoin, FreshLevel, Option<&StaticProverState>),
    later: Vec<FreshLevel>,
    packing: impl FnOnce(F128) -> Result<Vec<Vec<F128>>, WhirError>,
    transcript: &mut T,
) -> Result<(Option<JoinEntrance>, WhirOpeningProof), WhirError> {
    let (invalid, tail, sites) = (
        WhirError::InvalidSchedule { level: 0 },
        join.tail(),
        join.sites(),
    );
    let (mut traces, mut statics) = (sources.into_iter(), statics);
    let mut entering = Vec::with_capacity(join.lanes().len());
    for (schedule, lanes) in join.sources().iter().zip(join.lanes()) {
        let source = match lanes {
            SourceLanes::Private(_) => traces
                .next()
                .filter(|source| source.core.context.schedule() == schedule)
                .map(|source| (source.core.suite, Entering::Private(Box::new(source)))),
            SourceLanes::Static { .. } => statics
                .take()
                .filter(|key| key.geometry().packed_variables() == schedule.mu())
                .map(|key| (key.hash_suite(), Entering::Static(key))),
        };
        entering.push(source.ok_or(invalid.clone())?);
    }
    let suite = entering.first().map(|&(suite, _)| suite);
    let suite = suite.ok_or(invalid.clone())?;
    if traces.next().is_some() || statics.is_some() || entering.iter().any(|e| e.0 != suite) {
        return Err(invalid);
    }
    check_later(tail, later.len())?;
    let bridge_nonce = grind(transcript, sites.bridge)?;
    let mut weights = packing(draw_element(transcript)?)?;
    if weights.len() != entering.len() {
        return Err(WhirError::Shape {
            part: WhirPart::LaneValues,
            expected: entering.len(),
            actual: weights.len(),
        });
    }
    let mut masks = Vec::with_capacity(join.masks());
    let mut messages = Vec::with_capacity(entering.len());
    for (((_, source), weight), lanes) in entering.iter_mut().zip(&mut weights).zip(join.lanes()) {
        fit(weight, lanes)?;
        match (source, lanes.private()) {
            (Entering::Private(source), Some(level)) => {
                let message = std::mem::take(&mut source.message);
                let (mask, _) = mask_claim(level, (&message, weight), Some(&source.pads))?;
                masks.push(mask);
                messages.push(message);
            }
            (Entering::Static(key), None) => messages.push(packed_rows(key.rows())),
            _ => return Err(invalid),
        }
    }
    for &mask in &masks {
        absorb_claim(transcript, mask);
    }
    let entry_nonce = grind(transcript, sites.entry)?;
    let (mut states, mut steps) = (Vec::new(), Vec::new());
    let mut record = [F128::zero(); 4];
    let sourced = entering.iter().zip(weights).zip(messages).zip(join.lanes());
    for ((((_, source), mut weight), message), lanes) in sourced {
        if let (Entering::Private(source), Some(level)) = (source, lanes.private()) {
            let (_, _) = weigh(transcript, level, &mut weight, &source.pads)?;
        }
        let state = RoundState::new(message, weight)?;
        let rounds = sites.rounds.len();
        let (step, first) = if lanes.private().is_some() {
            let block_len = level_block_len(state.message.len());
            let start = state.start_affine_blocks(lanes.coefficients(), rounds, false, block_len);
            start.map(|(step, first)| (Fold::Affine(Box::new(step)), first))?
        } else {
            let (step, [u, v]) = state.start_scalar_level(rounds, false, None)?;
            (Fold::Scalar(step), [u, v, F128::zero(), F128::zero()])
        };
        add(&mut record, first);
        states.push(state);
        steps.push(step);
    }
    let (mut rounds, mut round_nonces) = (Vec::new(), Vec::new());
    for &bits in &sites.rounds {
        let round = RoundRecord::Affine(std::mem::replace(&mut record, [F128::zero(); 4]));
        round.append(transcript);
        round_nonces.push(grind(transcript, bits)?);
        let challenges = (draw_element(transcript)?, draw_element(transcript)?);
        rounds.push(round);
        for (step, state) in steps.iter_mut().zip(&mut states) {
            if let Some(next) = step.bind(state, challenges)? {
                add(&mut record, next);
            }
        }
    }
    let steps = steps.into_iter().zip(&mut states);
    let overflows: Vec<_> = steps.map(|(step, state)| step.finish(state)).collect();
    let first = tail.private_level(0)?.ok_or(invalid.clone())?;
    let prefix = usize::try_from(first.prefix().get()).map_err(|_| invalid.clone())?;
    let (mut folded, mut weight) = (vec![F128::zero(); prefix], vec![F128::zero(); prefix]);
    let placed = states.iter().zip(join.slots()).zip(join.lanes());
    for ((state, slots), lanes) in placed {
        let rows = state
            .message
            .iter()
            .zip(&state.weight)
            .take(lanes.coefficients());
        for (r, (&z, &w)) in rows.enumerate() {
            let row = slots.row(r);
            *folded.get_mut(row).ok_or(invalid.clone())? = z;
            *weight.get_mut(row).ok_or(invalid.clone())? = w;
        }
    }
    let values = lay_out(&first, &folded, &fresh)?;
    let (code, tree) = commit_private_level((tail, 0), suite, &values, &fresh.tree)?;
    let root = *tree.root();
    let (pads, answers) = bind_root(transcript, root, &overflows, &values, &first)?;
    let (mut drawn, mut queries) = (Vec::new(), Vec::new());
    for ((_, source), level) in entering.iter().zip(join.entrances()) {
        let (positions, query) = match source {
            Entering::Private(source) => {
                let (_, code, tree) = &source.oracle;
                open_queries(transcript, level, 0, (code, tree))?
            }
            Entering::Static(key) => {
                let nonce = grind(transcript, level.grind_bits)?;
                let positions = draw_positions(transcript, level)?;
                let (leaves, digests) = static_queries(key, level, &positions)?;
                (positions, (nonce, leaves, digests))
            }
        };
        drawn.push(positions);
        queries.push(query);
    }
    let entering = drawn.iter().zip(join.lanes()).zip(join.slots());
    let entering: Vec<_> = entering
        .map(|((positions, &lanes), &slots)| Queries {
            lanes,
            positions,
            slots,
        })
        .collect();
    let header = (ParameterSet::UNPREFIXED, suite, None);
    let start = (values, weight, Box::new(pads), (fresh.tree, code, tree));
    let proof = run_levels(tail, header, start, later, Some(&entering), transcript)?;
    let entrance = JoinEntrance {
        bridge_nonce,
        masks,
        entry_nonce,
        rounds,
        round_nonces,
        root,
        overflows,
        answers,
        queries,
    };
    Ok((Some(entrance), proof))
}

fn add(sum: &mut [F128; 4], record: [F128; 4]) {
    sum.iter_mut()
        .zip(record)
        .for_each(|(sum, value)| *sum += value);
}

/// Checks that `weight` lies on the weighed prefix of `lanes` and extends it
/// with zeros to the level's values.
fn fit(weight: &mut Vec<F128>, lanes: &SourceLanes) -> Result<(), WhirError> {
    let prefix = lanes.weighed();
    if weight.len() > prefix {
        return Err(WhirError::Shape {
            part: WhirPart::LaneValues,
            expected: prefix,
            actual: weight.len(),
        });
    }
    weight.resize(lanes.values(), F128::zero());
    Ok(())
}

/// Runs every level of `schedule` from level 0's coefficients, weight, pads
/// and oracle. The level 0 of a join's tail enters with its sources'
/// `queries`.
fn run_levels<T: FieldTranscript<F128> + ProverTranscript>(
    schedule: &Schedule,
    (parameters, suite, bridge_nonce): (ParameterSet, HashSuite, Option<u32>),
    (mut message, mut weight, mut pads, mut oracle): (
        Vec<F128>,
        Vec<F128>,
        Box<PaddedSamples>,
        Committed,
    ),
    later: Vec<FreshLevel>,
    queries: Option<&[Queries<'_>]>,
    transcript: &mut T,
) -> Result<WhirOpeningProof, WhirError> {
    let invalid = WhirError::InvalidSchedule { level: 0 };
    let (mut positions, mut later) = (Vec::new(), later.into_iter());
    let (mut proofs, mut closing) = (Vec::new(), None);
    for (i, level) in schedule.levels().iter().enumerate() {
        let lanes = schedule.private_level(i)?.ok_or(invalid.clone())?;
        fit(&mut weight, &SourceLanes::Private(lanes))?;
        let entry = if let Some(queries) = queries.filter(|_| i == 0) {
            let values = (&message[..], &mut weight[..]);
            enter_joined_level(transcript, schedule, values, &pads, queries)?
        } else {
            let (samples, entry) = (Some(&*pads), (schedule, i));
            enter_private_level(
                transcript,
                entry,
                &message,
                &mut weight,
                samples,
                &positions,
            )?
        };
        let mut dense = RoundState::new(std::mem::take(&mut message), std::mem::take(&mut weight))?;
        let (mut rounds, mut round_nonces, mut challenges) = (Vec::new(), Vec::new(), Vec::new());
        let mut bits = level.fold_grind_bits.iter().copied();
        let block_len = level_block_len(dense.message.len());
        let rows = lanes.coefficients();
        let (overflow, _) =
            dense.run_affine_blocks(rows, level.k, false, block_len, &mut |record| {
                let record = RoundRecord::Affine(record);
                record.append(transcript);
                round_nonces.push(grind(transcript, bits.next().flatten())?);
                let [a, b] = [draw_element(transcript)?, draw_element(transcript)?];
                rounds.push(record);
                challenges.push(FoldChallenges::Affine { a, b });
                Ok(AffineResponse { a, b })
            })?;
        let (message_out, next) = if let Some(fresh) = later.next() {
            let next = schedule.private_level(i + 1)?.ok_or(invalid.clone())?;
            let values = lay_out(&next, &dense.message, &fresh)?;
            let (code, tree) =
                commit_private_level((schedule, i + 1), suite, &values, &fresh.tree)?;
            let root = *tree.root();
            let overflows = std::slice::from_ref(&overflow);
            let (drawn, answers) = bind_root(transcript, root, overflows, &values, &next)?;
            *pads = drawn;
            let message = WhirLevelMessage::Intermediate {
                root,
                overflow,
                values: answers.to_vec(),
            };
            (message, Some((values, (fresh.tree, code, tree))))
        } else {
            let mask = oracle.0.base_mask.as_deref().ok_or(invalid.clone())?;
            let fold = (overflow, &challenges[..]);
            let base = bind_base(transcript, schedule, mask, &mut dense, fold)?;
            (WhirLevelMessage::Base(base), None)
        };
        let (_, code, tree) = &oracle;
        let (drawn, (nonce, leaves, digests)) = open_queries(transcript, level, i, (code, tree))?;
        positions = drawn;
        proofs.push(WhirLevelProof {
            mask: Some(entry.mask),
            rounds,
            round_nonces,
            batch_nonce: entry.nonce,
            message: message_out,
            nonce,
            leaves,
            digests,
        });
        if let Some((values, next)) = next {
            (message, weight, oracle) = (values, dense.weight, next);
        } else {
            let bits = &schedule.parameters().closing_grind_bits;
            closing = Some(close_main(transcript, &mut dense, 1 << level.c, bits)?);
        }
    }
    let (closing_rounds, closing_nonces) = closing.ok_or(invalid)?;
    Ok(WhirOpeningProof {
        parameters,
        bridge_nonce,
        levels: proofs,
        closing_rounds,
        closing_nonces,
    })
}

/// Binds a private level's `root` and the `overflows` before it, draws its
/// padded samples and binds their answers on its flat `values`.
fn bind_root<T: FieldTranscript<F128>>(
    transcript: &mut T,
    root: [u8; 32],
    overflows: &[Vec<F128>],
    values: &[F128],
    lanes: &LaneDimensions,
) -> Result<(PaddedSamples, [F128; 2]), WhirError> {
    absorb(transcript, &Digest256(root));
    overflows
        .iter()
        .try_for_each(|overflow| append_elements(transcript, overflow))?;
    let pads = PaddedSamples::draw(transcript, lanes.prefix())?;
    let weighed = values.iter().zip(0..lanes.prefix().get() + 2);
    let answer = |j| {
        weighed
            .clone()
            .map(|(&v, t)| pads.weight(j, t) * v)
            .sum::<F128>()
    };
    let answers = [answer(0), answer(1)];
    append_elements(transcript, &answers)?;
    Ok((pads, answers))
}

/// Grinds level `i`'s positions site, draws its positions and opens their
/// leaves and digests on `code` and `tree`.
fn open_queries<T: FieldTranscript<F128> + ProverTranscript>(
    transcript: &mut T,
    level: &Level,
    i: usize,
    (code, tree): (&[F128], &MerkleTree),
) -> Result<(Vec<usize>, Query), WhirError> {
    let nonce = grind(transcript, level.grind_bits)?;
    let positions = draw_positions(transcript, level)?;
    let leaves = Oracle::encode_leaves(code, positions.iter().copied(), level.leaf_bytes)?;
    let digests = tree.multiproof(&positions, i)?;
    Ok((positions, (nonce, leaves, digests)))
}

/// The packed message: two field elements per row, low words first.
pub fn packed_rows(rows: &[[u64; 4]]) -> Vec<F128> {
    let rows = rows.iter();
    rows.flat_map(|row| [pack(row[0], row[1]), pack(row[2], row[3])])
        .collect()
}

/// Level `next`'s flat values `t = l·s + u`: the whole folded vector, the
/// two pads, zeros up to row `M`, then in each lane its masks on rows
/// `[M, M + p)` and its seeds on rows `[B, D)`.
fn lay_out(
    next: &LaneDimensions,
    folded: &[F128],
    fresh: &FreshLevel,
) -> Result<Vec<F128>, WhirError> {
    let (rows, l) = (next.rows(), next.values() / next.coefficients());
    let prefix = usize::try_from(next.prefix().get()).unwrap_or(usize::MAX);
    for (expected, actual) in [
        (prefix, folded.len()),
        (l * rows.p, fresh.masks.len()),
        (l * rows.r, fresh.seeds.len()),
    ] {
        if expected != actual {
            return Err(WhirError::Shape {
                part: WhirPart::LaneValues,
                expected,
                actual,
            });
        }
    }
    let mut values = vec![F128::zero(); next.values()];
    values[..prefix].copy_from_slice(folded);
    values[prefix..prefix + 2].copy_from_slice(&fresh.pads);
    let lanes = fresh.masks.chunks(rows.p).zip(fresh.seeds.chunks(rows.r));
    for (u, (masks, seeds)) in lanes.enumerate() {
        for (s, &value) in (rows.m..).zip(masks).chain((rows.b..).zip(seeds)) {
            values[l * s + u] = value;
        }
    }
    Ok(values)
}
