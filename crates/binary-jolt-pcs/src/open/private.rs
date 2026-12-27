//! The host program of a private opening (`specs/zk-whir.md`, "Opening event
//! order"): the bridge site and its draw `η`, then per level the entry, the
//! affine folds and either the transition to the next private root or the
//! base case, the level's positions and, after the last, the scalar close.

use super::Oracle;
use crate::base::{bind_base, close_main};
use crate::commit::{commit_private_level, PrivateTree, ProverState};
use crate::entry::{enter_private_level, grind};
use crate::rounds::{level_block_len, AffineResponse, RoundState};
use binary_jolt_verifier::transcript::{absorb, Digest256};
use binary_jolt_verifier::whir::challenge::{append_elements, draw_element, draw_positions};
use binary_jolt_verifier::whir::error::{WhirError, WhirPart};
use binary_jolt_verifier::whir::field::pack;
use binary_jolt_verifier::whir::fold::{FoldChallenges, RoundRecord};
use binary_jolt_verifier::whir::lanes::LaneDimensions;
use binary_jolt_verifier::whir::sample::PaddedSamples;
use binary_jolt_verifier::whir::wire::{WhirLevelMessage, WhirLevelProof, WhirOpeningProof};
use jolt_field::{Zero, F128};
use jolt_transcript::{FieldTranscript, ProverTranscript};

/// A later private level's tree and fresh fields: its two sample pads, then
/// lane by lane its `p` mask fields and its `r` seed fields.
pub struct FreshLevel {
    pub tree: PrivateTree,
    pub pads: [F128; 2],
    pub masks: Vec<F128>,
    pub seeds: Vec<F128>,
}

/// Opens a private commitment: grinds the bridge site, draws `η`, takes the
/// weight `w` that `packing` forms from `η` on level 0's first `N` flat
/// coefficients (zero on the fresh fields past them), then runs every level,
/// committing level `i + 1` from `later[i]`.
pub fn open_private<T: FieldTranscript<F128> + ProverTranscript>(
    state: ProverState,
    later: Vec<FreshLevel>,
    packing: impl FnOnce(F128) -> Result<Vec<F128>, WhirError>,
    transcript: &mut T,
) -> Result<WhirOpeningProof, WhirError> {
    let ProverState {
        core,
        codeword,
        tree,
        private,
    } = state;
    let (schedule, invalid) = (
        core.context.schedule(),
        WhirError::InvalidSchedule { level: 0 },
    );
    let (Some(private), Some(mut pads), Some(code)) = (private, core.pads, codeword) else {
        return Err(invalid);
    };
    let levels = schedule.levels();
    let shape = |part, expected, actual| WhirError::Shape {
        part,
        expected,
        actual,
    };
    if later.len() + 1 != levels.len() {
        return Err(shape(WhirPart::Levels, levels.len(), later.len() + 1));
    }
    let (first, extras) = *private;
    let bridge_nonce = grind(transcript, schedule.parameters().bridge_grind_bits)?;
    let mut weight = packing(draw_element(transcript)?)?;
    let mut message = packed_rows(&core.rows);
    message.extend_from_slice(&extras);
    let (mut oracle, mut positions) = ((first, code, tree), Vec::new());
    let (mut later, mut proofs, mut closing) = (later.into_iter(), Vec::new(), None);
    for (i, level) in levels.iter().enumerate() {
        let lanes = schedule.private_level(i)?.ok_or(invalid.clone())?;
        let prefix = usize::try_from(lanes.prefix().get()).unwrap_or(usize::MAX);
        if weight.len() > prefix {
            return Err(shape(WhirPart::LaneValues, prefix, weight.len()));
        }
        weight.resize(lanes.values(), F128::zero());
        let samples = Some(&*pads);
        let entry = (schedule, i);
        let entry = enter_private_level(
            transcript,
            entry,
            &message,
            &mut weight,
            samples,
            &positions,
        )?;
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
                commit_private_level((schedule, i + 1), core.suite, &values, &fresh.tree)?;
            let root = *tree.root();
            absorb(transcript, &Digest256(root));
            append_elements(transcript, &overflow)?;
            *pads = PaddedSamples::draw(transcript, next.prefix())?;
            let weighed = values.iter().zip(0..next.prefix().get() + 2);
            let answer = |j| {
                weighed
                    .clone()
                    .map(|(&v, t)| pads.weight(j, t) * v)
                    .sum::<F128>()
            };
            let answers = vec![answer(0), answer(1)];
            append_elements(transcript, &answers)?;
            let message = WhirLevelMessage::Intermediate {
                root,
                overflow,
                values: answers,
            };
            (message, Some((values, (fresh.tree, code, tree))))
        } else {
            let mask = oracle.0.base_mask.as_deref().ok_or(invalid.clone())?;
            let fold = (overflow, &challenges[..]);
            let base = bind_base(transcript, schedule, mask, &mut dense, fold)?;
            (WhirLevelMessage::Base(base), None)
        };
        let nonce = grind(transcript, level.grind_bits)?;
        positions = draw_positions(transcript, level)?;
        let (_, code, tree) = &oracle;
        let leaves = Oracle::encode_leaves(code, positions.iter().copied(), level.leaf_bytes)?;
        let digests = tree.multiproof(&positions, i)?;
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
        parameters: core.context.parameters(),
        bridge_nonce,
        levels: proofs,
        closing_rounds,
        closing_nonces,
    })
}

/// The packed message: two field elements per row, low words first.
pub(crate) fn packed_rows(rows: &[[u64; 4]]) -> Vec<F128> {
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
