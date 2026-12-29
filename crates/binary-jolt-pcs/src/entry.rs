//! The prover's entry of a private level (`specs/zk-whir.md`, "Affine
//! opening at a private level"): it binds the mask claim, answers the entry
//! site, draws the entry challenges and adds the sample and mask weights they
//! scale.

use crate::sample::SampleWeight;
use binary_jolt_verifier::grinding::GrindBits;
use binary_jolt_verifier::whir::challenge::draw_element;
use binary_jolt_verifier::whir::error::{WhirError, WhirPart};
use binary_jolt_verifier::whir::lanes::{LaneDimensions, Slots, SourceLanes};
use binary_jolt_verifier::whir::mask::{absorb_claim, draw_nonzero};
use binary_jolt_verifier::whir::merkle::check_positions;
use binary_jolt_verifier::whir::params::Schedule;
use binary_jolt_verifier::whir::sample::PaddedSamples;
use jolt_field::F128;
use jolt_transcript::{FieldTranscript, ProverTranscript};
use rayon::prelude::*;

/// A private level's entry: its mask claim `μ`, the entry site's nonce and
/// the challenges `γ`, `ε`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PrivateEntry {
    pub mask: F128,
    pub nonce: Option<u32>,
    pub gamma: F128,
    pub epsilon: F128,
}

/// Enters private level `i` of `schedule` from its coefficients `Z` and
/// weight in flat order `t = l·s + u`: binds `μ = ⟨Z, ω⟩`, grinds the entry
/// site, draws `λ` after level `i − 1` when `i > 0`, then `γ` and a nonzero
/// `ε`, and adds `Σ_h λ^(h+1)·X_t(x_h) + γ·s_1 + γ²·s_2 + ε·ω` to the weight,
/// where `x_h` are the `positions` drawn on level `i − 1`, `X_t(x_h)` weighs
/// its `D` coefficients and `s_j` is sample `j`'s functional
/// ([`PaddedSamples::weight`]). A private level is Johnson, so its samples are
/// required. The samples, both slices and the positions must match the
/// schedule before anything is bound.
pub fn enter_private_level<T: FieldTranscript<F128> + ProverTranscript>(
    transcript: &mut T,
    (schedule, i): (&Schedule, usize),
    message: &[F128],
    weight: &mut [F128],
    samples: Option<&PaddedSamples>,
    positions: &[usize],
) -> Result<PrivateEntry, WhirError> {
    let lanes = schedule
        .private_level(i)?
        .ok_or(WhirError::InvalidSchedule { level: i })?;
    let previous = previous_level(schedule, i, &lanes, positions)?;
    let queries = previous.map(|lanes| {
        let slots = Slots {
            message: lanes.coefficients(),
            main: 0,
            extra: 0,
        };
        [Queries {
            lanes: SourceLanes::Private(lanes),
            positions,
            slots,
        }]
    });
    let site = (lanes, schedule.batch_grind_bits(i));
    let queries = queries.as_ref().map(|queries| &queries[..]);
    enter(transcript, site, (message, weight), samples, queries)
}

/// A predecessor's positions on its tree, whose `D` coefficients the next
/// level holds at `slots`.
pub(crate) struct Queries<'a> {
    pub(crate) lanes: SourceLanes,
    pub(crate) positions: &'a [usize],
    pub(crate) slots: Slots,
}

/// Enters the level 0 of a join's tail: as [`enter_private_level`], with the
/// `λ` powers running over every source's `queries` in source order.
pub(crate) fn enter_joined_level<T: FieldTranscript<F128> + ProverTranscript>(
    transcript: &mut T,
    tail: &Schedule,
    values: (&[F128], &mut [F128]),
    samples: &PaddedSamples,
    queries: &[Queries<'_>],
) -> Result<PrivateEntry, WhirError> {
    let lanes = tail.private_level(0)?;
    let lanes = lanes.ok_or(WhirError::InvalidSchedule { level: 0 })?;
    let site = (lanes, tail.entry_grind_bits());
    enter(transcript, site, values, Some(samples), Some(queries))
}

fn enter<T: FieldTranscript<F128> + ProverTranscript>(
    transcript: &mut T,
    (lanes, bits): (LaneDimensions, Option<GrindBits>),
    (message, weight): (&[F128], &mut [F128]),
    samples: Option<&PaddedSamples>,
    queries: Option<&[Queries<'_>]>,
) -> Result<PrivateEntry, WhirError> {
    let (mask, samples) = mask_claim(&lanes, (message, weight), samples)?;
    absorb_claim(transcript, mask);
    let nonce = grind(transcript, bits)?;
    if let Some(queries) = queries {
        add_queries(weight, queries, draw_element(transcript)?)?;
    }
    let (gamma, epsilon) = weigh(transcript, &lanes, weight, samples)?;
    Ok(PrivateEntry {
        mask,
        nonce,
        gamma,
        epsilon,
    })
}

/// The mask claim `μ = ⟨Z, ω⟩` of a private level with `lanes`, after
/// checking that its samples, coefficients and weight match it.
pub(crate) fn mask_claim<'a>(
    lanes: &LaneDimensions,
    (message, weight): (&[F128], &[F128]),
    samples: Option<&'a PaddedSamples>,
) -> Result<(F128, &'a PaddedSamples), WhirError> {
    let shape = |part, expected, actual| WhirError::Shape {
        part,
        expected,
        actual,
    };
    let samples = samples.ok_or(shape(WhirPart::CommitSamples, 2, 0))?;
    let size = |n: u64| usize::try_from(n).unwrap_or(usize::MAX);
    if samples.prefix() != lanes.prefix().get() {
        let (expected, actual) = (size(lanes.prefix().get()), size(samples.prefix()));
        return Err(shape(WhirPart::CommitSamples, expected, actual));
    }
    for len in [message.len(), weight.len()] {
        if len != lanes.values() {
            return Err(shape(WhirPart::LaneValues, lanes.values(), len));
        }
    }
    Ok((lanes.mask().claim(message)?, samples))
}

/// Draws `γ` and a nonzero `ε` of a private level with `lanes` and adds
/// `γ·s_1 + γ²·s_2 + ε·ω` to its `weight`.
pub(crate) fn weigh<T: FieldTranscript<F128>>(
    transcript: &mut T,
    lanes: &LaneDimensions,
    weight: &mut [F128],
    samples: &PaddedSamples,
) -> Result<(F128, F128), WhirError> {
    let gamma = draw_element(transcript)?;
    let prefix = usize::try_from(samples.prefix()).unwrap_or(usize::MAX);
    add_samples(weight, samples, prefix, gamma)?;
    let epsilon = draw_nonzero(transcript)?;
    for (t, omega) in lanes.mask().entries() {
        *weight.get_mut(t).ok_or(WhirError::Shape {
            part: WhirPart::LaneValues,
            expected: t + 1,
            actual: lanes.values(),
        })? += epsilon * omega;
    }
    Ok((gamma, epsilon))
}

/// Level `i − 1`'s lanes, after checking that its `D` is level `i`'s sampled
/// prefix and that `positions` is a draw on its tree: at most as many as it
/// draws, distinct, ascending and inside its domain. Level 0 has no
/// predecessor and takes no positions.
fn previous_level(
    schedule: &Schedule,
    i: usize,
    lanes: &LaneDimensions,
    positions: &[usize],
) -> Result<Option<LaneDimensions>, WhirError> {
    let shape = |expected, actual| WhirError::Shape {
        part: WhirPart::Leaves,
        expected,
        actual,
    };
    let Some(j) = i.checked_sub(1) else {
        return match positions.len() {
            0 => Ok(None),
            len => Err(shape(0, len)),
        };
    };
    let invalid = WhirError::InvalidSchedule { level: i };
    let previous = schedule.private_level(j)?.ok_or(invalid.clone())?;
    let level = schedule.levels().get(j).ok_or(invalid.clone())?;
    if u64::try_from(previous.coefficients()).ok() != Some(lanes.prefix().get()) {
        return Err(invalid);
    }
    let capacity = level.query_capacity().ok_or(WhirError::LengthOverflow {
        part: WhirPart::Leaves,
    })?;
    if positions.len() > capacity {
        return Err(shape(capacity, positions.len()));
    }
    check_positions(level.d, positions, WhirError::Positions { level: j })?;
    Ok(Some(previous))
}

/// Answers a grind site at difficulty `bits` with its nonce, if positive.
pub(crate) fn grind<T: ProverTranscript>(
    transcript: &mut T,
    bits: Option<GrindBits>,
) -> Result<Option<u32>, WhirError> {
    transcript
        .public_grind(bits.map_or(0, |bits| u32::from(bits.get())))
        .map_err(|_| WhirError::Transcript)?
        .map(u32::try_from)
        .transpose()
        .map_err(|_| WhirError::Transcript)
}

/// Adds `λ^(h+1)·X_t(x_h)` for the `h`-th position `x_h` of `queries` in
/// order, on each predecessor's `D` coefficients at its slots.
fn add_queries(
    weight: &mut [F128],
    queries: &[Queries<'_>],
    lambda: F128,
) -> Result<(), WhirError> {
    let mut scale = lambda;
    for Queries {
        lanes,
        positions,
        slots,
    } in queries
    {
        let (len, actual) = (lanes.coefficients(), weight.len());
        let message = slots.message.min(len);
        let runs = [
            (slots.main, 0, message),
            (slots.extra, message, len - message),
        ];
        for &x in *positions {
            let functional =
                SampleWeight::new(lanes.domain().point(x)?, scale, lanes.transform_log())?;
            for (start, from, n) in runs {
                let rows = start
                    .checked_add(n)
                    .and_then(|end| weight.get_mut(start..end));
                let rows = rows.ok_or(WhirError::Shape {
                    part: WhirPart::LaneValues,
                    expected: start.saturating_add(n),
                    actual,
                })?;
                rows.par_iter_mut()
                    .enumerate()
                    .for_each(|(t, w)| *w += functional.at(from + t));
            }
            scale *= lambda;
        }
    }
    Ok(())
}

/// Adds `γ^(j+1)` times sample `j`'s functional: `X_t(z_j)` on the flat
/// prefix `t < N`, then `J[j][h]` on the pad at `N + h`.
fn add_samples(
    weight: &mut [F128],
    samples: &PaddedSamples,
    prefix: usize,
    gamma: F128,
) -> Result<(), WhirError> {
    let shape = WhirError::Shape {
        part: WhirPart::CommitSamples,
        expected: prefix,
        actual: weight.len(),
    };
    let (main, pads) = weight.split_at_mut_checked(prefix).ok_or(shape.clone())?;
    let pads = pads.get_mut(..2).ok_or(shape)?;
    let variables = prefix.next_power_of_two().trailing_zeros() as usize;
    let mut scale = gamma;
    for (z, row) in samples.points().into_iter().zip(samples.matrix()) {
        let functional = SampleWeight::new(z, scale, variables)?;
        main.par_iter_mut()
            .enumerate()
            .for_each(|(t, w)| *w += functional.at(t));
        for (pad, entry) in pads.iter_mut().zip(row) {
            *pad += scale * entry;
        }
        scale *= gamma;
    }
    Ok(())
}

#[cfg(all(test, feature = "test-utils"))]
#[path = "entry_tests.rs"]
mod tests;
