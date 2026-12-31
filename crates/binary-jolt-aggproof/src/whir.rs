//! The WHIR binding: the complete succinct mode's commitment and leftover
//! closing, over the fork's own bits commitment.
//!
//! The succinct mode's leftovers — the shout's placed evaluation and the
//! twist walk's final balance — are F₂₁₂₈-linear functionals of the
//! members' tables, which the kestrel packing cannot authenticate. This
//! module binds the same witness with the fork's WHIR bits commitment and
//! closes both leftovers through it:
//!
//! 1. **Stack and commit**: the members' tables — the residuals, then the
//!    evaluation tables, zero-padded to a power-of-two table count — as
//!    one flat cell vector, one WHIR row per cell (the cell's 128 bits in
//!    the low columns), committed under the pcs commit entry.
//! 2. **The reducing sum-check**: the two leftovers batch under one
//!    challenge γ into a single functional
//!    `Σ_{j,c} a_j·eq(τ_j, c)·W(j,c)`; one degree-2 walk over the stacked
//!    cube — the `k` cell rounds, then the table rounds — reduces it to
//!    the cell extension's value `W̃(ρ_C, ρ_J)`.
//! 3. **The bit-column opening**: that value is the α-weighted sum of the
//!    128 bit columns' extensions at the same row point, and one WHIR
//!    opening authenticates all 256 columns: the claim absorbs the row
//!    point and the column values, draws the column point, and opens. The
//!    verifier closes with `(Σ_b x^b·v_b)·A(ρ) = running`.
//!
//! The transcripts compose: the lane challenger binds the WHIR root
//! through the statement and draws the walks', γ's and the reducing
//! rounds' challenges; the WHIR section runs on its own
//! [`BinaryJoltTranscript`], with the row point absorbed as a public
//! input — the same sequence on both sides.

use std::sync::Arc;

use binary_jolt_pcs::commit::{commit, ProverState};
use binary_jolt_pcs::open::open;
use binary_jolt_twist::shout::{eq_of_points, eq_table, evaluate_table, pair_message};
use binary_jolt_twist::twist::Challenger;
use binary_jolt_twist::F128;
use binary_jolt_verifier::commitment::{BitsCommitmentScheme, BitsGeometry, BitsOpening};
use binary_jolt_verifier::hash_suite::HashSuite;
use binary_jolt_verifier::transcript::BinaryJoltTranscript;
use binary_jolt_verifier::whir::challenge::append_elements;
use binary_jolt_verifier::whir::params::TraceOpening;
use binary_jolt_verifier::whir::wire::{WhirCommitment, WhirOpeningProof};
use binary_jolt_verifier::whir::WhirBits;
use jolt_transcript::{FieldTranscript, Transcript};
use rayon::prelude::*;

use crate::challenger::LaneChallenger;
use crate::profile::{Member, Profile};

/// The WHIR section's transcript domain label.
pub const WHIR_DOMAIN: &[u8] = b"binary-jolt-aggproof/whir/v1";

/// A binding-side rejection.
#[derive(Clone, Copy, Debug, PartialEq, Eq, thiserror::Error)]
pub enum BindingError {
    /// The commit or the opening was rejected.
    #[error("the bits commitment rejected the proof")]
    Whir,
    /// A WHIR transcript step failed.
    #[error("the WHIR transcript failed")]
    Transcript,
    /// The reducing sum-check was unbalanced or malformed.
    #[error("the reducing sum-check rejected the proof")]
    Reduce,
}

impl From<binary_jolt_verifier::whir::error::WhirError> for BindingError {
    fn from(_: binary_jolt_verifier::whir::error::WhirError) -> Self {
        Self::Whir
    }
}

/// One binding: the bits commitment, the column values the claim states
/// and the opening that authenticates them.
#[derive(Clone, Debug, PartialEq)]
pub struct WhirBinding {
    /// The bits commitment: parameters, root and commit samples. Its root
    /// is the statement's digest.
    pub commitment: WhirCommitment,
    /// The 256 column evaluations at the row point, in bit-column order.
    pub columns: Vec<F128>,
    /// The opening proof.
    pub proof: WhirOpeningProof,
}

/// The reducing sum-check's proof: one quadratic message per round of the
/// stacked cube, the cell rounds first.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReduceProof {
    /// One quadratic message per round, as coefficients `[c0, c1, c2]`.
    pub rounds: Vec<[F128; 3]>,
}

/// The combined leftover functional the reducing sum-check proves.
#[derive(Clone, Debug)]
pub struct LeftoverWeights {
    /// The per-table index weight `a_j`: the shout's selector equality on
    /// the residual tables, `γ` times the walk's weights on the evaluation
    /// tables, zero on padding.
    pub tables: Vec<F128>,
    /// The residual class's cell point — the shout bound's cube block.
    pub shout_cube: Vec<F128>,
    /// The evaluation class's cell point — the twist walk's bound.
    pub twist_cube: Vec<F128>,
}

/// The stacked table count, zero-padded to a power of two.
#[must_use]
pub fn padded_tables(profile: &Profile, members: usize) -> usize {
    (members * (profile.residuals_per_member + profile.evaluations_per_member))
        .next_power_of_two()
        .max(1)
}

/// The bits geometry of a batch: one row per cell.
#[must_use]
pub fn geometry(profile: &Profile, members: usize) -> BitsGeometry {
    BitsGeometry {
        log_rows: profile.cells_log + padded_tables(profile, members).ilog2() as usize,
    }
}

/// The stacked cells of a batch: the residuals member-major, then the
/// evaluation tables member-major, zero-padded to the padded table count.
#[must_use]
pub fn stacked_cells(profile: &Profile, members: &[Member]) -> Vec<F128> {
    let cells = 1_usize << profile.cells_log;
    let mut stacked = vec![F128::from_raw(0); padded_tables(profile, members.len()) * cells];
    if profile.residuals_per_member > 0 {
        for (member, chunk) in members
            .iter()
            .zip(stacked.chunks_mut(profile.residuals_per_member * cells))
        {
            for (table, target) in member.residuals.iter().zip(chunk.chunks_mut(cells)) {
                target.copy_from_slice(table);
            }
        }
    }
    if profile.evaluations_per_member > 0 {
        let evaluations = members.len() * profile.residuals_per_member * cells;
        for (member, chunk) in members
            .iter()
            .zip(stacked[evaluations..].chunks_mut(profile.evaluations_per_member * cells))
        {
            for (claim, target) in member.evaluations.iter().zip(chunk.chunks_mut(cells)) {
                target.copy_from_slice(&claim.table);
            }
        }
    }
    stacked
}

/// The cells as WHIR rows: one row per cell, its 128 bits in the low
/// columns and the high columns zero.
#[must_use]
pub fn cell_rows(cells: &[F128]) -> Arc<[[u64; 4]]> {
    let rows: Vec<[u64; 4]> = cells
        .par_iter()
        .map(|cell| {
            let raw = cell.to_raw();
            [raw as u64, (raw >> 64) as u64, 0, 0]
        })
        .collect();
    rows.into()
}

/// Commits the rows on a fresh domain-labelled transcript.
///
/// # Errors
/// Returns [`BindingError::Whir`] when the geometry or the rows are
/// rejected — the caller's shapes make this unreachable in the honest
/// path, so it stays a loud guard.
pub fn commit_rows(
    geometry: BitsGeometry,
    rows: &Arc<[[u64; 4]]>,
) -> Result<(WhirCommitment, ProverState, BinaryJoltTranscript), BindingError> {
    let mut transcript = fresh_transcript();
    bind_geometry(&mut transcript, geometry)?;
    let (commitment, state) = commit(geometry, rows, &mut transcript)?;
    Ok((commitment, state, transcript))
}

/// The claim section and the opening: the row point and the column values
/// absorbed, the column point drawn, the proof.
///
/// # Errors
/// Returns [`BindingError`] when a transcript step or the opening fails.
pub fn open_columns(
    mut transcript: BinaryJoltTranscript,
    state: ProverState,
    geometry: BitsGeometry,
    row_point: &[F128],
    columns: &[F128],
) -> Result<WhirOpeningProof, BindingError> {
    append_elements(&mut transcript, row_point)?;
    append_elements(&mut transcript, columns)?;
    let column_point: Vec<F128> = (0..8)
        .map(|_| transcript.challenge())
        .collect::<Result<_, _>>()
        .map_err(|_| BindingError::Transcript)?;
    let opening = BitsOpening {
        geometry,
        column_point: &column_point,
        row_point,
        columns,
    };
    Ok(open(state, &opening, &mut transcript)?)
}

/// The verifier's whole binding check: the commitment, the claim section
/// and the opening.
///
/// # Errors
/// Returns [`BindingError`] when the commitment or the opening is
/// rejected.
pub fn verify_binding(
    geometry: BitsGeometry,
    commitment: &WhirCommitment,
    row_point: &[F128],
    binding: &WhirBinding,
) -> Result<(), BindingError> {
    let mut transcript = fresh_transcript();
    bind_geometry(&mut transcript, geometry)?;
    let state = WhirBits::verify_commit(
        &(),
        HashSuite::Sha3_256,
        geometry,
        TraceOpening::Public,
        commitment,
        &mut transcript,
    )?;
    append_elements(&mut transcript, row_point)?;
    append_elements(&mut transcript, &binding.columns)?;
    let column_point: Vec<F128> = (0..8)
        .map(|_| transcript.challenge())
        .collect::<Result<_, _>>()
        .map_err(|_| BindingError::Transcript)?;
    let opening = BitsOpening {
        geometry,
        column_point: &column_point,
        row_point,
        columns: &binding.columns,
    };
    Ok(WhirBits::verify_opening(
        &(),
        state,
        &opening,
        &binding.proof,
        &mut transcript,
    )?)
}

/// The 256 column evaluations at the row point: each bit column's
/// extension, the equality-weighted sum over the rows' bits.
///
/// The accumulation rides F₂₁₂₈'s XOR addition over the set bits of each
/// row, the workers' accumulators merged exactly.
#[must_use]
pub fn column_values(
    rows: &Arc<[[u64; 4]]>,
    profile: &Profile,
    cube_point: &[F128],
    index_point: &[F128],
) -> Vec<F128> {
    let cells_per_table = 1_usize << profile.cells_log;
    let tables = rows.len() / cells_per_table;
    let cube_weights = eq_table(cube_point);
    let index_weights = eq_table(index_point);
    let accumulators: Vec<[u128; 128]> = (0..tables)
        .into_par_iter()
        .map(|table| {
            let table_weight = index_weights[table];
            let mut acc = [0_u128; 128];
            for (row, cell_weight) in rows[table * cells_per_table..][..cells_per_table]
                .iter()
                .zip(&cube_weights)
            {
                let raw = u128::from(row[0]) | u128::from(row[1]) << 64;
                if raw == 0 {
                    continue;
                }
                let weight = (table_weight * *cell_weight).to_raw();
                let mut bits = raw;
                while bits != 0 {
                    let bit = bits.trailing_zeros() as usize;
                    acc[bit] ^= weight;
                    bits &= bits - 1;
                }
            }
            acc
        })
        .collect();
    let merged = accumulators.iter().fold([0_u128; 128], |mut acc, part| {
        for (slot, value) in acc.iter_mut().zip(part) {
            *slot ^= *value;
        }
        acc
    });
    let mut values = vec![F128::from_raw(0); 256];
    for (bit, slot) in merged.iter().enumerate() {
        values[bit] = F128::from_raw(*slot);
    }
    values
}

/// The α-weighted sum of the low columns: the cell extension's value at
/// the row point.
#[must_use]
pub fn column_claim(columns: &[F128]) -> F128 {
    columns
        .iter()
        .take(128)
        .enumerate()
        .fold(F128::from_raw(0), |acc, (bit, value)| {
            acc + F128::from_raw(1_u128 << bit) * *value
        })
}

/// Proves the reducing sum-check: the combined leftover functional over
/// the stacked cells, folded in place. Returns the proof and the row
/// point — the cell challenges first, then the table challenges.
#[must_use]
pub fn prove_reduce(
    challenger: &mut LaneChallenger,
    cells: &mut [F128],
    profile: &Profile,
    members: usize,
    weights: &LeftoverWeights,
) -> (ReduceProof, Vec<F128>) {
    let cells_per_table = 1_usize << profile.cells_log;
    let tables = cells.len() / cells_per_table;
    let residuals = members * profile.residuals_per_member;
    let mut shout = eq_table(&weights.shout_cube);
    let mut twist = eq_table(&weights.twist_cube);
    let mut rounds = Vec::with_capacity(profile.cells_log + tables.ilog2() as usize);
    let mut point = Vec::with_capacity(profile.cells_log + tables.ilog2() as usize);

    // The cell rounds: every table pairs with its class's equality vector.
    for round in 0..profile.cells_log {
        let live = cells_per_table >> round;
        let message = (0..tables)
            .into_par_iter()
            .map(|table| {
                let slice = &cells[table * cells_per_table..table * cells_per_table + live];
                let eq = if table < residuals { &shout } else { &twist };
                let part = pair_message(eq, slice);
                let weight = weights.tables[table];
                [weight * part[0], weight * part[1], weight * part[2]]
            })
            .reduce(
                || [F128::from_raw(0); 3],
                |a, b| [a[0] + b[0], a[1] + b[1], a[2] + b[2]],
            );
        for value in &message {
            challenger.observe(value);
        }
        let r = challenger.challenge();
        point.push(r);
        fold_tables(cells, cells_per_table, live, r);
        fold_vec(&mut shout, r);
        fold_vec(&mut twist, r);
        rounds.push(message);
    }

    // The table rounds: each table's folded scalar against its weighted
    // index entry.
    let scalars: Vec<F128> = (0..tables)
        .into_par_iter()
        .map(|table| cells[table * cells_per_table])
        .collect();
    let shout_bound = shout.first().copied().unwrap_or(F128::from_raw(0));
    let twist_bound = twist.first().copied().unwrap_or(F128::from_raw(0));
    let mut index: Vec<F128> = (0..tables)
        .into_par_iter()
        .map(|table| {
            let class = if table < residuals {
                shout_bound
            } else {
                twist_bound
            };
            weights.tables[table] * class
        })
        .collect();
    let mut scalars = scalars;
    for _ in 0..tables.ilog2() {
        let message = pair_message(&scalars, &index);
        for value in &message {
            challenger.observe(value);
        }
        let r = challenger.challenge();
        point.push(r);
        fold_vec(&mut scalars, r);
        fold_vec(&mut index, r);
        rounds.push(message);
    }
    (ReduceProof { rounds }, point)
}

/// Verifies the reducing sum-check, returning the row point, the running
/// value and the weight extension at the point.
///
/// # Errors
/// Returns [`BindingError::Reduce`] for a malformed proof or an unbalanced
/// round.
pub fn verify_reduce(
    challenger: &mut LaneChallenger,
    profile: &Profile,
    members: usize,
    weights: &LeftoverWeights,
    initial: F128,
    proof: &ReduceProof,
) -> Result<(Vec<F128>, F128, F128), BindingError> {
    let tables = padded_tables(profile, members);
    let rounds = profile.cells_log + tables.ilog2() as usize;
    if proof.rounds.len() != rounds || weights.tables.len() != tables {
        return Err(BindingError::Reduce);
    }
    let mut running = initial;
    let mut point = Vec::with_capacity(rounds);
    for message in &proof.rounds {
        for value in message {
            challenger.observe(value);
        }
        if running != message[1] + message[2] {
            return Err(BindingError::Reduce);
        }
        let r = challenger.challenge();
        point.push(r);
        let r2 = r * r;
        running = message[0] + message[1] * r + message[2] * r2;
    }
    let cube_point = &point[..profile.cells_log];
    let index_point = &point[profile.cells_log..];
    let shout_bound = folded_weight(&weights.shout_cube, cube_point);
    let twist_bound = folded_weight(&weights.twist_cube, cube_point);
    let residuals = members * profile.residuals_per_member;
    let index: Vec<F128> = weights
        .tables
        .iter()
        .enumerate()
        .map(|(table, weight)| {
            let class = if table < residuals {
                shout_bound
            } else {
                twist_bound
            };
            *weight * class
        })
        .collect();
    let at_point = evaluate_table(&index, index_point).ok_or(BindingError::Reduce)?;
    Ok((point, running, at_point))
}

fn fresh_transcript() -> BinaryJoltTranscript {
    BinaryJoltTranscript::new_with_seed(&[0_u8; 32].into(), &0_u64, [0; 32])
}

fn bind_geometry(
    transcript: &mut BinaryJoltTranscript,
    geometry: BitsGeometry,
) -> Result<(), BindingError> {
    transcript.append_bytes(WHIR_DOMAIN);
    transcript.append_bytes(&(geometry.log_rows as u64).to_le_bytes());
    Ok(())
}

fn folded_weight(cube_point: &[F128], challenges: &[F128]) -> F128 {
    if cube_point.is_empty() {
        return F128::from_raw(0);
    }
    eq_of_points(cube_point, challenges)
}

fn fold_vec(table: &mut Vec<F128>, r: F128) {
    let half = table.len() / 2;
    for k in 0..half {
        let (even, odd) = (table[2 * k], table[2 * k + 1]);
        table[k] = even + r * (even + odd);
    }
    table.truncate(half);
}

fn fold_tables(cells: &mut [F128], cells_per_table: usize, live: usize, r: F128) {
    cells.par_chunks_mut(cells_per_table).for_each(|table| {
        let (live, _rest) = table.split_at_mut(live);
        let half = live.len() / 2;
        for k in 0..half {
            let (even, odd) = (live[2 * k], live[2 * k + 1]);
            live[k] = even + r * (even + odd);
        }
    });
}
