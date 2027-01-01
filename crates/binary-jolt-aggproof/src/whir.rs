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
//!    one flat cell vector, **two cells per WHIR row** (the even cell's
//!    128 bits in the low columns, the odd cell's in the high columns, so
//!    a row's index is the stacked cell index without its parity bit),
//!    committed under the pcs commit entry.
//! 2. **The reducing sum-check**: both properties the batch owes — every
//!    residual table vanishes, every evaluation claim is a true evaluation
//!    — are linear functionals of the stacked witness. Batched under the
//!    transcript's challenges into one functional
//!    `Σ_t a_t·Σ_c eq(τ_t, c)·W(t, c) = initial` (the selector equality σ
//!    over the residual tables, the powers of β over the claims at their
//!    own points, γ keeping the two apart), one walk over the stacked cube
//!    — the `k` cell rounds, then the table rounds — reduces it to the
//!    cell extension's value `W̃(ρ_C, ρ_J)` times the weight extension at
//!    the point. No per-member walk is needed: the walks of the deferred
//!    modes exist because that mode has no commitment to reduce to.
//! 3. **The bit-column opening**: that value is the α-weighted sum of the
//!    bit columns' extensions at the row point — the low half for the even
//!    cells, the high half for the odd, the first cell challenge selecting
//!    between them — and one WHIR opening authenticates all 256 columns at
//!    that point: the claim absorbs the row point and the column values,
//!    draws the column point, and opens. The verifier closes with
//!    `(Σ_b x^b·v_b)·A(ρ) = running`.
//!
//! The transcripts compose: the lane challenger binds the WHIR root
//! through the statement and draws the walks', γ's and the reducing
//! rounds' challenges; the WHIR section runs on its own
//! [`BinaryJoltTranscript`], with the row point absorbed as a public
//! input — the same sequence on both sides.

use std::sync::Arc;

use binary_jolt_pcs::backend::CommitPlan;
use binary_jolt_pcs::commit::{commit_with_plan, ProverState};
use binary_jolt_pcs::open::open;
use binary_jolt_twist::shout::{eq_of_points, eq_table, evaluate_table, pair_message};
use binary_jolt_twist::twist::Challenger;
use binary_jolt_twist::F128;
use binary_jolt_verifier::commitment::{BitsCommitmentScheme, BitsGeometry, BitsOpening};
use binary_jolt_verifier::hash_suite::HashSuite;
use binary_jolt_verifier::transcript::BinaryJoltTranscript;
use binary_jolt_verifier::whir::challenge::append_elements;
use binary_jolt_verifier::whir::params::{ParameterSet, TraceOpening};
use binary_jolt_verifier::whir::wire::{WhirCommitment, WhirOpeningProof};
use binary_jolt_verifier::whir::WhirBits;
use jolt_transcript::{FieldTranscript, Transcript};
use rayon::prelude::*;

use crate::challenger::LaneChallenger;
use crate::profile::{Member, Profile};

/// The WHIR section's transcript domain label.
pub const WHIR_DOMAIN: &[u8] = b"binary-jolt-aggproof/whir/v1";

/// The binding's Merkle hash suite: Keccak-256 — the EVM `keccak256`
/// precompile's hash — so an on-chain verifier prices the whole tree at the
/// precompile instead of re-implementing SHA3-256 in the EVM.
pub const HASH_SUITE: HashSuite = HashSuite::Keccak256;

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

/// One table's weight in the combined functional: the batch scalar and the
/// cell point its equality weights follow.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TableWeight {
    /// The batch scalar `a_t`.
    pub scalar: F128,
    /// The cell point `τ_t`: cell `c` of the table weighs `eq(τ_t, c)`.
    pub point: Vec<F128>,
}

/// The combined functional the reducing sum-check proves over the stacked
/// witness: `Σ_t a_t · Σ_c eq(τ_t, c) · W(t, c) = initial` — the residual
/// tables' vanishing (every cell zero) and the evaluation claims' truth,
/// batched under the transcript's challenges into one linear functional.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LeftoverWeights {
    /// One weight per padded table; the padding tables carry the zero scalar.
    pub tables: Vec<TableWeight>,
    /// The functional's public value.
    pub initial: F128,
}

/// The stacked table count, zero-padded to a power of two.
#[must_use]
pub fn padded_tables(profile: &Profile, members: usize) -> usize {
    (members * (profile.residuals_per_member + profile.evaluations_per_member))
        .next_power_of_two()
        .max(1)
}

/// The log of the residual table count — the selector point's length; zero
/// when the profile carries no residuals.
#[must_use]
pub fn selector_log(profile: &Profile, members: usize) -> usize {
    let residuals = members * profile.residuals_per_member;
    if residuals == 0 {
        0
    } else {
        residuals.ilog2() as usize
    }
}

/// Draws a point of `len` field challenges.
pub fn draw_point(challenger: &mut LaneChallenger, len: usize) -> Vec<F128> {
    (0..len).map(|_| challenger.challenge()).collect()
}

/// The bits geometry of a batch: one row per pair of cells.
#[must_use]
pub fn geometry(profile: &Profile, members: usize) -> BitsGeometry {
    BitsGeometry {
        log_rows: profile.cells_log - 1 + padded_tables(profile, members).ilog2() as usize,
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

/// The cells as WHIR rows: two cells per row — the even cell's 128 bits in
/// the low columns, the odd cell's in the high columns — filled in place,
/// so no row carries a zero half.
#[must_use]
pub fn cell_rows(cells: &[F128]) -> Arc<[[u64; 4]]> {
    let mut rows: Arc<[[u64; 4]]> = vec![[0_u64; 4]; cells.len() / 2].into();
    if let Some(slots) = Arc::get_mut(&mut rows) {
        slots
            .par_iter_mut()
            .zip(cells.par_chunks_exact(2))
            .for_each(|(row, pair)| {
                let even = pair[0].to_raw();
                let odd = pair[1].to_raw();
                *row = [
                    even as u64,
                    (even >> 64) as u64,
                    odd as u64,
                    (odd >> 64) as u64,
                ];
            });
    }
    rows
}

/// Commits the rows on a fresh domain-labelled transcript, under
/// [`HASH_SUITE`].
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
    let plan = CommitPlan::trace(geometry, ParameterSet::default(), TraceOpening::Public)?
        .with_hash_suite(HASH_SUITE);
    let (commitment, state) = commit_with_plan(plan, rows, &mut transcript)?;
    Ok((commitment, state, transcript))
}

/// The claim section and the opening: the row point — the stacked point
/// without its first coordinate — and the column values absorbed, the
/// column point drawn, the proof.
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
        HASH_SUITE,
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
/// extension, the equality-weighted sum over the rows' bits. The row point
/// is the stacked point without its parity bit — the cell index's low bit —
/// so the cell weights here are over the cell index's remaining bits.
///
/// The accumulation rides F₂₁₂₈'s XOR addition over the set bits of each
/// row's two halves, the workers' accumulators merged exactly.
#[must_use]
pub fn column_values(
    rows: &Arc<[[u64; 4]]>,
    profile: &Profile,
    cube_point: &[F128],
    index_point: &[F128],
) -> Vec<F128> {
    let rows_per_table = 1_usize << (profile.cells_log - 1);
    let tables = rows.len() / rows_per_table;
    let cube_weights = eq_table(&cube_point[1..]);
    let index_weights = eq_table(index_point);
    // Enough tables per worker that zeroing its accumulator is amortized.
    const TABLES_PER_WORKER: usize = 256;
    let accumulators: Vec<[u128; 256]> = (0..tables)
        .into_par_iter()
        .step_by(TABLES_PER_WORKER)
        .map(|first| {
            let mut acc = [0_u128; 256];
            for table in first..(first + TABLES_PER_WORKER).min(tables) {
                let table_weight = index_weights[table];
                for (row, cell_weight) in rows[table * rows_per_table..][..rows_per_table]
                    .iter()
                    .zip(&cube_weights)
                {
                    let weight = (table_weight * *cell_weight).to_raw();
                    let even = u128::from(row[0]) | u128::from(row[1]) << 64;
                    let odd = u128::from(row[2]) | u128::from(row[3]) << 64;
                    let mut bits = even;
                    while bits != 0 {
                        acc[bits.trailing_zeros() as usize] ^= weight;
                        bits &= bits - 1;
                    }
                    let mut bits = odd;
                    while bits != 0 {
                        acc[128 + bits.trailing_zeros() as usize] ^= weight;
                        bits &= bits - 1;
                    }
                }
            }
            acc
        })
        .collect();
    let merged = accumulators.iter().fold([0_u128; 256], |mut acc, part| {
        for (slot, value) in acc.iter_mut().zip(part) {
            *slot ^= *value;
        }
        acc
    });
    merged.iter().map(|raw| F128::from_raw(*raw)).collect()
}

/// The cell extension's value at the stacked point from the column values:
/// the α-weighted low half is the even cells' part, the high half the odd
/// cells', and the parity challenge — the stacked point's first coordinate,
/// which selected between the two cells of each row — combines them.
#[must_use]
pub fn column_claim(columns: &[F128], parity: F128) -> F128 {
    let (mut even, mut odd) = (F128::from_raw(0), F128::from_raw(0));
    let highs = columns.iter().skip(128);
    for (bit, (low, high)) in columns.iter().zip(highs).enumerate() {
        let scale = F128::from_raw(1_u128 << bit);
        even += scale * *low;
        odd += scale * *high;
    }
    even + parity * (even + odd)
}

/// Proves the reducing sum-check: the combined leftover functional over
/// the stacked cells, folded in place. Returns the proof and the row
/// point — the cell challenges first, then the table challenges.
#[must_use]
pub fn prove_reduce(
    challenger: &mut LaneChallenger,
    cells: &mut [F128],
    profile: &Profile,
    weights: &LeftoverWeights,
) -> (ReduceProof, Vec<F128>) {
    let cells_per_table = 1_usize << profile.cells_log;
    let tables = cells.len() / cells_per_table;
    // Every table's equality vector, built in place — one multiplication
    // per entry, `t·(1+p) = t + t·p` — and folded alongside its cells.
    let mut eqs = vec![F128::from_raw(0); cells.len()];
    eqs.par_chunks_mut(cells_per_table)
        .zip(&weights.tables)
        .for_each(|(slot, weight)| {
            let mut live = 1;
            slot[0] = F128::from_raw(1);
            for p in &weight.point {
                for i in 0..live {
                    let even = slot[i];
                    let odd = even * *p;
                    slot[i] = even + odd;
                    slot[live + i] = odd;
                }
                live *= 2;
            }
        });
    let mut rounds = Vec::with_capacity(profile.cells_log + tables.ilog2() as usize);
    let mut point = Vec::with_capacity(profile.cells_log + tables.ilog2() as usize);

    // The cell rounds: every table pairs with its own equality vector.
    for round in 0..profile.cells_log {
        let live = cells_per_table >> round;
        let message = (0..tables)
            .into_par_iter()
            .map(|table| {
                let slice = &cells[table * cells_per_table..table * cells_per_table + live];
                let eq = &eqs[table * cells_per_table..table * cells_per_table + live];
                let part = pair_message(eq, slice);
                let weight = weights.tables[table].scalar;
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
        fold_tables(&mut eqs, cells_per_table, live, r);
        rounds.push(message);
    }

    // The table rounds: each table's folded scalar against its weighted
    // index entry — the batch scalar times the equality at the cell point.
    let mut scalars: Vec<F128> = (0..tables)
        .into_par_iter()
        .map(|table| cells[table * cells_per_table])
        .collect();
    let mut index: Vec<F128> = (0..tables)
        .into_par_iter()
        .map(|table| weights.tables[table].scalar * eqs[table * cells_per_table])
        .collect();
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

/// Verifies the reducing sum-check, returning the stacked point, the running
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
    proof: &ReduceProof,
) -> Result<(Vec<F128>, F128, F128), BindingError> {
    let tables = padded_tables(profile, members);
    let rounds = profile.cells_log + tables.ilog2() as usize;
    if proof.rounds.len() != rounds
        || weights.tables.len() != tables
        || weights
            .tables
            .iter()
            .any(|weight| weight.point.len() != profile.cells_log)
    {
        return Err(BindingError::Reduce);
    }
    let mut running = weights.initial;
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
    let index: Vec<F128> = weights
        .tables
        .par_iter()
        .map(|weight| weight.scalar * eq_of_points(&weight.point, cube_point))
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
