//! BinaryTwist: the batched evaluation check, `m` claims at distinct
//! points through one degree-2 sum-check and one folded opening.
//!
//! The aggregation lane's leftover openings come at *distinct* points —
//! the compression proof's flat-table opening at its point, the routing
//! proof's target and source openings at theirs — and the twist gathers
//! them: for every claim `(T_j, r_j, v_j)` the walk proves
//!
//! ```text
//! Σ_j ρ_j·v_j = Σ_x  Σ_j ρ_j·T_j(x)·eq(r_j, x)
//! ```
//!
//! one degree-2 sum-check over the members' common cube whose summand is
//! the challenge-weighted sum of the members' products with their own
//! equality tables. The walk moves every claim to the *common* bound
//! point: its final balance ties the running value to the member claims
//! `u_j = T_j(ρ)` the proof states. The second stage then folds the moved
//! claims — challenge weights `w_j`, one fold — into a single value
//! `Σ_j w_j·u_j`, and the caller authenticates that one value as the
//! evaluation, at the bound point, of the challenge-weighted member
//! combination `Σ_j w_j·T_j`: one extension evaluation in place of `m`.
//!
//! The Frobenius algebra serves the prover's lane arithmetic here: the
//! members' products ride the packed lanes the
//! [`frobenius`](crate::frobenius) module's automorphisms certify, and the
//! round messages are computed once per round for the whole batch — the
//! members share the walk.
//!
//! # Security
//!
//! The check is a completeness- and soundness-critical protocol without a
//! Fiat-Shamir analysis: the [`Challenger`] contract is the caller's, as
//! in the Keccak and SHA-256 GKR crates. The fold's leftover — one point,
//! one weight vector, one value — is an ordinary multilinear evaluation of
//! the challenge-weighted member combination; the caller authenticates it
//! against its commitment before accepting. No PCS is supplied.

use crate::shout::{eq_of_points, eq_table, fold, pair_message, zero};
use crate::{ProveError, VerifierError, F128};

pub use crate::shout::evaluate_table;

/// The transcript domain label.
pub const TWIST_DOMAIN: &[u8] = b"binary-jolt-twist-v1";

/// The challenger contract: injective observations, uniform challenges.
///
/// Callers bind their commitment digest before the first sample on either
/// side.
pub trait Challenger {
    /// Observe one field element.
    fn observe(&mut self, value: &F128);
    /// Observe raw bytes.
    fn observe_bytes(&mut self, bytes: &[u8]);
    /// Draw one uniform challenge conditioned on all observations so far.
    fn challenge(&mut self) -> F128;
}

/// One twist proof: the batched walk's round messages, the moved member
/// claims, the second-stage fold weights and the folded value.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TwistProof {
    /// One quadratic message per round of the batched walk, as
    /// coefficients `[c0, c1, c2]`.
    pub round_messages: Vec<[F128; 3]>,
    /// The moved claims `u_j = T_j(ρ)` at the walk's bound point.
    pub member_claims: Vec<F128>,
    /// The second-stage fold weights `w_j` — the transcript's own,
    /// restated for the caller's authentication.
    pub fold_weights: Vec<F128>,
    /// The folded value `Σ_j w_j·u_j`.
    pub folded_claim: F128,
}

/// The opening a twist leaves the caller to authenticate: one evaluation
/// of the challenge-weighted member combination at the bound point.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TwistClaims {
    /// The members' common bound point.
    pub point: Vec<F128>,
    /// The second-stage fold weights `w_j`.
    pub weights: Vec<F128>,
    /// The claimed evaluation of the weighted combination there.
    pub value: F128,
}

/// One twist walk proof: the batched walk's round messages alone, for a
/// caller that authenticates the walk's final balance against its own
/// commitment to the members — the moved claims never enter the proof.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TwistWalk {
    /// One quadratic message per round of the batched walk, as
    /// coefficients `[c0, c1, c2]`.
    pub round_messages: Vec<[F128; 3]>,
}

/// The opening a twist walk leaves the caller: the bound point, the
/// functional's per-member weights and the walk's final value, so the
/// caller proves `Σ_j weights_j·T_j(point) = value` against its
/// commitment.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TwistWalkClaims {
    /// The members' common bound point.
    pub point: Vec<F128>,
    /// The functional's per-member weights `ρ_j·eq(r_j, point)`.
    pub weights: Vec<F128>,
    /// The walk's final value: the weighted sum of the members'
    /// evaluations at the bound point.
    pub value: F128,
}

fn size_log(count: usize) -> Option<usize> {
    count.is_power_of_two().then(|| count.ilog2() as usize)
}

fn observe_head<T: Challenger>(challenger: &mut T, members_log: usize, cells_log: usize) {
    challenger.observe_bytes(TWIST_DOMAIN);
    challenger.observe(&F128::from_raw(u128::try_from(members_log).unwrap_or(0)));
    challenger.observe(&F128::from_raw(u128::try_from(cells_log).unwrap_or(0)));
}

fn sample<T: Challenger>(challenger: &mut T, count: usize) -> Vec<F128> {
    (0..count).map(|_| challenger.challenge()).collect()
}

#[cfg(feature = "parallel")]
use rayon::prelude::*;

/// The members' tables, copied for the in-place folds.
fn owned_tables(tables: &[&[F128]]) -> Vec<Vec<F128>> {
    #[cfg(feature = "parallel")]
    return tables.par_iter().map(|table| table.to_vec()).collect();
    #[cfg(not(feature = "parallel"))]
    tables.iter().map(|table| table.to_vec()).collect()
}

/// The members' equality tables.
fn eq_tables(points: &[&[F128]]) -> Vec<Vec<F128>> {
    #[cfg(feature = "parallel")]
    return points.par_iter().map(|point| eq_table(point)).collect();
    #[cfg(not(feature = "parallel"))]
    points.iter().map(|point| eq_table(point)).collect()
}

/// One member's weighted round message: `ρ_j·(T_j ⊙ eq_j)` as
/// `[c0, c1, c2]`.
fn weighted_message(table: &[F128], eq: &[F128], weight: F128) -> [F128; 3] {
    let part = pair_message(table, eq);
    [weight * part[0], weight * part[1], weight * part[2]]
}

fn add_messages(a: [F128; 3], b: [F128; 3]) -> [F128; 3] {
    [a[0] + b[0], a[1] + b[1], a[2] + b[2]]
}

/// The batched round message `Σ_j ρ_j·(T_j ⊙ eq_j)`. Every member's part
/// is independent: under the `parallel` feature the members split across
/// the pool, and the exact commutative field sum keeps the message
/// identical to the serial walk's.
fn batched_message(tables: &[Vec<F128>], eqs: &[Vec<F128>], weights: &[F128]) -> [F128; 3] {
    #[cfg(feature = "parallel")]
    return tables
        .par_iter()
        .zip(eqs)
        .zip(weights)
        .map(|((table, eq), weight)| weighted_message(table, eq, *weight))
        .reduce(|| [zero(), zero(), zero()], add_messages);
    #[cfg(not(feature = "parallel"))]
    tables
        .iter()
        .zip(eqs)
        .zip(weights)
        .map(|((table, eq), weight)| weighted_message(table, eq, *weight))
        .fold([zero(), zero(), zero()], add_messages)
}

/// Binds every table's leading variable to `r`, in place: the tables are
/// independent, so under the `parallel` feature they fold across the pool.
fn fold_all(tables: &mut [Vec<F128>], r: F128) {
    #[cfg(feature = "parallel")]
    tables.par_iter_mut().for_each(|table| fold(table, r));
    #[cfg(not(feature = "parallel"))]
    tables.iter_mut().for_each(|table| fold(table, r));
}

/// The challenge-weighted member combination `Σ_j w_j·T_j` — the table
/// whose single evaluation the caller authenticates.
#[must_use]
pub fn folded_table(members: &[&[F128]], weights: &[F128]) -> Vec<F128> {
    let cells = members.first().map_or(0, |first| first.len());
    let mut folded = vec![zero(); cells];
    for (member, weight) in members.iter().zip(weights) {
        for (i, value) in member.iter().enumerate() {
            folded[i] += *weight * *value;
        }
    }
    folded
}

/// Prove one twist: the batched evaluation claims of the members at
/// their distinct points.
///
/// Bind the commitment digests of the member tables to the challenger
/// before calling. The walk leaves one opening of the challenge-weighted
/// combination; the caller authenticates it against its commitment.
///
/// # Errors
/// Returns [`ProveError`] when the members' shapes do not form one cube,
/// a point does not match its table, or a claimed value is not the
/// member's true evaluation — in which case no proof exists.
pub fn prove_twist<T: Challenger>(
    challenger: &mut T,
    tables: &[&[F128]],
    points: &[&[F128]],
    values: &[F128],
) -> Result<TwistProof, ProveError> {
    let m = tables.len();
    if m == 0 || m > 1usize << crate::MAX_LOG_MEMBERS {
        return Err(ProveError::Shape);
    }
    if points.len() != m || values.len() != m {
        return Err(ProveError::InputLength);
    }
    let cells_log = size_log(tables[0].len()).ok_or(ProveError::Shape)?;
    if tables
        .iter()
        .any(|table| table.len() != 1usize << cells_log)
        || points.iter().any(|point| point.len() != cells_log)
    {
        return Err(ProveError::InputLength);
    }
    // An honest prover only proves true claims.
    for (j, (table, point)) in tables.iter().zip(points).enumerate() {
        if evaluate_table(table, point) != Some(values[j]) {
            return Err(ProveError::NonVanishing);
        }
    }

    let members_log = size_log(m).unwrap_or(0);
    observe_head(challenger, members_log, cells_log);
    let rho = sample(challenger, m);

    // The batched walk: the summand is Σ_j ρ_j·T_j(x)·eq(r_j, x) — one
    // degree-2 round message per round, every member riding the same
    // round.
    let mut ts: Vec<Vec<F128>> = owned_tables(tables);
    let mut es: Vec<Vec<F128>> = eq_tables(points);
    let mut round_messages = Vec::with_capacity(cells_log);
    let mut bound = Vec::with_capacity(cells_log);
    for _ in 0..cells_log {
        let message = batched_message(&ts, &es, &rho);
        for value in &message {
            challenger.observe(value);
        }
        let r = challenger.challenge();
        bound.push(r);
        fold_all(&mut ts, r);
        fold_all(&mut es, r);
        round_messages.push(message);
    }

    // The moved claims at the common bound point.
    let member_claims: Vec<F128> = ts.iter().map(|t| t[0]).collect();
    for claim in &member_claims {
        challenger.observe(claim);
    }
    let fold_weights = sample(challenger, m);
    let folded_claim = fold_weights
        .iter()
        .zip(&member_claims)
        .fold(zero(), |acc, (w, u)| acc + *w * *u);

    Ok(TwistProof {
        round_messages,
        member_claims,
        fold_weights,
        folded_claim,
    })
}

/// Prove one twist walk: the batched evaluation claims' walk, without the
/// moved-claims stage.
///
/// The transcript stops at the walk's last round — no member claims are
/// observed and no fold weights drawn — so the caller that authenticates
/// the walk's final balance against its commitment keeps the proof
/// logarithmic in the member count.
///
/// # Errors
/// Returns [`ProveError`] under the same conditions as [`prove_twist`].
pub fn prove_twist_walk<T: Challenger>(
    challenger: &mut T,
    tables: &[&[F128]],
    points: &[&[F128]],
    values: &[F128],
) -> Result<TwistWalk, ProveError> {
    let m = tables.len();
    if m == 0 || m > 1usize << crate::MAX_LOG_MEMBERS {
        return Err(ProveError::Shape);
    }
    if points.len() != m || values.len() != m {
        return Err(ProveError::InputLength);
    }
    let cells_log = size_log(tables[0].len()).ok_or(ProveError::Shape)?;
    if tables
        .iter()
        .any(|table| table.len() != 1usize << cells_log)
        || points.iter().any(|point| point.len() != cells_log)
    {
        return Err(ProveError::InputLength);
    }
    for (j, (table, point)) in tables.iter().zip(points).enumerate() {
        if evaluate_table(table, point) != Some(values[j]) {
            return Err(ProveError::NonVanishing);
        }
    }

    let members_log = size_log(m).unwrap_or(0);
    observe_head(challenger, members_log, cells_log);
    let rho = sample(challenger, m);

    let mut ts: Vec<Vec<F128>> = owned_tables(tables);
    let mut es: Vec<Vec<F128>> = eq_tables(points);
    let mut round_messages = Vec::with_capacity(cells_log);
    for _ in 0..cells_log {
        let message = batched_message(&ts, &es, &rho);
        for value in &message {
            challenger.observe(value);
        }
        let r = challenger.challenge();
        fold_all(&mut ts, r);
        fold_all(&mut es, r);
        round_messages.push(message);
    }

    Ok(TwistWalk { round_messages })
}

/// Verify one twist walk proof, returning the opening the caller proves
/// against its commitment: `Σ_j weights_j·T_j(point) = value`.
///
/// # Errors
/// Returns [`VerifierError`] for a malformed proof or an unbalanced
/// sum-check.
pub fn verify_twist_walk<T: Challenger>(
    challenger: &mut T,
    points: &[&[F128]],
    values: &[F128],
    proof: &TwistWalk,
) -> Result<TwistWalkClaims, VerifierError> {
    let m = points.len();
    if m == 0 || values.len() != m {
        return Err(VerifierError::Shape);
    }
    let cells_log = points[0].len();
    if points.iter().any(|point| point.len() != cells_log) {
        return Err(VerifierError::Shape);
    }
    if proof.round_messages.len() != cells_log {
        return Err(VerifierError::MessageCount);
    }

    observe_head(challenger, size_log(m).unwrap_or(0), cells_log);
    let rho = sample(challenger, m);

    let mut running = rho
        .iter()
        .zip(values)
        .fold(zero(), |acc, (weight, value)| acc + *weight * *value);
    let mut bound = Vec::with_capacity(cells_log);
    for message in &proof.round_messages {
        for value in message {
            challenger.observe(value);
        }
        if running != message[1] + message[2] {
            return Err(VerifierError::RoundMismatch);
        }
        let r = challenger.challenge();
        bound.push(r);
        let r2 = r * r;
        running = message[0] + message[1] * r + message[2] * r2;
    }

    let weights = rho
        .iter()
        .zip(points)
        .map(|(weight, point)| *weight * eq_of_points(point, &bound))
        .collect();
    Ok(TwistWalkClaims {
        point: bound,
        weights,
        value: running,
    })
}

/// Verify one twist proof.
///
/// The members' count, the cell count and the claimed values are the
/// statement's; the points are public. The verifier rebalances every
/// round, checks the final balance against the moved claims, and checks
/// the folded claim against the fold weights. Returns the opening the
/// caller must authenticate.
///
/// # Errors
/// Returns [`VerifierError`] for a malformed proof, an unbalanced
/// sum-check, or a claim inconsistent with the statement.
pub fn verify_twist<T: Challenger>(
    challenger: &mut T,
    points: &[&[F128]],
    values: &[F128],
    proof: &TwistProof,
) -> Result<TwistClaims, VerifierError> {
    let m = points.len();
    if m == 0 || values.len() != m || proof.member_claims.len() != m {
        return Err(VerifierError::Shape);
    }
    let cells_log = points[0].len();
    if points.iter().any(|point| point.len() != cells_log) {
        return Err(VerifierError::Shape);
    }
    if proof.round_messages.len() != cells_log {
        return Err(VerifierError::MessageCount);
    }

    observe_head(challenger, size_log(m).unwrap_or(0), cells_log);
    let rho = sample(challenger, m);

    // The claimed total is the challenge-weighted sum of the claims.
    let mut running = rho
        .iter()
        .zip(values)
        .fold(zero(), |acc, (weight, value)| acc + *weight * *value);
    let mut bound = Vec::with_capacity(cells_log);
    for message in &proof.round_messages {
        for value in message {
            challenger.observe(value);
        }
        if running != message[1] + message[2] {
            return Err(VerifierError::RoundMismatch);
        }
        let r = challenger.challenge();
        bound.push(r);
        let r2 = r * r;
        running = message[0] + message[1] * r + message[2] * r2;
    }

    // The final balance: the walk's value is the members' claims at the
    // bound point, each weighted by its challenge and its own equality
    // factor there.
    let expected = rho
        .iter()
        .zip(&proof.member_claims)
        .zip(points)
        .map(|((weight, claim), point)| *weight * *claim * eq_of_points(point, &bound))
        .fold(zero(), |acc, part| acc + part);
    if running != expected {
        return Err(VerifierError::ClaimMismatch);
    }

    // The second-stage fold: the moved claims, challenge weights, one
    // value.
    for claim in &proof.member_claims {
        challenger.observe(claim);
    }
    let weights = sample(challenger, m);
    let folded = weights
        .iter()
        .zip(&proof.member_claims)
        .fold(zero(), |acc, (w, u)| acc + *w * *u);
    if proof.folded_claim != folded {
        return Err(VerifierError::ClaimMismatch);
    }

    Ok(TwistClaims {
        point: bound,
        weights,
        value: proof.folded_claim,
    })
}
