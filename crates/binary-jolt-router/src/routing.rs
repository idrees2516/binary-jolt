//! The routing checks of the BinaryRouter: the shift-extension and
//! sub-word-store tensors' zero-checks.
//!
//! One routing check proves a target bit table `T` is the routing `R(S)` of
//! a source bit table `S`: every target equals the source bit or public
//! constant its [`crate::tensor::RoutingTable`] entry reads. The check is
//! two sum-checks in the Spartan family's shape:
//!
//! - the outer zero-check over the target cube: the claimed total is zero,
//!   the weight is the public equality table `eq(τ, ·)`, the summand is
//!   `eq(τ, t)·(T[t] ⊕ V[t])` of degree 2, where `V` is the routed table
//!   the prover materializes. It leaves the two claims `T(r)` and `V(r)` at
//!   the bound point, tied by the verifier's balance
//!   `eq(τ, r)·(T(r) ⊕ V(r)) = 0`.
//! - the inner source fold over the source cube: the routed claim `V(r)`
//!   decomposes over the source table as `V(r) = w·S ⊕ e`, where `w` is
//!   the public fold weight — the equality weights of the targets that read
//!   each source — and `e` is the public extension part the unrouted
//!   targets contribute. One degree-2 sum-check with the summand
//!   `w[j]·S[j]` discharges the routed claim and ends in the ordinary
//!   multilinear opening `S(ρ)` the caller authenticates.
//!
//! Both round-zero paths are exact without field multiplications: the
//! summand's non-`eq` factors are bits, so their products with the weight
//! become conditional adds in characteristic two.
//!
//! The sub-word stores carry the increment check: the `Inc` marks of
//! [`crate::tensor::IncTimeline`] — the one-hot rows of the stores that hit
//! each word — advance one store at a time, and one degree-2 zero-check of
//! the timeline's residual `marks' ⊕ marks ⊕ hit_row` forces it. The marks
//! are the exact characteristic-two form of the counters: a word's mark row
//! is the XOR of the one-hot rows of the stores that wrote it, its
//! popcount is the `Inc` counter, and the integer carry relation the
//! numeric view would need stays the netlist's own job.
//!
//! # Security
//!
//! The checks are completeness- and soundness-critical protocols without a
//! Fiat-Shamir analysis: the [`Challenger`] contract is the caller's, as
//! in the Keccak and SHA-256 GKR crates. The returned [`RoutingClaims`] are
//! ordinary multilinear evaluations of the caller's tables — the target at
//! the outer point, the source at the fold point — and the increment
//! residual's claim is zero; authenticate them before accepting. No PCS is
//! supplied.

use crate::tensor::{IncTimeline, RoutingTable};
use crate::{ProveError, VerifierError};
use crate::F128;

/// The transcript domain label.
pub const ROUTER_DOMAIN: &[u8] = b"binary-jolt-router-v1";

/// The challenger contract: injective observations, uniform challenges.
///
/// Callers bind their commitment digest before the first sample on either side.
pub trait Challenger {
    /// Observe one field element.
    fn observe(&mut self, value: &F128);
    /// Observe raw bytes.
    fn observe_bytes(&mut self, bytes: &[u8]);
    /// Draw one uniform challenge conditioned on all observations so far.
    fn challenge(&mut self) -> F128;
}

/// One routing proof: the outer zero-check, its two claims, and the
/// source fold that discharges the routed one.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RoutingProof {
    /// One quadratic message per outer round, as coefficients `[c0, c1, c2]`.
    pub outer_messages: Vec<[F128; 3]>,
    /// The target's claimed evaluation `T(r)` at the outer bound point.
    pub target_claim: F128,
    /// The routed table's claimed evaluation `V(r)`; discharged by the fold.
    pub routed_claim: F128,
    /// One quadratic message per fold round, as coefficients `[d0, d1, d2]`.
    pub inner_messages: Vec<[F128; 3]>,
    /// The source's claimed evaluation `S(ρ)` at the fold's bound point.
    pub source_claim: F128,
}

/// The two openings a routing check leaves the caller to authenticate.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RoutingClaims {
    /// The target table's opening point.
    pub target_point: Vec<F128>,
    /// The target table's claimed evaluation there.
    pub target_value: F128,
    /// The source table's opening point.
    pub source_point: Vec<F128>,
    /// The source table's claimed evaluation there.
    pub source_value: F128,
}

/// One increment proof: the timeline's zero-check and its residual claim.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IncProof {
    /// One quadratic message per round, as coefficients `[c0, c1, c2]`.
    pub messages: Vec<[F128; 3]>,
    /// The residual's claimed evaluation at the bound point: zero.
    pub residual_claim: F128,
}

/// One increment check's bound point, for authenticating the residual claim.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IncClaims {
    /// The residual table's opening point.
    pub point: Vec<F128>,
}

fn zero() -> F128 {
    F128::from_raw(0)
}

fn one() -> F128 {
    F128::from_raw(1)
}

fn size_log(count: usize) -> Option<usize> {
    if count.is_power_of_two() {
        Some(count.ilog2() as usize)
    } else {
        None
    }
}

fn lift(bits: &[bool]) -> Vec<F128> {
    bits.iter()
        .map(|&bit| F128::from_raw(u128::from(u8::from(bit))))
        .collect()
}

/// The equality table of a point, least significant coordinate first.
fn eq_table(point: &[F128]) -> Vec<F128> {
    let mut table = vec![one()];
    for r in point {
        let not_r = one() + *r;
        let mut next = Vec::with_capacity(2 * table.len());
        for t in &table {
            next.push(*t * not_r);
        }
        for t in &table {
            next.push(*t * *r);
        }
        table = next;
    }
    table
}

/// `eq(τ, r)` for two points of equal length.
fn eq_of_points(tau: &[F128], r: &[F128]) -> F128 {
    let mut value = one();
    for (tau_i, r_i) in tau.iter().zip(r) {
        // (1 - tau)(1 - r) + tau*r, exact in characteristic two.
        value *= (one() + *tau_i) * (one() + *r_i) + *tau_i * *r_i;
    }
    value
}

/// Bind a table's leading (least significant) variable to `r`, in place.
fn fold(table: &mut Vec<F128>, r: F128) {
    let half = table.len() / 2;
    for k in 0..half {
        let (even, odd) = (table[2 * k], table[2 * k + 1]);
        table[k] = even + r * (even + odd);
    }
    table.truncate(half);
}

fn observe_head<T: Challenger>(challenger: &mut T, targets_log: usize, sources_log: usize) {
    challenger.observe_bytes(ROUTER_DOMAIN);
    challenger.observe(&F128::from_raw(u128::try_from(targets_log).unwrap_or(0)));
    challenger.observe(&F128::from_raw(u128::try_from(sources_log).unwrap_or(0)));
}

fn sample_point<T: Challenger>(challenger: &mut T, vars: usize) -> Vec<F128> {
    (0..vars).map(|_| challenger.challenge()).collect()
}

/// One degree-2 round message for the summand `w·(x ⊕ y)`.
///
/// Round zero — `x`, `y` still bits — is exact with conditional adds only;
/// the deeper rounds run the generic field path. Returns `[c0, c1, c2]`.
fn xor_weighted_message(w: &[F128], x: &[F128], y: &[F128], round_zero: bool) -> [F128; 3] {
    let mut message = [zero(), zero(), zero()];
    let half = w.len() / 2;
    if round_zero {
        for k in 0..half {
            let (w0, w1) = (w[2 * k], w[2 * k + 1]);
            let dw = w1 + w0;
            let c0 = (x[2 * k] == one()) ^ (y[2 * k] == one());
            let dc = (x[2 * k + 1] == one())
                ^ (x[2 * k] == one())
                ^ (y[2 * k + 1] == one())
                ^ (y[2 * k] == one());
            if c0 {
                message[0] += w0;
                message[1] += dw;
            }
            if dc {
                message[1] += w0;
                message[2] += dw;
            }
        }
    } else {
        for k in 0..half {
            let (w0, w1) = (w[2 * k], w[2 * k + 1]);
            let (x0, x1) = (x[2 * k], x[2 * k + 1]);
            let (y0, y1) = (y[2 * k], y[2 * k + 1]);
            let (dw, dx, dy) = (w1 + w0, x1 + x0, y1 + y0);
            let c0 = x0 + y0;
            message[0] += w0 * c0;
            message[1] += w0 * dx + w0 * dy + dw * c0;
            message[2] += dw * dx + dw * dy;
        }
    }
    message
}

/// One degree-2 round message for the summand `w·s` with a single factor.
///
/// Round zero — `s` still bits — is exact with conditional adds only.
fn weighted_message(w: &[F128], s: &[F128], round_zero: bool) -> [F128; 3] {
    let mut message = [zero(), zero(), zero()];
    let half = w.len() / 2;
    if round_zero {
        for k in 0..half {
            let (w0, w1) = (w[2 * k], w[2 * k + 1]);
            let dw = w1 + w0;
            let s0 = (s[2 * k] == one());
            let ds = (s[2 * k + 1] == one()) ^ (s[2 * k] == one());
            if s0 {
                message[0] += w0;
                message[1] += dw;
            }
            if ds {
                message[1] += w0;
                message[2] += dw;
            }
        }
    } else {
        for k in 0..half {
            let (w0, w1) = (w[2 * k], w[2 * k + 1]);
            let (s0, s1) = (s[2 * k], s[2 * k + 1]);
            let (dw, ds) = (w1 + w0, s1 + s0);
            message[0] += w0 * s0;
            message[1] += w0 * ds + dw * s0;
            message[2] += dw * ds;
        }
    }
    message
}

/// The extension part: the equality weights of the unrouted true constants.
fn extension_part(routing: &RoutingTable, eq_bound: &[F128]) -> F128 {
    let mut part = zero();
    for (target, eq_value) in eq_bound.iter().enumerate() {
        if routing.source_of(target).is_none() && routing.constant_of(target) {
            part += *eq_value;
        }
    }
    part
}

/// Prove one routing: the target table is the routing of the source table.
///
/// Bind the commitment digests of both tables to the challenger before
/// calling. The proof opens the target at the outer point and the source at
/// the fold point; the caller authenticates both values, as
/// [`verify_routing`] returns.
///
/// # Errors
/// Returns [`ProveError`] for tables that do not match the routing's
/// dimensions, or when the routed residual does not vanish — in which case
/// no proof exists.
pub fn prove_routing<T: Challenger>(
    challenger: &mut T,
    routing: &RoutingTable,
    source: &[bool],
    target: &[bool],
) -> Result<RoutingProof, ProveError> {
    let targets_log = size_log(routing.targets()).ok_or(ProveError::Shape)?;
    let sources_log = size_log(routing.sources()).ok_or(ProveError::Shape)?;
    if source.len() != routing.sources() || target.len() != routing.targets() {
        return Err(ProveError::InputLength);
    }
    let routed = routing.routed(source);
    if routed
        .iter()
        .zip(target)
        .any(|(routed_bit, target_bit)| routed_bit != target_bit)
    {
        return Err(ProveError::NonVanishing);
    }

    observe_head(challenger, targets_log, sources_log);
    let tau = sample_point(challenger, targets_log);

    // The outer zero-check: eq(tau) * (T + V) over the target cube.
    let mut w = eq_table(&tau);
    let mut t = lift(target);
    let mut v = lift(&routed);
    let mut outer_messages = Vec::with_capacity(targets_log);
    let mut bound = Vec::with_capacity(targets_log);
    for round in 0..targets_log {
        let message = xor_weighted_message(&w, &t, &v, round == 0);
        for value in &message {
            challenger.observe(value);
        }
        let r = challenger.challenge();
        bound.push(r);
        fold(&mut w, r);
        fold(&mut t, r);
        fold(&mut v, r);
        outer_messages.push(message);
    }
    let target_claim = t[0];
    let routed_claim = v[0];

    // The inner source fold over the source cube: w[j] * S[j].
    let eq_bound = eq_table(&bound);
    let mut weight = routing.fold_weight(&eq_bound);
    let mut s = lift(source);
    let mut inner_messages = Vec::with_capacity(sources_log);
    for round in 0..sources_log {
        let message = weighted_message(&weight, &s, round == 0);
        for value in &message {
            challenger.observe(value);
        }
        let r = challenger.challenge();
        fold(&mut weight, r);
        fold(&mut s, r);
        inner_messages.push(message);
    }
    let source_claim = s[0];

    Ok(RoutingProof {
        outer_messages,
        target_claim,
        routed_claim,
        inner_messages,
        source_claim,
    })
}

/// Verify one routing proof.
///
/// The routing is public: the verifier reconstructs the fold weight from
/// the routing and the proof's bound points. Returns the two openings the
/// caller must authenticate — the target table at the outer point, the
/// source table at the fold point.
///
/// # Errors
/// Returns [`VerifierError`] for a malformed proof, an unbalanced
/// sum-check, or a claim inconsistent with the routing.
pub fn verify_routing<T: Challenger>(
    routing: &RoutingTable,
    proof: &RoutingProof,
    challenger: &mut T,
) -> Result<RoutingClaims, VerifierError> {
    let targets_log = size_log(routing.targets()).ok_or(VerifierError::Shape)?;
    let sources_log = size_log(routing.sources()).ok_or(VerifierError::Shape)?;

    observe_head(challenger, targets_log, sources_log);
    let tau = sample_point(challenger, targets_log);

    // The outer zero-check: p(0) + p(1) = c1 + c2 in characteristic two.
    if proof.outer_messages.len() != targets_log {
        return Err(VerifierError::MessageCount);
    }
    let mut running = zero();
    let mut bound = Vec::with_capacity(targets_log);
    for message in &proof.outer_messages {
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

    // The outer's final balance: eq(tau, r) * (T(r) + V(r)) = running = 0.
    let eq_bound_value = eq_of_points(&tau, &bound);
    if running != eq_bound_value * (proof.target_claim + proof.routed_claim) {
        return Err(VerifierError::ClaimMismatch);
    }

    // The fold weight and the extension part at the bound point.
    let eq_bound = eq_table(&bound);
    let mut weight = routing.fold_weight(&eq_bound);
    let extension = extension_part(routing, &eq_bound);

    // The inner fold: claimed total routed_claim + extension_part.
    if proof.inner_messages.len() != sources_log {
        return Err(VerifierError::MessageCount);
    }
    let mut inner_running = proof.routed_claim + extension;
    let mut fold_point = Vec::with_capacity(sources_log);
    for message in &proof.inner_messages {
        for value in message {
            challenger.observe(value);
        }
        if inner_running != message[1] + message[2] {
            return Err(VerifierError::RoundMismatch);
        }
        let r = challenger.challenge();
        fold_point.push(r);
        let r2 = r * r;
        inner_running = message[0] + message[1] * r + message[2] * r2;
        fold(&mut weight, r);
    }

    // The fold's final balance: w(rho) * S(rho) = inner_running.
    if inner_running != weight[0] * proof.source_claim {
        return Err(VerifierError::ClaimMismatch);
    }

    Ok(RoutingClaims {
        target_point: bound,
        target_value: proof.target_claim,
        source_point: fold_point,
        source_value: proof.source_claim,
    })
}

/// Prove one increment check: the timeline's marks advance one store at a
/// time between `prev_marks` and `next_marks`, the one-hot row of `step`
/// marking the stored word.
///
/// The caller authenticates the residual claim — zero — against the two
/// mark tables and the public one-hot row.
///
/// # Errors
/// Returns [`ProveError`] when the residual does not vanish or the shapes
/// do not match.
pub fn prove_inc<T: Challenger>(
    challenger: &mut T,
    timeline: &IncTimeline,
    step: usize,
    prev_marks: &[bool],
    next_marks: &[bool],
) -> Result<IncProof, ProveError> {
    let words_log = size_log(timeline.words).ok_or(ProveError::Shape)?;
    if prev_marks.len() != timeline.words * 64 || next_marks.len() != timeline.words * 64 {
        return Err(ProveError::InputLength);
    }
    let hit_row = timeline.hit_row(step);
    let mut residual: Vec<bool> = Vec::with_capacity(timeline.words * 64);
    for w in 0..timeline.words {
        for b in 0..64 {
            residual.push(
                next_marks[w * 64 + b]
                    ^ prev_marks[w * 64 + b]
                    ^ hit_row[w * 64 + b],
            );
        }
    }
    if residual.iter().any(|&bit| bit) {
        return Err(ProveError::Increment);
    }

    challenger.observe_bytes(ROUTER_DOMAIN);
    challenger.observe(&F128::from_raw(u128::try_from(words_log).unwrap_or(0)));
    challenger.observe(&F128::from_raw(u128::try_from(step).unwrap_or(0)));
    let tau = sample_point(challenger, words_log);

    let mut w = eq_table(&tau);
    let mut r = lift(&residual);
    let mut messages = Vec::with_capacity(words_log);
    for round in 0..words_log {
        let message = weighted_message(&w, &r, round == 0);
        for value in &message {
            challenger.observe(value);
        }
        let challenge = challenger.challenge();
        fold(&mut w, challenge);
        fold(&mut r, challenge);
        messages.push(message);
    }
    let residual_claim = r[0];

    Ok(IncProof {
        messages,
        residual_claim,
    })
}

/// Verify one increment proof.
///
/// Returns the residual table's opening point; the caller authenticates
/// the claim — zero — against the mark tables and the public one-hot row.
///
/// # Errors
/// Returns [`VerifierError`] for a malformed or unbalanced proof.
pub fn verify_inc<T: Challenger>(
    timeline: &IncTimeline,
    step: usize,
    proof: &IncProof,
    challenger: &mut T,
) -> Result<IncClaims, VerifierError> {
    let words_log = size_log(timeline.words).ok_or(VerifierError::Shape)?;
    challenger.observe_bytes(ROUTER_DOMAIN);
    challenger.observe(&F128::from_raw(u128::try_from(words_log).unwrap_or(0)));
    challenger.observe(&F128::from_raw(u128::try_from(step).unwrap_or(0)));
    let tau = sample_point(challenger, words_log);

    if proof.messages.len() != words_log {
        return Err(VerifierError::MessageCount);
    }
    let mut running = zero();
    let mut bound = Vec::with_capacity(words_log);
    for message in &proof.messages {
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
    let eq_bound_value = eq_of_points(&tau, &bound);
    if running != eq_bound_value * proof.residual_claim {
        return Err(VerifierError::ClaimMismatch);
    }
    if proof.residual_claim != zero() {
        return Err(VerifierError::ClaimMismatch);
    }
    Ok(IncClaims { point: bound })
}

/// The deterministic test challenger, for tests and examples only.
#[cfg(feature = "test-utils")]
pub mod test_challenger {
    use super::Challenger;
    use crate::F128;

    /// A deterministic challenger that mixes observations into a 64-bit state
    /// and draws challenges from a counter. Test use only: its challenges are
    /// not cryptographically uniform.
    #[derive(Clone, Debug)]
    pub struct TestChallenger {
        state: u64,
        counter: u64,
    }

    impl Default for TestChallenger {
        fn default() -> Self {
            Self::new()
        }
    }

    impl TestChallenger {
        /// A fresh challenger.
        pub fn new() -> Self {
            Self {
                state: 0x9e37_79b9_7f4a_7c15,
                counter: 0,
            }
        }

        fn absorb(&mut self, bytes: &[u8]) {
            for byte in bytes {
                self.state = self
                    .state
                    .wrapping_mul(0x100_0000_01b3)
                    .wrapping_add(u64::from(*byte));
                self.state ^= self.state >> 29;
            }
        }
    }

    impl Challenger for TestChallenger {
        fn observe(&mut self, value: &F128) {
            self.absorb(&value.to_raw().to_le_bytes());
        }

        fn observe_bytes(&mut self, bytes: &[u8]) {
            let framed = bytes.len().to_le_bytes();
            self.absorb(&framed);
            self.absorb(bytes);
        }

        fn challenge(&mut self) -> F128 {
            self.counter = self.counter.wrapping_add(1);
            let mut z = self.state ^ self.counter.wrapping_mul(0x9e37_79b9_7f4a_7c15);
            z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
            z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
            z ^= z >> 31;
            let low = z ^ z.wrapping_mul(0xd1b5_4a32_d192_ed03);
            let high = low.rotate_left(37) ^ z.wrapping_add(0x1656_67f1_9e37_79f9);
            F128::from_raw(u128::from(high) << 64 | u128::from(low))
        }
    }
}
