//! The Flock zero-check kernel.
//!
//! A zero-check proves a residual table vanishes on its Boolean cube: the
//! claimed sum is zero, the weight is the public equality table
//! `eq(τ, ·)`, and the sum-check runs the summand
//! `eq(τ, x) · (a·b ⊕ c_o)` of degree 3. The kernel takes the three bit
//! tables over one cube — the two product inputs and the affine part, with
//! the output bit folded into `c_o` — and leaves the three claims at the
//! bound point, tied by the verifier's check
//! `value = eq(τ, r) · (A·B + C)`. Round zero's products ride the
//! RMFE-packed kernel, one field multiplication per sixteen cells, exactly
//! where the packing is exact on the bit tables; the deeper rounds run the
//! clear table-folding arithmetic.
//!
//! The kernel is a completeness- and soundness-critical protocol without a
//! Fiat-Shamir analysis: the [`Challenger`] contract is the caller's. The
//! claims it leaves are ordinary multilinear evaluations of the caller's
//! tables; authenticate them before accepting.

use crate::F128;
use binary_jolt_sha256_gkr::packed;

/// The transcript domain label.
pub const FLOCK_ZEROCHECK_DOMAIN: &[u8] = b"binary-jolt-flock-zerocheck-v1";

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

/// One zero-check proof: the cubic messages and the final claims.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ZerocheckProof {
    /// One cubic message per round, as coefficients `[c0, c1, c2, c3]`.
    pub messages: Vec<[F128; 4]>,
    /// The final claims `a`, `b`, `c_o` at the bound point.
    pub claims: [F128; 3],
}

/// One zero-check's bound point: the gate coordinates first (least
/// significant first), then the instance coordinates.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Bound {
    /// The bound cube's challenges, in binding order.
    pub challenges: Vec<F128>,
    /// How many leading challenges bound the low (gate) variables.
    pub low_vars: usize,
}

fn zero() -> F128 {
    F128::from_raw(0)
}

fn one() -> F128 {
    F128::from_raw(1)
}

/// The multilinear equality table of a point, least significant coordinate first.
pub(crate) fn eq_table(point: &[F128]) -> Vec<F128> {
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

/// The equality table evaluated at one index.
pub(crate) fn eq_at(point: &[F128], index: usize) -> F128 {
    let mut value = one();
    for (t, r) in point.iter().enumerate() {
        if (index >> t) & 1 == 1 {
            value *= *r;
        } else {
            value *= one() + *r;
        }
    }
    value
}

/// Bind a table's leading (least significant) variable to `r`, in place.
pub(crate) fn fold(table: &mut Vec<F128>, r: F128) {
    let half = table.len() / 2;
    for k in 0..half {
        let (even, odd) = (table[2 * k], table[2 * k + 1]);
        table[k] = even + r * (even + odd);
    }
    table.truncate(half);
}

/// Lift a bit table to field elements.
pub(crate) fn lift(bits: &[bool]) -> Vec<F128> {
    bits.iter()
        .map(|&bit| F128::from_raw(u128::from(u8::from(bit))))
        .collect()
}

/// The even-cell products of two bit tables, one field multiplication per
/// sixteen pairs through the RMFE-packed kernel.
pub(crate) fn round_zero_products(a: &[bool], b: &[bool]) -> Vec<F128> {
    let even_a: Vec<bool> = a.iter().step_by(2).copied().collect();
    let even_b: Vec<bool> = b.iter().step_by(2).copied().collect();
    packed::and_packed(&even_a, &even_b)
        .iter()
        .map(|&bit| F128::from_raw(u128::from(u8::from(bit))))
        .collect()
}

/// Prove that the residual `a·b ⊕ c_o` vanishes on the cube of `vars`
/// variables, weighted by `eq(τ, ·)`.
///
/// The tables are bit tables over the cube, least significant variable first.
/// The claimed sum is zero; the prover computes the messages and the verifier
/// checks them against the public weight. The returned proof's claims are
/// the tables' evaluations at the bound point, and the returned challenges
/// are the bound point itself, in binding order.
///
/// # Errors
/// Returns [`crate::ProveError::NonVanishing`] when the residual does not
/// vanish, in which case no proof exists.
pub fn prove_zerocheck<T: Challenger>(
    challenger: &mut T,
    tau: &[F128],
    a_bits: &[bool],
    b_bits: &[bool],
    c_bits: &[bool],
    vars: usize,
) -> Result<(ZerocheckProof, Vec<F128>), crate::ProveError> {
    let w = eq_table(tau);
    if w.len() != 1usize << vars {
        return Err(crate::ProveError::Shape);
    }
    let products = round_zero_products(a_bits, b_bits);
    let [a, b, c] = [lift(a_bits), lift(b_bits), lift(c_bits)];
    let sumcheck = cubic_sumcheck(challenger, w, a, b, c, products, vars);
    let balance = sumcheck.messages[0][1] + sumcheck.messages[0][2] + sumcheck.messages[0][3];
    if balance != zero() {
        return Err(crate::ProveError::NonVanishing);
    }
    for claim in &sumcheck.claims {
        challenger.observe(claim);
    }
    Ok((
        ZerocheckProof {
            messages: sumcheck.messages,
            claims: sumcheck.claims,
        },
        sumcheck.challenges,
    ))
}

/// The cubic table-folding sum-check with the public weight and three tables;
/// round zero's even-cell products arrive precomputed through the packed
/// kernel.
struct CubicSumcheck {
    messages: Vec<[F128; 4]>,
    challenges: Vec<F128>,
    claims: [F128; 3],
}

fn cubic_sumcheck<T: Challenger>(
    challenger: &mut T,
    w: Vec<F128>,
    a: Vec<F128>,
    b: Vec<F128>,
    c: Vec<F128>,
    products: Vec<F128>,
    rounds: usize,
) -> CubicSumcheck {
    let mut messages = Vec::new();
    let mut challenges = Vec::new();
    let mut tables: [Vec<F128>; 4] = [w, a, b, c];
    for round in 0..rounds {
        let [w, a, b, c] = &tables;
        let half = w.len() / 2;
        let mut message = [zero(), zero(), zero(), zero()];
        if round == 0 {
            for k in 0..half {
                let (w0, w1) = (w[2 * k], w[2 * k + 1]);
                let (a0, a1) = (a[2 * k], a[2 * k + 1]);
                let (b0, b1) = (b[2 * k], b[2 * k + 1]);
                let (c0, c1) = (c[2 * k], c[2 * k + 1]);
                let (dw, da, db, dc) = (w1 + w0, a1 + a0, b1 + b0, c1 + c0);
                let p = products[k];
                if p != zero() {
                    message[0] += w0;
                    message[1] += dw;
                }
                if c0 != zero() {
                    message[0] += w0;
                    message[1] += dw;
                }
                message[1] += w0 * (a0 * db + da * b0) + w0 * dc;
                message[2] += w0 * da * db + dw * (a0 * db + da * b0) + dw * dc;
                message[3] += dw * da * db;
            }
        } else {
            for k in 0..half {
                let (w0, w1) = (w[2 * k], w[2 * k + 1]);
                let (a0, a1) = (a[2 * k], a[2 * k + 1]);
                let (b0, b1) = (b[2 * k], b[2 * k + 1]);
                let (c0, c1) = (c[2 * k], c[2 * k + 1]);
                let (dw, da, db, dc) = (w1 + w0, a1 + a0, b1 + b0, c1 + c0);
                message[0] += w0 * a0 * b0 + w0 * c0;
                message[1] += w0 * (a0 * db + da * b0) + dw * a0 * b0 + w0 * dc + dw * c0;
                message[2] += w0 * da * db + dw * (a0 * db + da * b0) + dw * dc;
                message[3] += dw * da * db;
            }
        }
        for value in &message {
            challenger.observe(value);
        }
        let r = challenger.challenge();
        challenges.push(r);
        for table in &mut tables {
            fold(table, r);
        }
        messages.push(message);
    }
    let [_, a, b, c] = &tables;
    CubicSumcheck {
        messages,
        challenges,
        claims: [a[0], b[0], c[0]],
    }
}

/// Verify one zero-check's messages and tie the claims to the final running
/// value through the public weight's evaluation at the bound point.
///
/// # Errors
/// Returns [`crate::VerifierError`] for a message stream of the wrong length,
/// an unbalanced round, or claims inconsistent with the sum-check.
pub fn verify_zerocheck<T: Challenger>(
    challenger: &mut T,
    tau: &[F128],
    vars: usize,
    low_vars: usize,
    proof: &ZerocheckProof,
) -> Result<Bound, crate::VerifierError> {
    if proof.messages.len() != vars {
        return Err(crate::VerifierError::MessageCount);
    }
    let mut value = zero();
    let mut challenges = Vec::with_capacity(vars);
    for message in &proof.messages {
        for c in message {
            challenger.observe(c);
        }
        if value != message[1] + message[2] + message[3] {
            return Err(crate::VerifierError::RoundMismatch);
        }
        let r = challenger.challenge();
        challenges.push(r);
        let r2 = r * r;
        value = message[0] + message[1] * r + message[2] * r2 + message[3] * r2 * r;
    }
    for claim in &proof.claims {
        challenger.observe(claim);
    }
    let eq_bound = tau
        .iter()
        .zip(&challenges)
        .fold(one(), |acc, (t, b)| acc * (one() + *t + *b));
    if value != eq_bound * (proof.claims[0] * proof.claims[1] + proof.claims[2]) {
        return Err(crate::VerifierError::ClaimMismatch);
    }
    Ok(Bound {
        challenges,
        low_vars,
    })
}
