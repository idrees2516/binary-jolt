//! BinaryShout: the batched vanishing check over the aligned subcubes.
//!
//! `m` residual tables over one cube of `2^n` cells, every one claimed to
//! vanish, are placed on the aligned subcubes of one combined cube — the
//! selector block as the low `log m` variables, the member block after —
//! and a single degree-2 sum-check walks the combined cube: the summand is
//! `eq(τ, ·)·placed`, the claimed total is zero, the round messages are
//! the family's `[c0, c1, c2]` coefficients. The walk leaves one opening —
//! the placed table at the bound point — where `m` separate zero-checks
//! would leave `m`, and the caller authenticates the one against its
//! commitment: the placed table is public from the members, so the
//! authentication is one extension evaluation of it.
//!
//! The selector block binds first, so the first `log m` rounds are the
//! lanes' own rounds: the walk switches rings — from the packed lane view
//! the MosaicPCS family commits into the member rings — before it steps
//! into the member cube. That ordering is the shout's contribution to the
//! packing family: the later rounds serve every lane at once.

use crate::{ProveError, VerifierError, F128};

/// The transcript domain label.
pub const SHOUT_DOMAIN: &[u8] = b"binary-jolt-shout-v1";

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

/// One shout proof: the combined walk's round messages and the final
/// claim the walk leaves.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ShoutProof {
    /// One quadratic message per round, as coefficients `[c0, c1, c2]`.
    pub messages: Vec<[F128; 3]>,
    /// The placed table's claimed evaluation at the bound point: zero for
    /// vanishing members.
    pub final_claim: F128,
}

/// The opening a shout leaves the caller to authenticate.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ShoutClaims {
    /// The placed table's opening point over the combined cube.
    pub point: Vec<F128>,
    /// The placed table's claimed evaluation there.
    pub value: F128,
}

pub(crate) fn zero() -> F128 {
    F128::from_raw(0)
}

pub(crate) fn one() -> F128 {
    F128::from_raw(1)
}

fn size_log(count: usize) -> Option<usize> {
    count.is_power_of_two().then(|| count.ilog2() as usize)
}

/// The equality table of a point, least significant coordinate first.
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

/// `eq(τ, r)` for two points of equal length.
pub(crate) fn eq_of_points(tau: &[F128], r: &[F128]) -> F128 {
    let mut value = one();
    for (tau_i, r_i) in tau.iter().zip(r) {
        value *= (one() + *tau_i) * (one() + *r_i) + *tau_i * *r_i;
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

/// One degree-2 round message for the summand `w·t`.
pub(crate) fn pair_message(w: &[F128], t: &[F128]) -> [F128; 3] {
    let mut message = [zero(), zero(), zero()];
    let half = w.len() / 2;
    for k in 0..half {
        let (w0, w1) = (w[2 * k], w[2 * k + 1]);
        let (t0, t1) = (t[2 * k], t[2 * k + 1]);
        let (dw, dt) = (w1 + w0, t1 + t0);
        message[0] += w0 * t0;
        message[1] += w0 * dt + dw * t0;
        message[2] += dw * dt;
    }
    message
}

#[cfg(feature = "parallel")]
use rayon::prelude::*;

/// The pair message of one large table across the pool: the pairs split
/// into even-aligned chunks, each a serial message, the chunk messages
/// summed — exact, so identical to the serial walk's.
#[cfg(feature = "parallel")]
fn pair_message_parallel(w: &[F128], t: &[F128]) -> [F128; 3] {
    const CHUNK: usize = 4096;
    w.par_chunks(CHUNK)
        .zip(t.par_chunks(CHUNK))
        .map(|(w, t)| pair_message(w, t))
        .reduce(
            || [zero(), zero(), zero()],
            |a, b| [a[0] + b[0], a[1] + b[1], a[2] + b[2]],
        )
}

/// The walk's round message over the combined cube: serial, or across the
/// pool under the `parallel` feature.
fn walk_message(w: &[F128], t: &[F128]) -> [F128; 3] {
    #[cfg(feature = "parallel")]
    return pair_message_parallel(w, t);
    #[cfg(not(feature = "parallel"))]
    pair_message(w, t)
}

/// Binds one large table's leading variable to `r` through a scratch
/// buffer — the interleaved in-place fold cannot split across threads, so
/// the pairs fold into `scratch` and the two swap.
#[cfg(feature = "parallel")]
fn fold_swapped(table: &mut Vec<F128>, scratch: &mut Vec<F128>, r: F128) {
    table
        .par_chunks_exact(2)
        .map(|pair| pair[0] + r * (pair[0] + pair[1]))
        .collect_into_vec(scratch);
    std::mem::swap(table, scratch);
}

/// The walk's two folds: serial, or through the caller's scratch buffers
/// under the `parallel` feature.
fn walk_fold(
    w: &mut Vec<F128>,
    t: &mut Vec<F128>,
    r: F128,
    scratches: &mut (Vec<F128>, Vec<F128>),
) {
    #[cfg(feature = "parallel")]
    {
        fold_swapped(w, &mut scratches.0, r);
        fold_swapped(t, &mut scratches.1, r);
    }
    #[cfg(not(feature = "parallel"))]
    {
        let _ = scratches;
        fold(w, r);
        fold(t, r);
    }
}

fn observe_head<T: Challenger>(challenger: &mut T, members_log: usize, cells_log: usize) {
    challenger.observe_bytes(SHOUT_DOMAIN);
    challenger.observe(&F128::from_raw(u128::try_from(members_log).unwrap_or(0)));
    challenger.observe(&F128::from_raw(u128::try_from(cells_log).unwrap_or(0)));
}

fn sample_point<T: Challenger>(challenger: &mut T, vars: usize) -> Vec<F128> {
    (0..vars).map(|_| challenger.challenge()).collect()
}

/// The placed table of the members: selector block as the low variables,
/// member `j`'s cell `i` at index `i·m + j` — every member one aligned
/// stride-`m` subcube.
#[must_use]
pub fn place(members: &[&[F128]]) -> Vec<F128> {
    let m = members.len();
    let cells = members.first().map_or(0, |first| first.len());
    let mut placed = vec![zero(); cells * m];
    for (j, member) in members.iter().enumerate() {
        for (i, value) in member.iter().enumerate() {
            placed[i * m + j] = *value;
        }
    }
    placed
}

/// The multilinear extension of a table at a point: one fold per
/// coordinate.
///
/// Returns `None` unless the table's length matches the point's
/// coordinate count.
#[must_use]
pub fn evaluate_table(table: &[F128], point: &[F128]) -> Option<F128> {
    if table.len() != 1usize << point.len() {
        return None;
    }
    let mut folded = table.to_vec();
    for r in point {
        fold(&mut folded, *r);
    }
    folded.into_iter().next()
}

/// Prove one shout: every member table vanishes on its Boolean cube.
///
/// Bind the commitment digests of the member tables to the challenger
/// before calling. The walk leaves one opening of the placed table; the
/// caller authenticates it — the placed table is public from the members.
///
/// # Errors
/// Returns [`ProveError`] when the members' shapes do not form one cube,
/// or a table does not vanish — in which case no proof exists.
pub fn prove_shout<T: Challenger>(
    challenger: &mut T,
    members: &[&[F128]],
) -> Result<ShoutProof, ProveError> {
    let m = members.len();
    if m == 0 || m > 1usize << crate::MAX_LOG_MEMBERS {
        return Err(ProveError::Shape);
    }
    let cells_log = size_log(members[0].len()).ok_or(ProveError::Shape)?;
    if members
        .iter()
        .any(|member| member.len() != 1usize << cells_log)
    {
        return Err(ProveError::InputLength);
    }
    if members
        .iter()
        .any(|member| member.iter().any(|value| *value != zero()))
    {
        return Err(ProveError::NonVanishing);
    }

    let members_log = size_log(m).unwrap_or(0);
    observe_head(challenger, members_log, cells_log);
    let tau = sample_point(challenger, members_log + cells_log);

    // The combined walk: the weight is eq(tau) over the combined cube, the
    // table is the placement, and the selector block binds first because
    // the selector is the low block of the placement's index.
    let mut w = eq_table(&tau);
    let mut t = place(members);
    let mut messages = Vec::with_capacity(members_log + cells_log);
    let mut bound = Vec::with_capacity(members_log + cells_log);
    let mut scratches = (Vec::new(), Vec::new());
    for _ in 0..members_log + cells_log {
        let message = walk_message(&w, &t);
        for value in &message {
            challenger.observe(value);
        }
        let r = challenger.challenge();
        bound.push(r);
        walk_fold(&mut w, &mut t, r, &mut scratches);
        messages.push(message);
    }
    let final_claim = t[0];

    Ok(ShoutProof {
        messages,
        final_claim,
    })
}

/// Verify one shout proof.
///
/// The member count and the cell count are the statement's; the verifier
/// rebalances every round and checks the final balance against the placed
/// table's claim. Returns the opening the caller must authenticate.
///
/// # Errors
/// Returns [`VerifierError`] for a malformed proof, an unbalanced
/// sum-check, or a claim inconsistent with the vanishing statement.
pub fn verify_shout<T: Challenger>(
    challenger: &mut T,
    members: usize,
    cells: usize,
    proof: &ShoutProof,
) -> Result<ShoutClaims, VerifierError> {
    let members_log = size_log(members).ok_or(VerifierError::Shape)?;
    let cells_log = size_log(cells).ok_or(VerifierError::Shape)?;
    let rounds = members_log + cells_log;
    if proof.messages.len() != rounds {
        return Err(VerifierError::MessageCount);
    }

    observe_head(challenger, members_log, cells_log);
    let tau = sample_point(challenger, members_log + cells_log);

    // The claimed total is zero — the vanishing statement — so the first
    // balance checks against zero and each round's running value rides the
    // messages. In characteristic two, `p(0) + p(1) = c1 + c2`.
    let mut running = zero();
    let mut bound = Vec::with_capacity(rounds);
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

    // The final balance: eq(tau, bound) * placed(bound) = running = 0.
    let eq_bound = eq_of_points(&tau, &bound);
    if running != eq_bound * proof.final_claim {
        return Err(VerifierError::ClaimMismatch);
    }

    Ok(ShoutClaims {
        point: bound,
        value: proof.final_claim,
    })
}

/// The deterministic test challenger, for tests and examples only.
#[cfg(feature = "test-utils")]
pub mod test_challenger {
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

        fn challenge_impl(&mut self) -> F128 {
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

    impl super::Challenger for TestChallenger {
        fn observe(&mut self, value: &F128) {
            self.absorb(&value.to_raw().to_le_bytes());
        }

        fn observe_bytes(&mut self, bytes: &[u8]) {
            let framed = bytes.len().to_le_bytes();
            self.absorb(&framed);
            self.absorb(bytes);
        }

        fn challenge(&mut self) -> F128 {
            self.challenge_impl()
        }
    }

    impl crate::twist::Challenger for TestChallenger {
        fn observe(&mut self, value: &F128) {
            self.absorb(&value.to_raw().to_le_bytes());
        }

        fn observe_bytes(&mut self, bytes: &[u8]) {
            let framed = bytes.len().to_le_bytes();
            self.absorb(&framed);
            self.absorb(bytes);
        }

        fn challenge(&mut self) -> F128 {
            self.challenge_impl()
        }
    }
}

#[cfg(test)]
mod tests {
    #![expect(clippy::unwrap_used, reason = "a test fails by panicking")]
    use super::{eq_of_points, eq_table, evaluate_table};
    use crate::F128;

    /// A deterministic u128 generator.
    struct Rng(u128);

    impl Rng {
        fn next(&mut self) -> u128 {
            self.0 = self
                .0
                .wrapping_mul(0x233b_8f5d_c2f_1a3e_9d4c_7b6a_5958_4711)
                .wrapping_add(0x0d9e_f1c3_7a4b_2855_6e17_c4b9_2a08_d3e6);
            self.0 ^ self.0 >> 57
        }
    }

    #[test]
    fn the_extension_and_eq_helpers_agree() {
        // eq_table followed by evaluation is eq_of_points at the point.
        let mut rng = Rng(0x5eed_202 | 1);
        let point: Vec<F128> = (0..5).map(|_| F128::from_raw(rng.next())).collect();
        let table = eq_table(&point);
        let folded = evaluate_table(&table, &point);
        assert_eq!(folded, Some(eq_of_points(&point, &point)));
    }
}
