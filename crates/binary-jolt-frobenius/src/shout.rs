//! BinaryShout: the Frobenius-folded zero-check of the dual flavors.
//!
//! The word level of the dual SIMD model packs one `u16` word with the same
//! coordinate's residual bit for the sixteen instances of a segment, and
//! its residual table — the packed residual `R_word(s, r)` — is the exact
//! packing of the sixteen bit residuals: the projection of the packed
//! product through the RMFE kernel, XOR the packed affine and output
//! columns. The shouted fold runs the word level's zero-check on a cube
//! sixteen times smaller than the bit level's: over the (segment, row)
//! cube, the folded table
//!
//! ```text
//!     T(s, r) = Σ_k γ_k · σ_k(R_word(s, r)),   k = 0 .. 16
//! ```
//!
//! with `σ_k` the `k`-th Frobenius power and `γ_k` the fold's public
//! challenges, one power per packed cell. The claimed total is zero, the
//! weight is the public `eq(τ, ·)`, and the sum-check is of degree 2. The
//! `σ_0 = id` term anchors the fold: at any cell where the packed residual
//! is nonzero, the cell's folded value is a nontrivial linear form in the
//! challenges — it vanishes with probability at most `2^{-128}` — so the
//! folded check certifies the packed residual vanishes on the whole cube,
//! with the sum-check's own round soundness and no packing error analysis
//! at all. The packed residual vanishes exactly when the sixteen bit
//! residuals do, so the fold's statement is the bit level's statement on
//! the word level's cube.
//!
//! The sum-check leaves the folded value `T̃(r)` at the bound point and the
//! three packed columns' multilinear evaluations there — the word-level
//! columns the dual model derives from the committed bits. The caller
//! authenticates the packed claims against its word-level view and the
//! folded value against the folded view the challenges define; the returned
//! [`Opening`] carries the fold's public challenges so the caller can
//! recompute it. As with the Flock kernel, the crate supplies the kernel,
//! not the downstream authentication; the README records the account.
//!
//! # Security
//!
//! The reduction is a completeness- and soundness-critical protocol without a
//! Fiat-Shamir analysis: the [`Challenger`] contract is the caller's, as in
//! the Keccak and SHA-256 GKR crates. The fold's soundness rests on the
//! Frobenius identities — additive and multiplicative, both exact — and the
//! `σ_0` anchor's Schwartz-Zippel bound; no PCS is supplied.

use crate::frobenius::frobenius;
use crate::F128;
use crate::{ProveError, VerifierError};
use binary_jolt_sha256_gkr::netlist::Netlist;
use binary_jolt_sha256_gkr::packed::{and_packed_words, pack_bits};
use binary_jolt_sha256_gkr::sha256::netlist;
use binary_jolt_sha256_gkr::witness::HonestWitness;
use binary_jolt_sha256_gkr::BOUNDARY_WORDS;
use std::time::Instant;

/// The transcript domain label.
pub const FROBENIUS_DOMAIN: &[u8] = b"binary-jolt-frobenius-v1";

/// The fold's Frobenius powers: one per packed cell, `σ_0` the anchor.
pub const FOLD_POWERS: usize = binary_jolt_sha256_gkr::packed::PACK;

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

/// A returned opening: authenticate the packed claims and the folded value.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Opening {
    /// The opening point: the segment coordinates first (least
    /// significant first), then the row cube's variables.
    pub point: Vec<F128>,
    /// The folded value: the folded table's evaluation at the point.
    pub value: F128,
    /// The packed columns' evaluations at the point: `a`, `b`, `c ⊕ o`.
    pub packed_claims: [F128; 3],
    /// The fold's public challenges, one per Frobenius power.
    pub gammas: Vec<F128>,
}

/// A complete shouted fold proof.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Proof {
    /// One quadratic message per round, as coefficients `[d0, d1, d2]`,
    /// over the (segment, row) cube, the row variables binding first.
    pub messages: Vec<[F128; 3]>,
    /// The folded table's evaluation at the bound point.
    pub folded_value: F128,
    /// The packed columns' evaluations at the bound point: `a`, `b`, `c ⊕ o`.
    pub packed_claims: [F128; 3],
}

/// Phase timings of one instrumented `prove` run, in nanoseconds.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Timings {
    /// The netlist evaluation over every instance of the padded boundary.
    pub evaluate: u64,
    /// The row form-value bit tables over the padded batch.
    pub tables: u64,
    /// The packed columns and the packed residual.
    pub packing: u64,
    /// The Frobenius fold's table.
    pub fold: u64,
    /// The folded zero-check's rounds.
    pub sumcheck: u64,
}

fn zero() -> F128 {
    F128::from_raw(0)
}

fn one() -> F128 {
    F128::from_raw(1)
}

/// The multilinear equality table of a point, least significant coordinate first.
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

/// Bind a table's leading (least significant) variable to `r`, in place.
fn fold_table(table: &mut Vec<F128>, r: F128) {
    let half = table.len() / 2;
    for k in 0..half {
        let (even, odd) = (table[2 * k], table[2 * k + 1]);
        table[k] = even + r * (even + odd);
    }
    table.truncate(half);
}

/// The number of sum-check variables of a length.
fn var_log(count: usize) -> usize {
    count.next_power_of_two().ilog2() as usize
}

/// One instance's boundary bits and wire buses.
#[derive(Clone)]
struct InstanceValues {
    boundary_bits: Vec<bool>,
    buses: Vec<Vec<bool>>,
}

/// The row form-value bit tables: `a`, `b` and `c ⊕ o` per (instance,
/// row), rows in netlist order.
fn row_bit_tables(net: &Netlist, instances: &[InstanceValues], rows_pad: usize) -> [Vec<bool>; 3] {
    let n = instances.len();
    let mut tables: [Vec<bool>; 3] = std::array::from_fn(|_| vec![false; n * rows_pad]);
    let mut row_base = 0;
    for (l, layer) in net.layers.iter().enumerate() {
        for (g, gate) in layer.gates.iter().enumerate() {
            let r = row_base + g;
            for (i, instance) in instances.iter().enumerate() {
                let before = &instance.buses[..l];
                let a = gate.a.evaluate(&instance.boundary_bits, before);
                let b = gate.b.evaluate(&instance.boundary_bits, before);
                let mut c_o = gate.c.evaluate(&instance.boundary_bits, before);
                if let Some(slot) = gate.out {
                    c_o ^= instance.buses[l][slot];
                }
                tables[0][i * rows_pad + r] = a;
                tables[1][i * rows_pad + r] = b;
                tables[2][i * rows_pad + r] = c_o;
            }
        }
        row_base += layer.gates.len();
    }
    tables
}

/// The packed column of one form-value bit table: `P(s, r)` packs the
/// sixteen instances of segment `s` at row `r`.
fn packed_column(bits: &[bool], n: usize, rows_pad: usize) -> Vec<u16> {
    let segments = n / binary_jolt_sha256_gkr::packed::PACK;
    let mut words = vec![0u16; segments * rows_pad];
    for s in 0..segments {
        for r in 0..rows_pad {
            let mut cell = [false; binary_jolt_sha256_gkr::packed::PACK];
            for (j, entry) in cell.iter_mut().enumerate() {
                *entry = bits[(s * binary_jolt_sha256_gkr::packed::PACK + j) * rows_pad + r];
            }
            words[s * rows_pad + r] = pack_bits(&cell)[0];
        }
    }
    words
}

/// The boundary row of one padding instance: the initial chaining value
/// under a zero block, the padding the witness generation treats like any
/// honest call.
#[must_use]
pub fn padding_row() -> [u32; BOUNDARY_WORDS] {
    let trace =
        binary_jolt_sha256_gkr::sha256::compress(&binary_jolt_sha256_gkr::sha256::IV, &[0; 16]);
    let mut row = [0u32; BOUNDARY_WORDS];
    row[..8].copy_from_slice(&binary_jolt_sha256_gkr::sha256::IV);
    row[24..88].copy_from_slice(&trace.a);
    row[88..152].copy_from_slice(&trace.e);
    row[152..200].copy_from_slice(&trace.w[16..64]);
    row[200..208].copy_from_slice(&trace.out);
    row
}

/// The shared protocol head: both sides observe the domain and the dimensions.
fn observe_head<T: Challenger>(
    challenger: &mut T,
    log_instances: usize,
    log_padded: usize,
    rows_log: usize,
    log_segments: usize,
) {
    challenger.observe_bytes(FROBENIUS_DOMAIN);
    challenger.observe(&F128::from_raw(u128::try_from(log_instances).unwrap_or(0)));
    challenger.observe(&F128::from_raw(u128::try_from(log_padded).unwrap_or(0)));
    challenger.observe(&F128::from_raw(u128::try_from(rows_log).unwrap_or(0)));
    challenger.observe(&F128::from_raw(u128::try_from(log_segments).unwrap_or(0)));
}

/// Sample a point of `vars` coordinates.
fn sample_point<T: Challenger>(challenger: &mut T, vars: usize) -> Vec<F128> {
    (0..vars).map(|_| challenger.challenge()).collect()
}

/// Prove the packed residual vanishes through the shouted fold.
///
/// Bind the commitment digest to the challenger before calling. The proof
/// leaves the folded value and the packed columns' evaluations at the bound
/// point; the caller authenticates them against its word-level view before
/// accepting, recomputing the fold from the returned challenges.
///
/// # Errors
/// Returns [`ProveError`] for a batch outside the admitted range, a
/// witness whose length does not match the batch, or a witness whose packed
/// residual does not vanish — in which case no proof exists.
pub fn prove<T: Challenger>(
    challenger: &mut T,
    log_instances: usize,
    witness: &HonestWitness,
) -> Result<Proof, ProveError> {
    prove_impl(challenger, log_instances, witness, None)
}

/// Prove, returning the phase timings of the run.
///
/// # Errors
/// Returns the same errors as [`prove`].
pub fn prove_timed<T: Challenger>(
    challenger: &mut T,
    log_instances: usize,
    witness: &HonestWitness,
) -> Result<(Proof, Timings), ProveError> {
    let mut timings = Timings::default();
    let proof = prove_impl(challenger, log_instances, witness, Some(&mut timings))?;
    Ok((proof, timings))
}

fn prove_impl<T: Challenger>(
    challenger: &mut T,
    log_instances: usize,
    witness: &HonestWitness,
    mut timings: Option<&mut Timings>,
) -> Result<Proof, ProveError> {
    if log_instances > crate::MAX_LOG_INSTANCES {
        return Err(ProveError::Shape);
    }
    if witness.boundary.words.len() != 1usize << log_instances {
        return Err(ProveError::InputLength);
    }
    let net = netlist();
    let segment_log = binary_jolt_sha256_gkr::packed::PACK.ilog2() as usize;
    let log_padded = log_instances.max(segment_log);
    let rows_log = var_log(net.layers.iter().map(|l| l.gates.len()).sum::<usize>());
    let rows_pad = 1usize << rows_log;
    let n = 1usize << log_padded;
    let log_segments = log_padded - segment_log;

    // The padding: honest zero-block compressions up to one full segment.
    let mut words = witness.boundary.words.clone();
    while words.len() < n {
        words.push(padding_row());
    }

    observe_head(
        challenger,
        log_instances,
        log_padded,
        rows_log,
        log_segments,
    );
    let tau = sample_point(challenger, log_segments + rows_log);
    let gammas: Vec<F128> = (0..FOLD_POWERS).map(|_| challenger.challenge()).collect();

    // The instances: one netlist evaluation per padded boundary row.
    let start = Instant::now();
    let instances: Vec<InstanceValues> = words
        .iter()
        .map(|row| {
            let bits = row
                .iter()
                .flat_map(|word| (0..32).map(move |bit| word >> bit & 1 == 1))
                .collect::<Vec<bool>>();
            let (buses, _) = net.evaluate(&bits);
            InstanceValues {
                boundary_bits: bits,
                buses,
            }
        })
        .collect();
    let evaluate_ns = start.elapsed().as_nanos() as u64;

    let start = Instant::now();
    let [a_bits, b_bits, c_bits] = row_bit_tables(&net, &instances, rows_pad);
    let tables_ns = start.elapsed().as_nanos() as u64;

    // The packed columns and the packed residual: the exact packing of the
    // sixteen bit residuals per (segment, row) cell.
    let start = Instant::now();
    let p_a = packed_column(&a_bits, n, rows_pad);
    let p_b = packed_column(&b_bits, n, rows_pad);
    let p_c = packed_column(&c_bits, n, rows_pad);
    let products = and_packed_words(&p_a, &p_b);
    let residual: Vec<u16> = products.iter().zip(&p_c).map(|(and, c)| and ^ c).collect();
    if residual.iter().any(|&r| r != 0) {
        return Err(ProveError::NonVanishing);
    }
    let packing_ns = start.elapsed().as_nanos() as u64;

    // The folded table: the residual's Frobenius images, challenge-weighted.
    let start = Instant::now();
    let mut folded = vec![zero(); residual.len()];
    for (cell, &r) in folded.iter_mut().zip(&residual) {
        let value = F128::from_raw(u128::from(r));
        for (k, gamma) in gammas.iter().enumerate() {
            *cell += *gamma * frobenius(value, k);
        }
    }
    let fold_ns = start.elapsed().as_nanos() as u64;

    // The packed columns lifted for the final claims: `a`, `b` and the
    // affine-output view `c ⊕ o` the residual consumes.
    let mut packed_tables: [Vec<F128>; 3] = [
        p_a.iter().map(|&w| F128::from_raw(u128::from(w))).collect(),
        p_b.iter().map(|&w| F128::from_raw(u128::from(w))).collect(),
        p_c.iter().map(|&w| F128::from_raw(u128::from(w))).collect(),
    ];
    let w = eq_table(&tau);

    // The folded zero-check: degree 2 over the (segment, row) cube.
    let start = Instant::now();
    let rounds = log_segments + rows_log;
    let mut messages = Vec::new();
    let mut challenges = Vec::new();
    let mut tables = [w, folded];
    for round in 0..rounds {
        let [w, q] = &tables;
        let half = w.len() / 2;
        let mut message = [zero(), zero(), zero()];
        for k in 0..half {
            let (w0, w1) = (w[2 * k], w[2 * k + 1]);
            let (q0, q1) = (q[2 * k], q[2 * k + 1]);
            let (dw, dq) = (w1 + w0, q1 + q0);
            message[0] += w0 * q0;
            message[1] += w0 * dq + dw * q0;
            message[2] += dw * dq;
        }
        let balanced = message[1] + message[2];
        if round == 0 && balanced != zero() {
            return Err(ProveError::NonVanishing);
        }
        for v in &message {
            challenger.observe(v);
        }
        let r = challenger.challenge();
        challenges.push(r);
        for table in &mut tables {
            fold_table(table, r);
        }
        messages.push(message);
    }
    let [_, q] = &tables;
    let folded_value = q[0];
    challenger.observe(&folded_value);
    for table in &mut packed_tables {
        for r in &challenges {
            fold_table(table, *r);
        }
    }
    let packed_claims = [
        packed_tables[0][0],
        packed_tables[1][0],
        packed_tables[2][0],
    ];
    for claim in &packed_claims {
        challenger.observe(claim);
    }
    let sumcheck_ns = start.elapsed().as_nanos() as u64;

    if let Some(t) = &mut timings {
        t.evaluate = evaluate_ns;
        t.tables = tables_ns;
        t.packing = packing_ns;
        t.fold = fold_ns;
        t.sumcheck = sumcheck_ns;
    }

    Ok(Proof {
        messages,
        folded_value,
        packed_claims,
    })
}

/// Verify a shouted fold proof and return the opening the caller
/// authenticates.
///
/// Bind the same commitment digest to the challenger before calling. The
/// verifier checks every round balances and the final value ties through
/// the folded weight's evaluation; the packed claims and the folded value
/// are the caller's to authenticate against its word-level view — the
/// README records the account.
///
/// # Errors
/// Returns [`VerifierError`] for a malformed proof or an unbalanced round.
pub fn verify<T: Challenger>(
    log_instances: usize,
    proof: &Proof,
    challenger: &mut T,
) -> Result<Opening, VerifierError> {
    if log_instances > crate::MAX_LOG_INSTANCES {
        return Err(VerifierError::Shape);
    }
    let net = netlist();
    let segment_log = binary_jolt_sha256_gkr::packed::PACK.ilog2() as usize;
    let log_padded = log_instances.max(segment_log);
    let rows_log = var_log(net.layers.iter().map(|l| l.gates.len()).sum::<usize>());
    let log_segments = log_padded - segment_log;

    observe_head(
        challenger,
        log_instances,
        log_padded,
        rows_log,
        log_segments,
    );
    let tau = sample_point(challenger, log_segments + rows_log);
    let gammas: Vec<F128> = (0..FOLD_POWERS).map(|_| challenger.challenge()).collect();

    let rounds = log_segments + rows_log;
    if proof.messages.len() != rounds {
        return Err(VerifierError::MessageCount);
    }
    let mut w = eq_table(&tau);
    let mut value = zero();
    let mut challenges = Vec::with_capacity(rounds);
    for message in &proof.messages {
        for d in message {
            challenger.observe(d);
        }
        if value != message[1] + message[2] {
            return Err(VerifierError::RoundMismatch);
        }
        let r = challenger.challenge();
        challenges.push(r);
        value = message[0] + message[1] * r + message[2] * r * r;
        fold_table(&mut w, r);
    }
    challenger.observe(&proof.folded_value);
    if value != w[0] * proof.folded_value {
        return Err(VerifierError::ClaimMismatch);
    }
    for claim in &proof.packed_claims {
        challenger.observe(claim);
    }
    let mut point: Vec<F128> = challenges[rows_log..].to_vec();
    point.extend_from_slice(&challenges[..rows_log]);
    Ok(Opening {
        point,
        value: proof.folded_value,
        packed_claims: proof.packed_claims,
        gammas,
    })
}

/// The deterministic test challenger; never a production transcript.
#[cfg(feature = "test-utils")]
pub mod test_challenger {
    use super::Challenger;
    use crate::F128;

    /// A deterministic challenger that mixes observations into a 64-bit state and
    /// draws challenges from a counter. Test use only: its challenges are not
    /// cryptographically uniform.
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
