//! The Virtual Spartan reduction of the dual SIMD R1CS.
//!
//! The flat rows are proved by one outer sum-check, the shape of the book's
//! `spartan.outer` batch: the claimed total is zero, the weight is the public
//! equality table `eq(τ, ·)` over the (instance, row) cube, the summand is
//! `eq(τ)·(a·b ⊕ c ⊕ o)` of degree 3, and the row variables bind before the
//! instance variables, least significant first, so the instance challenges
//! `r_inst` are drawn last. The outer leaves the three claims `a`, `b`, `c ⊕ o`
//! on virtual columns at `(r_inst, r_row)` — the columns are virtual because
//! they are forms over the flat witness, never committed — and the single
//! inner sum-check over the flat witness table `W(instance, coordinate)`
//! absorbs them: the claims' coefficient vectors over the coordinates and the
//! instance point `r_inst` mix into one weight table, one degree-2 sum-check
//! over the (instance, coordinate) cube balances their challenge-weighted
//! total, and the protocol ends in one ordinary multilinear opening on `W`
//! that the caller authenticates against its commitment.
//!
//! The word level rides the prover's data path: the round-zero products of the
//! outer arrive through the RMFE-packed kernel — sixteen cells per field
//! multiplication — exactly where the packing is exact on the bit tables, and
//! the packed residual view of the tests certifies the word-level twin. A
//! sound word-level outer of its own needs the embedding's error analysis;
//! that stays the recorded open item, as the crate's README notes.
//!
//! # Security
//!
//! The reduction is a completeness- and soundness-critical protocol without a
//! Fiat-Shamir analysis: the [`Challenger`] contract is the caller's, as in the
//! Keccak and SHA-256 GKR crates. The claimed sum is zero and the weight is
//! public on both sides, so the outer's soundness is the sum-check's own; the
//! inner is the ordinary claim-bundle sum-check. The returned [`Opening`] is an
//! ordinary multilinear evaluation of the flat witness table; authenticate it
//! before accepting. No PCS is supplied.

use crate::r1cs::{DualR1cs, SEGMENT};
use crate::F128;
use crate::{ProveError, VerifierError};
use binary_jolt_sha256_gkr::packed;
use binary_jolt_sha256_gkr::witness::HonestWitness;
use std::time::Instant;

/// The transcript domain label.
pub const MAGNETAR_DOMAIN: &[u8] = b"binary-jolt-magnetar-v1";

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

/// A returned opening: authenticate `W` at `point` against `value`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Opening {
    /// The opening point: the instance coordinates first (least significant
    /// first), then the coordinate-cube's variables.
    pub point: Vec<F128>,
    /// The claimed multilinear evaluation.
    pub value: F128,
}

/// The outer sum-check's messages and final claims.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OuterProof {
    /// One cubic message per round, as coefficients `[c0, c1, c2, c3]`.
    pub messages: Vec<[F128; 4]>,
    /// The final claims `a`, `b`, `c ⊕ o` at the bound point.
    pub claims: [F128; 3],
}

/// The inner sum-check's messages and final opening value.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct InnerProof {
    /// One quadratic message per round, as coefficients `[d0, d1, d2]`.
    pub messages: Vec<[F128; 3]>,
    /// The claimed evaluation of `W` at the opening point.
    pub value: F128,
}

/// A complete Virtual Spartan proof.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Proof {
    /// The outer zero-check over the (instance, row) cube.
    pub outer: OuterProof,
    /// The inner sum-check over the flat witness table.
    pub inner: InnerProof,
}

/// One absorbed linear claim on the flat table:
/// `sum inst[i] * gate[j] * W[i, j] + value = claim`.
#[derive(Clone, Debug)]
struct Claim {
    inst: Vec<F128>,
    gate: Vec<F128>,
    value: F128,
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

/// The equality table evaluated at one index.
fn eq_at(point: &[F128], index: usize) -> F128 {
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
fn fold(table: &mut Vec<F128>, r: F128) {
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

/// Lift a bit table to field elements.
fn lift(bits: &[bool]) -> Vec<F128> {
    bits.iter()
        .map(|&bit| F128::from_raw(u128::from(u8::from(bit))))
        .collect()
}

/// The even-cell products of two bit tables, one field multiplication per
/// sixteen pairs through the RMFE-packed kernel.
fn round_zero_products(a: &[bool], b: &[bool]) -> Vec<F128> {
    let even_a: Vec<bool> = a.iter().step_by(2).copied().collect();
    let even_b: Vec<bool> = b.iter().step_by(2).copied().collect();
    packed::and_packed(&even_a, &even_b)
        .iter()
        .map(|&bit| F128::from_raw(u128::from(u8::from(bit))))
        .collect()
}

/// The shared protocol head: both sides observe the domain and the dimensions.
fn observe_head<T: Challenger>(
    challenger: &mut T,
    log_instances: usize,
    log_padded: usize,
    rows_log: usize,
    coords_log: usize,
) {
    challenger.observe_bytes(MAGNETAR_DOMAIN);
    challenger.observe(&F128::from_raw(u128::try_from(log_instances).unwrap_or(0)));
    challenger.observe(&F128::from_raw(u128::try_from(log_padded).unwrap_or(0)));
    challenger.observe(&F128::from_raw(u128::try_from(rows_log).unwrap_or(0)));
    challenger.observe(&F128::from_raw(u128::try_from(coords_log).unwrap_or(0)));
}

/// Sample a point of `vars` coordinates.
fn sample_point<T: Challenger>(challenger: &mut T, vars: usize) -> Vec<F128> {
    (0..vars).map(|_| challenger.challenge()).collect()
}

/// One instance's boundary bits and wire buses.
#[derive(Clone)]
struct InstanceValues {
    boundary_bits: Vec<bool>,
    buses: Vec<Vec<bool>>,
}

/// The flat witness bit of one instance: boundary, wires, constant.
fn flat_bits(rcs: &DualR1cs, instance: &InstanceValues) -> Vec<bool> {
    rcs.flat_witness(&instance.boundary_bits, &instance.buses)
}

/// The form-value bit tables of the flat rows: `a`, `b` and `c ⊕ o` per
/// (instance, row), rows in netlist order.
fn row_bit_tables(
    net: &binary_jolt_sha256_gkr::netlist::Netlist,
    instances: &[InstanceValues],
    rows_log: usize,
) -> [Vec<bool>; 3] {
    let n = instances.len();
    let row_pad = 1usize << rows_log;
    let mut tables: [Vec<bool>; 3] = std::array::from_fn(|_| vec![false; n * row_pad]);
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
                tables[0][i * row_pad + r] = a;
                tables[1][i * row_pad + r] = b;
                tables[2][i * row_pad + r] = c_o;
            }
        }
        row_base += layer.gates.len();
    }
    tables
}

/// One degree-3 table-folding sum-check over the (instance, row) cube with the
/// public weight `w` and the three bit tables; the row variables bind first.
struct OuterSumcheck {
    messages: Vec<[F128; 4]>,
    challenges: Vec<F128>,
    claims: [F128; 3],
}

fn outer_sumcheck<T: Challenger>(
    challenger: &mut T,
    w: Vec<F128>,
    a: Vec<F128>,
    b: Vec<F128>,
    c: Vec<F128>,
    products: Vec<F128>,
    rounds: usize,
) -> OuterSumcheck {
    let mut messages = Vec::new();
    let mut challenges = Vec::new();
    let mut tables: [Vec<F128>; 4] = [w, a, b, c];
    for round in 0..rounds {
        let [w, a, b, c] = &tables;
        let half = w.len() / 2;
        let mut message = [zero(), zero(), zero(), zero()];
        if round == 0 {
            // The full cube: bit-valued forms, the packed products precomputed,
            // and the bit-valued terms carried by conditional adds.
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
    OuterSumcheck {
        messages,
        challenges,
        claims: [a[0], b[0], c[0]],
    }
}

/// The decomposition of the outer's final claims: one coefficient vector per
/// claim over the flat coordinates, plus the constant each claim carries.
fn decompose(rcs: &DualR1cs, bound_row: &[F128]) -> ([Vec<F128>; 3], [F128; 3]) {
    let net = rcs.netlist();
    let coords = rcs.coords();
    let mut coeffs: [Vec<F128>; 3] = std::array::from_fn(|_| vec![zero(); coords]);
    let mut consts = [zero(), zero(), zero()];
    let mut row_base = 0;
    for (l, layer) in net.layers.iter().enumerate() {
        for (g, gate) in layer.gates.iter().enumerate() {
            let weight = eq_at(bound_row, row_base + g);
            let forms = [&gate.a, &gate.b, &gate.c];
            for (t, form) in forms.iter().enumerate() {
                for term in &form.terms {
                    coeffs[t][rcs.coord_of(term)] += weight;
                }
                if form.flip {
                    consts[t] += weight;
                }
            }
            if let Some(slot) = gate.out {
                coeffs[2][rcs.wire_coord(l + 1, slot)] += weight;
            }
        }
        row_base += layer.gates.len();
    }
    (coeffs, consts)
}

/// The gamma-mixed weight table over the (instance, coordinate) space.
fn weight_table(claims: &[(&Claim, F128)], coord_pad: usize) -> Vec<F128> {
    let n = claims.first().map_or(1, |(c, _)| c.inst.len());
    let mut table = vec![zero(); n * coord_pad];
    for (claim, gamma) in claims {
        for (i, inst_w) in claim.inst.iter().enumerate() {
            let scale = *gamma * *inst_w;
            if scale == zero() {
                continue;
            }
            let row = &mut table[i * coord_pad..(i + 1) * coord_pad];
            for (j, gate_w) in claim.gate.iter().enumerate() {
                if *gate_w == zero() {
                    continue;
                }
                row[j] += scale * *gate_w;
            }
        }
    }
    table
}

/// Prove that the flat rows of the dual R1CS hold for the witness.
///
/// Bind the commitment digest to the challenger before calling. The proof opens
/// the flat witness table `W` (boundary bits, wire bits and the constant) at the
/// point returned by [`verify`]; the caller authenticates the value.
///
/// # Errors
/// Returns [`ProveError`] for a batch outside the admitted range, a witness
/// whose length does not match the batch, or a witness that does not satisfy
/// the flat rows — in which case no proof exists.
pub fn prove<T: Challenger>(
    challenger: &mut T,
    log_instances: usize,
    witness: &HonestWitness,
) -> Result<Proof, ProveError> {
    prove_impl(challenger, log_instances, witness, None)
}

/// Prove, returning the phase timings of the run.
///
/// The same reduction as [`prove`], with [`Timings`] for the host-calibration
/// measurements; the instrumentation observes no challenges and changes no
/// messages.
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

/// Phase timings of one instrumented `prove` run, in nanoseconds.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Timings {
    /// The netlist evaluation over every instance of the padded boundary.
    pub evaluate: u64,
    /// The row form-value bit tables and their lift to field elements.
    pub tables: u64,
    /// The RMFE-packed round-zero product table.
    pub products: u64,
    /// The outer sum-check's rounds.
    pub outer: u64,
    /// The claims' decomposition onto flat coordinates.
    pub decompose: u64,
    /// The flat witness table and the inner weight table.
    pub inner_tables: u64,
    /// The inner sum-check's rounds.
    pub inner: u64,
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
    let rcs = DualR1cs::new();
    let net = rcs.netlist();
    let log_padded = log_instances.max(SEGMENT.ilog2() as usize);
    let boundary = rcs.pad_boundary(&witness.boundary, log_padded)?;
    let rows_log = var_log(rcs.rows());
    let coords_log = var_log(rcs.coords());
    let n = 1usize << log_padded;

    observe_head(challenger, log_instances, log_padded, rows_log, coords_log);
    let tau = sample_point(challenger, rows_log + log_padded);

    let start = Instant::now();
    let instances: Vec<InstanceValues> = boundary
        .words
        .iter()
        .map(|row| {
            let mut boundary_bits = vec![false; rcs.boundary_bits()];
            for (word, value) in row.iter().enumerate() {
                for bit in 0..32 {
                    boundary_bits[word * 32 + bit] = (value >> bit) & 1 == 1;
                }
            }
            let (buses, _) = net.evaluate(&boundary_bits);
            InstanceValues {
                boundary_bits,
                buses,
            }
        })
        .collect();
    let evaluate_ns = start.elapsed().as_nanos() as u64;

    // The non-vanishing check: every check gate must accept every instance
    // before a proof exists; the wire rows hold by the evaluation's construction.
    for instance in &instances {
        let (_, checks) = net.evaluate(&instance.boundary_bits);
        if checks.iter().any(|c| c.iter().any(|v| *v)) {
            return Err(ProveError::NonVanishing);
        }
    }

    let start = Instant::now();
    let [a_bits, b_bits, c_bits] = row_bit_tables(net, &instances, rows_log);
    let tables_ns = start.elapsed().as_nanos() as u64;
    let start = Instant::now();
    let products = round_zero_products(&a_bits, &b_bits);
    let products_ns = start.elapsed().as_nanos() as u64;

    let w = eq_table(&tau);
    let [a, b, c] = [lift(&a_bits), lift(&b_bits), lift(&c_bits)];
    let start = Instant::now();
    let outer = outer_sumcheck(challenger, w, a, b, c, products, rows_log + log_padded);
    let outer_ns = start.elapsed().as_nanos() as u64;
    for claim in &outer.claims {
        challenger.observe(claim);
    }
    let bound_row: Vec<F128> = outer.challenges[..rows_log].to_vec();
    let bound_inst: Vec<F128> = outer.challenges[rows_log..].to_vec();

    let start = Instant::now();
    let (coeffs, consts) = decompose(&rcs, &bound_row);
    let decompose_ns = start.elapsed().as_nanos() as u64;

    let inst_table = eq_table(&bound_inst);
    let claims: Vec<Claim> = outer
        .claims
        .iter()
        .zip(coeffs)
        .map(|(value, coeff)| Claim {
            inst: inst_table.clone(),
            gate: coeff,
            value: *value,
        })
        .collect();
    let gammas: Vec<F128> = claims.iter().map(|_| challenger.challenge()).collect();
    let weighted: Vec<(&Claim, F128)> = claims.iter().zip(&gammas).map(|(c, g)| (c, *g)).collect();
    let claimed_total: F128 = claims
        .iter()
        .zip(&gammas)
        .zip(consts)
        .fold(zero(), |acc, ((claim, g), const_c)| {
            acc + *g * (claim.value + const_c)
        });

    let start = Instant::now();
    let coord_pad = 1usize << coords_log;
    let w_tab = weight_table(&weighted, coord_pad);
    let mut flat = Vec::with_capacity(n * coord_pad);
    for instance in &instances {
        let bits = flat_bits(&rcs, instance);
        for j in 0..coord_pad {
            flat.push(F128::from_raw(u128::from(u8::from(
                j < bits.len() && bits[j],
            ))));
        }
    }
    let inner_tables_ns = start.elapsed().as_nanos() as u64;

    let start = Instant::now();
    let rounds = coords_log + log_padded;
    let mut messages = Vec::new();
    let mut challenges = Vec::new();
    let mut tables = [w_tab, flat];
    for round in 0..rounds {
        let [w, q] = &tables;
        let half = w.len() / 2;
        let mut message = [zero(), zero(), zero()];
        for k in 0..half {
            let (w0, w1) = (w[2 * k], w[2 * k + 1]);
            let (q0, q1) = (q[2 * k], q[2 * k + 1]);
            let (dw, dq) = (w1 + w0, q1 + q0);
            if round == 0 {
                // The flat witness is bits: the weighted terms are conditional adds.
                if q0 != zero() {
                    message[0] += w0;
                    message[1] += dw;
                }
                message[1] += w0 * dq;
            } else {
                message[0] += w0 * q0;
                message[1] += w0 * dq + dw * q0;
            }
            message[2] += dw * dq;
        }
        let balanced = message[1] + message[2];
        if round == 0 && balanced != claimed_total {
            return Err(ProveError::NonVanishing);
        }
        for v in &message {
            challenger.observe(v);
        }
        let r = challenger.challenge();
        challenges.push(r);
        for table in &mut tables {
            fold(table, r);
        }
        messages.push(message);
    }
    let [_, q] = &tables;
    let opening_value = q[0];
    challenger.observe(&opening_value);
    let inner_ns = start.elapsed().as_nanos() as u64;

    if let Some(t) = &mut timings {
        t.evaluate = evaluate_ns;
        t.tables = tables_ns;
        t.products = products_ns;
        t.outer = outer_ns;
        t.decompose = decompose_ns;
        t.inner_tables = inner_tables_ns;
        t.inner = inner_ns;
    }

    Ok(Proof {
        outer: OuterProof {
            messages: outer.messages,
            claims: outer.claims,
        },
        inner: InnerProof {
            messages,
            value: opening_value,
        },
    })
}

/// Verify a Virtual Spartan proof and return the opening on `W`.
///
/// Bind the same commitment digest to the challenger before calling.
/// Authenticate the returned [`Opening`] against the committed flat witness
/// table before accepting.
///
/// # Errors
/// Returns [`VerifierError`] for a malformed proof, a sum-check that does not
/// balance, or a claim inconsistent with the netlist.
pub fn verify<T: Challenger>(
    log_instances: usize,
    proof: &Proof,
    challenger: &mut T,
) -> Result<Opening, VerifierError> {
    if log_instances > crate::MAX_LOG_INSTANCES {
        return Err(VerifierError::Shape);
    }
    let rcs = DualR1cs::new();
    let log_padded = log_instances.max(SEGMENT.ilog2() as usize);
    let rows_log = var_log(rcs.rows());
    let coords_log = var_log(rcs.coords());

    observe_head(challenger, log_instances, log_padded, rows_log, coords_log);
    let tau = sample_point(challenger, rows_log + log_padded);

    let rounds = rows_log + log_padded;
    if proof.outer.messages.len() != rounds {
        return Err(VerifierError::MessageCount);
    }
    let mut value = zero();
    let mut bound_row = Vec::with_capacity(rows_log);
    let mut bound_inst = Vec::with_capacity(log_padded);
    for message in &proof.outer.messages {
        for c in message {
            challenger.observe(c);
        }
        if value != message[1] + message[2] + message[3] {
            return Err(VerifierError::RoundMismatch);
        }
        let r = challenger.challenge();
        if bound_row.len() < rows_log {
            bound_row.push(r);
        } else {
            bound_inst.push(r);
        }
        let r2 = r * r;
        value = message[0] + message[1] * r + message[2] * r2 + message[3] * r2 * r;
    }
    for claim in &proof.outer.claims {
        challenger.observe(claim);
    }
    let mut bound_point: Vec<F128> = bound_row.clone();
    bound_point.extend_from_slice(&bound_inst);
    let eq_bound: F128 = tau
        .iter()
        .zip(&bound_point)
        .fold(one(), |acc, (t, b)| acc * (one() + *t + *b));
    if value != eq_bound * (proof.outer.claims[0] * proof.outer.claims[1] + proof.outer.claims[2]) {
        return Err(VerifierError::ClaimMismatch);
    }

    let (coeffs, consts) = decompose(&rcs, &bound_row);
    let inst_table = eq_table(&bound_inst);
    let claims: Vec<Claim> = proof
        .outer
        .claims
        .iter()
        .zip(coeffs)
        .map(|(value, coeff)| Claim {
            inst: inst_table.clone(),
            gate: coeff,
            value: *value,
        })
        .collect();
    let gammas: Vec<F128> = claims.iter().map(|_| challenger.challenge()).collect();
    let claimed_total: F128 = claims
        .iter()
        .zip(&gammas)
        .zip(consts)
        .fold(zero(), |acc, ((claim, g), const_c)| {
            acc + *g * (claim.value + const_c)
        });

    let coord_pad = 1usize << coords_log;
    let weighted: Vec<(&Claim, F128)> = claims.iter().zip(&gammas).map(|(c, g)| (c, *g)).collect();
    let mut w_tab = weight_table(&weighted, coord_pad);

    let inner_rounds = coords_log + log_padded;
    if proof.inner.messages.len() != inner_rounds {
        return Err(VerifierError::MessageCount);
    }
    let mut inner_value = claimed_total;
    let mut challenges = Vec::new();
    for message in &proof.inner.messages {
        for d in message {
            challenger.observe(d);
        }
        if inner_value != message[1] + message[2] {
            return Err(VerifierError::RoundMismatch);
        }
        let r = challenger.challenge();
        challenges.push(r);
        inner_value = message[0] + message[1] * r + message[2] * r * r;
        fold(&mut w_tab, r);
    }
    challenger.observe(&proof.inner.value);
    if inner_value != w_tab[0] * proof.inner.value {
        return Err(VerifierError::ClaimMismatch);
    }
    let mut point: Vec<F128> = challenges[coords_log..].to_vec();
    point.extend_from_slice(&challenges[..coords_log]);
    Ok(Opening {
        point,
        value: proof.inner.value,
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
