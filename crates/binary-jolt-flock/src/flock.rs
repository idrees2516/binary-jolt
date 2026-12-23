//! The flat Flock reduction of the fixed SHA-256 compression netlist.
//!
//! Five independent zero-checks — one per layer of the netlist — prove the
//! layer's residual table vanishes over the (instance, gate) cube: the
//! residual `a·b ⊕ c ⊕ o` with `o` the wire bit at wire gates and zero at
//! check gates, so a layer's zero-check covers both kinds of gate's defining
//! relation. No claim pools, no layered recursion: every zero-check is
//! self-contained, its weight is the public equality table, and its
//! round-zero products ride the RMFE-packed kernel.
//!
//! Each zero-check leaves three claims at its own bound point. The claims
//! decompose onto the flat table's coordinates — the boundary bits and the
//! wire bits of every layer's bus, the constraint accounting of the flat
//! model — and one final degree-2 sum-check over the (instance, flat
//! coordinate) cube batches all fifteen of them with challenge mixing and
//! ends in a single ordinary multilinear opening on the flat table, which the
//! caller authenticates against its commitment.
//!
//! # Security
//!
//! The reduction is a completeness- and soundness-critical protocol without a
//! Fiat-Shamir analysis: the [`crate::zerocheck::Challenger`] contract is the
//! caller's, as in the Keccak and SHA-256 GKR crates. The flat table the
//! protocol opens contains the wire bits, about four times the layered GKR's
//! boundary; that is this design's own cost and the report states it. No PCS
//! is supplied.

use crate::zerocheck::{eq_at, eq_table, fold, prove_zerocheck, verify_zerocheck, Challenger};
use crate::F128;
use crate::{ProveError, VerifierError};
use binary_jolt_sha256_gkr::netlist::Term;
use binary_jolt_sha256_gkr::sha256::netlist;
use binary_jolt_sha256_gkr::witness::HonestWitness;
use std::time::Instant;

/// The transcript domain label.
pub const FLOCK_DOMAIN: &[u8] = b"binary-jolt-flock-v1";

/// A returned opening: authenticate the flat table at `point` against `value`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Opening {
    /// The opening point: the instance coordinates first (least significant
    /// first), then the flat coordinate cube's variables.
    pub point: Vec<F128>,
    /// The claimed multilinear evaluation.
    pub value: F128,
}

/// One layer's zero-check: the cubic messages and the final claims.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LayerProof {
    /// One cubic message per round, as coefficients `[c0, c1, c2, c3]`.
    pub messages: Vec<[F128; 4]>,
    /// The final claims `a`, `b`, `c ⊕ o` at the layer's bound point.
    pub claims: [F128; 3],
}

/// The final batching sum-check's messages and opening value.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FinalProof {
    /// One quadratic message per round, as coefficients `[d0, d1, d2]`.
    pub messages: Vec<[F128; 3]>,
    /// The claimed evaluation of the flat table at the opening point.
    pub value: F128,
}

/// A complete flat Flock reduction proof.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Proof {
    /// The five zero-checks, top layer first.
    pub layers: Vec<LayerProof>,
    /// The final batching sum-check over the flat table.
    pub final_check: FinalProof,
}

/// One absorbed linear claim on the flat table:
/// `sum inst[i] * gate[j] * F[i, j] + const = value`.
#[derive(Clone, Debug)]
struct Claim {
    inst: Vec<F128>,
    gate: Vec<F128>,
    value: F128,
    const_part: F128,
}

fn zero() -> F128 {
    F128::from_raw(0)
}

/// The number of sum-check variables of a length.
fn var_log(count: usize) -> usize {
    count.next_power_of_two().ilog2() as usize
}

/// The flat coordinate of a boundary bit or wire bit of the flat table.
fn flat_coord(term: &Term, boundary_bits: usize, bases: &[usize]) -> usize {
    match *term {
        Term::Boundary { word, bit } => word * 32 + bit,
        Term::Wire { layer, slot } => boundary_bits + bases[layer - 1] + slot,
    }
}

/// The shared protocol head: both sides observe the domain and the dimensions.
fn observe_head<T: Challenger>(challenger: &mut T, log_instances: usize) {
    challenger.observe_bytes(FLOCK_DOMAIN);
    challenger.observe(&F128::from_raw(u128::try_from(log_instances).unwrap_or(0)));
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

/// The form-value bit tables of one layer: `a`, `b` and `c ⊕ o` per
/// (instance, gate), with the wire gates' own output bit folded into `c_o`.
fn layer_bit_tables(
    net: &binary_jolt_sha256_gkr::netlist::Netlist,
    instances: &[InstanceValues],
    layer: usize,
    gate_pad: usize,
) -> [Vec<bool>; 3] {
    let n = instances.len();
    let mut tables: [Vec<bool>; 3] = std::array::from_fn(|_| vec![false; n * gate_pad]);
    for (i, instance) in instances.iter().enumerate() {
        let before = &instance.buses[..layer];
        for (g, gate) in net.layers[layer].gates.iter().enumerate() {
            let a = gate.a.evaluate(&instance.boundary_bits, before);
            let b = gate.b.evaluate(&instance.boundary_bits, before);
            let mut c_o = gate.c.evaluate(&instance.boundary_bits, before);
            if let Some(slot) = gate.out {
                c_o ^= instance.buses[layer][slot];
            }
            tables[0][i * gate_pad + g] = a;
            tables[1][i * gate_pad + g] = b;
            tables[2][i * gate_pad + g] = c_o;
        }
    }
    tables
}

/// The decomposition of one layer's claims: one coefficient vector per claim
/// over the flat coordinates, plus the constant each claim carries.
fn decompose(
    net: &binary_jolt_sha256_gkr::netlist::Netlist,
    boundary_bits: usize,
    bases: &[usize],
    layer: usize,
    bound_gate: &[F128],
    flat_pad: usize,
) -> ([Vec<F128>; 3], [F128; 3]) {
    let mut coeffs: [Vec<F128>; 3] = std::array::from_fn(|_| vec![zero(); flat_pad]);
    let mut consts = [zero(), zero(), zero()];
    for (g, gate) in net.layers[layer].gates.iter().enumerate() {
        let weight = eq_at(bound_gate, g);
        let forms = [&gate.a, &gate.b, &gate.c];
        for (t, form) in forms.iter().enumerate() {
            for term in &form.terms {
                coeffs[t][flat_coord(term, boundary_bits, bases)] += weight;
            }
            if form.flip {
                consts[t] += weight;
            }
        }
        if let Some(slot) = gate.out {
            coeffs[2][boundary_bits + bases[layer] + slot] += weight;
        }
    }
    (coeffs, consts)
}

/// The gamma-mixed weight table over the (instance, flat coordinate) space.
fn weight_table(claims: &[(&Claim, F128)], flat_pad: usize) -> Vec<F128> {
    let n = claims.first().map_or(1, |(c, _)| c.inst.len());
    let mut table = vec![zero(); n * flat_pad];
    for (claim, gamma) in claims {
        for (i, inst_w) in claim.inst.iter().enumerate() {
            let scale = *gamma * *inst_w;
            if scale == zero() {
                continue;
            }
            let row = &mut table[i * flat_pad..(i + 1) * flat_pad];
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

/// Prove that the flat table satisfies every layer's residual.
///
/// Bind the commitment digest to the challenger before calling. The proof opens
/// the flat table `F` (boundary bits and wire bits) at the point returned by
/// [`verify`]; the caller authenticates the value.
///
/// # Errors
/// Returns [`ProveError`] for a batch outside the admitted range, a witness
/// whose length does not match the batch, or a residual table that does not
/// vanish — in which case no proof exists.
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
    /// The netlist evaluation over every instance of the boundary.
    pub evaluate: u64,
    /// One entry per layer, top layer first.
    pub layers: Vec<LayerTimings>,
    /// The final batching sum-check: its weight and flat tables and rounds.
    pub final_check: u64,
}

/// One layer's phases, in nanoseconds.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct LayerTimings {
    /// The form-value bit tables.
    pub tables: u64,
    /// The layer's cubic zero-check rounds, the round-zero products riding the
    /// packed kernel inside them.
    pub rounds: u64,
    /// The claims' decomposition onto flat coordinates.
    pub decompose: u64,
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
    let depth = net.depth();
    let boundary_bits = net.boundary_words * 32;
    let mut bases = Vec::with_capacity(depth);
    let mut offset = 0;
    for layer in &net.layers {
        bases.push(offset);
        offset += layer.wires;
    }
    let flat_coords = boundary_bits + offset;
    let flat_pad = flat_coords.next_power_of_two();
    let flat_log = var_log(flat_coords);

    observe_head(challenger, log_instances);

    let start = Instant::now();
    let instances: Vec<InstanceValues> = witness
        .boundary
        .words
        .iter()
        .map(|row| {
            let mut boundary = vec![false; boundary_bits];
            for (word, value) in row.iter().enumerate() {
                for bit in 0..32 {
                    boundary[word * 32 + bit] = (value >> bit) & 1 == 1;
                }
            }
            let (buses, checks) = net.evaluate(&boundary);
            if checks.iter().any(|c| c.iter().any(|v| *v)) {
                return Err(ProveError::NonVanishing);
            }
            Ok(InstanceValues {
                boundary_bits: boundary,
                buses,
            })
        })
        .collect::<Result<_, ProveError>>()?;
    let evaluate_ns = start.elapsed().as_nanos() as u64;

    let mut pools: Vec<Vec<Claim>> = vec![Vec::new(); depth];
    let mut layer_proofs = Vec::new();

    for layer in (0..depth).rev() {
        let gates = net.layers[layer].gates.len();
        let gate_pad = gates.next_power_of_two();
        let gate_log = var_log(gates);
        let rounds = log_instances + gate_log;

        let tau = sample_point(challenger, rounds);
        let start = Instant::now();
        let [a_bits, b_bits, c_bits] = layer_bit_tables(&net, &instances, layer, gate_pad);
        let tables_ns = start.elapsed().as_nanos() as u64;
        // The round-zero products ride inside the kernel; the runner measures
        // the kernel itself in isolation at the standard widths.
        let start = Instant::now();
        let (zerocheck, bound_challenges) =
            prove_zerocheck(challenger, &tau, &a_bits, &b_bits, &c_bits, rounds)?;
        let rounds_ns = start.elapsed().as_nanos() as u64;

        let bound_gate: Vec<F128> = bound_challenges[..gate_log].to_vec();
        let start = Instant::now();
        let (coeffs, consts) = decompose(&net, boundary_bits, &bases, layer, &bound_gate, flat_pad);
        let decompose_ns = start.elapsed().as_nanos() as u64;

        // The claims' bound instance point: the trailing challenges.
        let bound_inst: Vec<F128> = bound_challenges[gate_log..].to_vec();
        let inst_table = eq_table(&bound_inst);
        for (t, value) in zerocheck.claims.iter().enumerate() {
            pools[layer].push(Claim {
                inst: inst_table.clone(),
                gate: coeffs[t].clone(),
                value: *value,
                const_part: consts[t],
            });
        }
        layer_proofs.push(LayerProof {
            messages: zerocheck.messages,
            claims: zerocheck.claims,
        });
        if let Some(t) = &mut timings {
            t.layers.push(LayerTimings {
                tables: tables_ns,
                rounds: rounds_ns,
                decompose: decompose_ns,
            });
        }
    }

    let claims: Vec<Claim> = pools.into_iter().flatten().collect();
    let start = Instant::now();
    let gammas: Vec<F128> = claims.iter().map(|_| challenger.challenge()).collect();
    let weighted: Vec<(&Claim, F128)> = claims.iter().zip(&gammas).map(|(c, g)| (c, *g)).collect();
    let claimed_total: F128 = claims.iter().zip(&gammas).fold(zero(), |acc, (claim, g)| {
        acc + *g * (claim.value + claim.const_part)
    });

    let n = instances.len();
    let w_tab = weight_table(&weighted, flat_pad);
    let mut flat = Vec::with_capacity(n * flat_pad);
    for instance in &instances {
        let mut bits = instance.boundary_bits.clone();
        for bus in &instance.buses {
            bits.extend_from_slice(bus);
        }
        for j in 0..flat_pad {
            flat.push(F128::from_raw(u128::from(u8::from(
                j < bits.len() && bits[j],
            ))));
        }
    }

    let rounds = log_instances + flat_log;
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
                // The flat table is bits: the weighted terms are conditional adds.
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
    let final_ns = start.elapsed().as_nanos() as u64;

    if let Some(t) = &mut timings {
        t.evaluate = evaluate_ns;
        t.final_check = final_ns;
    }

    Ok(Proof {
        layers: layer_proofs,
        final_check: FinalProof {
            messages,
            value: opening_value,
        },
    })
}

/// Verify a flat Flock proof and return the opening on the flat table.
///
/// Bind the same commitment digest to the challenger before calling.
/// Authenticate the returned [`Opening`] against the committed flat table
/// before accepting.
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
    let net = netlist();
    let depth = net.depth();
    let boundary_bits = net.boundary_words * 32;
    let mut bases = Vec::with_capacity(depth);
    let mut offset = 0;
    for layer in &net.layers {
        bases.push(offset);
        offset += layer.wires;
    }
    let flat_coords = boundary_bits + offset;
    let flat_pad = flat_coords.next_power_of_two();
    let flat_log = var_log(flat_coords);

    if proof.layers.len() != depth {
        return Err(VerifierError::MessageCount);
    }
    observe_head(challenger, log_instances);

    let mut pools: Vec<Vec<Claim>> = vec![Vec::new(); depth];
    for (top, layer_proof) in proof.layers.iter().enumerate() {
        let layer = depth - 1 - top;
        let gates = net.layers[layer].gates.len();
        let gate_log = var_log(gates);
        let rounds = log_instances + gate_log;
        let tau = sample_point(challenger, rounds);
        let zerocheck = crate::zerocheck::ZerocheckProof {
            messages: layer_proof.messages.clone(),
            claims: layer_proof.claims,
        };
        let bound = verify_zerocheck(challenger, &tau, rounds, gate_log, &zerocheck)?;
        let bound_gate: Vec<F128> = bound.challenges[..gate_log].to_vec();
        let bound_inst: Vec<F128> = bound.challenges[gate_log..].to_vec();

        let (coeffs, consts) = decompose(&net, boundary_bits, &bases, layer, &bound_gate, flat_pad);
        let inst_table = eq_table(&bound_inst);
        for (t, value) in layer_proof.claims.iter().enumerate() {
            pools[layer].push(Claim {
                inst: inst_table.clone(),
                gate: coeffs[t].clone(),
                value: *value,
                const_part: consts[t],
            });
        }
    }

    let claims: Vec<Claim> = pools.into_iter().flatten().collect();
    let gammas: Vec<F128> = claims.iter().map(|_| challenger.challenge()).collect();
    let weighted: Vec<(&Claim, F128)> = claims.iter().zip(&gammas).map(|(c, g)| (c, *g)).collect();
    let claimed_total: F128 = claims.iter().zip(&gammas).fold(zero(), |acc, (claim, g)| {
        acc + *g * (claim.value + claim.const_part)
    });

    let mut w_tab = weight_table(&weighted, flat_pad);

    let rounds = log_instances + flat_log;
    if proof.final_check.messages.len() != rounds {
        return Err(VerifierError::MessageCount);
    }
    let mut value = claimed_total;
    let mut challenges = Vec::new();
    for message in &proof.final_check.messages {
        for d in message {
            challenger.observe(d);
        }
        if value != message[1] + message[2] {
            return Err(VerifierError::RoundMismatch);
        }
        let r = challenger.challenge();
        challenges.push(r);
        value = message[0] + message[1] * r + message[2] * r * r;
        fold(&mut w_tab, r);
    }
    challenger.observe(&proof.final_check.value);
    if value != w_tab[0] * proof.final_check.value {
        return Err(VerifierError::ClaimMismatch);
    }
    let mut point: Vec<F128> = challenges[flat_log..].to_vec();
    point.extend_from_slice(&challenges[..flat_log]);
    Ok(Opening {
        point,
        value: proof.final_check.value,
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
