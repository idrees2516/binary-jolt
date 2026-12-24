//! The flat Flock reduction of the fixed netlist families.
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
//! coordinate) cube batches all `3 × depth` of them with challenge mixing and
//! ends in a single ordinary multilinear opening on the flat table, which the
//! caller authenticates against its commitment.
//!
//! The reduction is family-generic: any [`Netlist`] passes — the SHA-256
//! compression family through [`prove`], the Keccak-f[1600] and Merkle-step
//! families through [`crate::queue`] — with the family's label bound into
//! the transcript head so proofs of different families cannot be spliced.
//! The final sum-check's flat table is never materialized as field elements:
//! round zero consumes the instances' own bits and only the folded half
//! table is lifted, the flat table riding one byte per cell to that point.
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
use binary_jolt_sha256_gkr::netlist::{Netlist, Term};
use binary_jolt_sha256_gkr::sha256::netlist;
use binary_jolt_sha256_gkr::witness::HonestWitness;
use std::time::Instant;

/// The transcript domain label.
pub const FLOCK_DOMAIN: &[u8] = b"binary-jolt-flock-v1";

/// The SHA-256 compression family's label.
pub const SHA256_FAMILY: &[u8] = b"sha256-compression";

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
    /// The zero-checks, top layer first.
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

/// The shared protocol head: both sides observe the domain, the family's
/// label and the dimensions.
fn observe_head<T: Challenger>(challenger: &mut T, family: &[u8], log_instances: usize) {
    challenger.observe_bytes(FLOCK_DOMAIN);
    challenger.observe_bytes(family);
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

/// The per-netlist wire coordinates of the flat table: `wire_coords[r]` is
/// the `(layer, slot)` the flat coordinate `boundary_bits + r` reads.
fn wire_coords(net: &Netlist) -> Vec<(usize, usize)> {
    let mut coords = Vec::new();
    for (layer, spec) in net.layers.iter().enumerate() {
        for slot in 0..spec.wires {
            coords.push((layer, slot));
        }
    }
    coords
}

/// The flat table's bit at coordinate `j` of one instance: a boundary bit,
/// a wire bit, or the padding's zero.
fn flat_bit(
    instance: &InstanceValues,
    wire_coords: &[(usize, usize)],
    boundary_bits: usize,
    j: usize,
) -> bool {
    if j < boundary_bits {
        instance.boundary_bits[j]
    } else {
        wire_coords
            .get(j - boundary_bits)
            .is_some_and(|&(layer, slot)| instance.buses[layer][slot])
    }
}

/// The form-value bit tables of one layer: `a`, `b` and `c ⊕ o` per
/// (instance, gate), with the wire gates' own output bit folded into `c_o`.
fn layer_bit_tables(
    net: &Netlist,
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
    net: &Netlist,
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

/// Check a witness against a netlist family: one row per instance, each row
/// the family's own boundary word count.
fn check_witness(
    net: &Netlist,
    log_instances: usize,
    witness: &HonestWitness,
) -> Result<(), ProveError> {
    if log_instances > crate::MAX_LOG_INSTANCES {
        return Err(ProveError::Shape);
    }
    if witness.boundary.words.len() != 1usize << log_instances {
        return Err(ProveError::InputLength);
    }
    if witness
        .boundary
        .words
        .iter()
        .any(|row| row.len() != net.boundary_words)
    {
        return Err(ProveError::InputLength);
    }
    Ok(())
}

/// Prove that the flat table satisfies every layer's residual for the
/// SHA-256 compression family.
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
    prove_family(
        challenger,
        &netlist(),
        SHA256_FAMILY,
        log_instances,
        witness,
    )
}

/// Prove the SHA-256 compression family, returning the phase timings of the
/// run.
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
    prove_timed_family(
        challenger,
        &netlist(),
        SHA256_FAMILY,
        log_instances,
        witness,
    )
}

/// Prove that the flat table satisfies every layer's residual for a netlist
/// family.
///
/// The family's label is bound into the transcript head, so a proof of one
/// family cannot be replayed as another. Otherwise the contract is
/// [`prove`]'s: bind the commitment digest first, authenticate the opening
/// the caller's verifier returns.
///
/// # Errors
/// Returns [`ProveError`] for a batch outside the admitted range, a witness
/// whose rows do not match the family's boundary, or a residual table that
/// does not vanish.
pub fn prove_family<T: Challenger>(
    challenger: &mut T,
    net: &Netlist,
    family: &[u8],
    log_instances: usize,
    witness: &HonestWitness,
) -> Result<Proof, ProveError> {
    prove_impl(challenger, net, family, log_instances, witness, None)
}

/// Prove a netlist family, returning the phase timings of the run.
///
/// # Errors
/// Returns the same errors as [`prove_family`].
pub fn prove_timed_family<T: Challenger>(
    challenger: &mut T,
    net: &Netlist,
    family: &[u8],
    log_instances: usize,
    witness: &HonestWitness,
) -> Result<(Proof, Timings), ProveError> {
    let mut timings = Timings::default();
    let proof = prove_impl(
        challenger,
        net,
        family,
        log_instances,
        witness,
        Some(&mut timings),
    )?;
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
    net: &Netlist,
    family: &[u8],
    log_instances: usize,
    witness: &HonestWitness,
    mut timings: Option<&mut Timings>,
) -> Result<Proof, ProveError> {
    check_witness(net, log_instances, witness)?;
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

    observe_head(challenger, family, log_instances);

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
        let [a_bits, b_bits, c_bits] = layer_bit_tables(net, &instances, layer, gate_pad);
        let tables_ns = start.elapsed().as_nanos() as u64;
        // The round-zero products ride inside the kernel; the runner measures
        // the kernel itself in isolation at the standard widths.
        let start = Instant::now();
        let (zerocheck, bound_challenges) =
            prove_zerocheck(challenger, &tau, &a_bits, &b_bits, &c_bits, rounds)?;
        let rounds_ns = start.elapsed().as_nanos() as u64;
        let bound_gate: Vec<F128> = bound_challenges[..gate_log].to_vec();
        let start = Instant::now();
        let (coeffs, consts) = decompose(net, boundary_bits, &bases, layer, &bound_gate, flat_pad);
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
    let mut w_tab = weight_table(&weighted, flat_pad);
    let coords = wire_coords(net);
    let rounds = log_instances + flat_log;
    let mut messages = Vec::with_capacity(rounds);
    let mut challenges = Vec::with_capacity(rounds);

    // Round zero consumes the flat table as the instances' own bits: the
    // padding cells are zero and the table is never lifted to field elements
    // whole — only the folded half table is, one field element per two cells.
    let mut message = [zero(), zero(), zero()];
    for k in 0..w_tab.len() / 2 {
        let (w0, w1) = (w_tab[2 * k], w_tab[2 * k + 1]);
        let (q0, q1) = (
            flat_bit(
                &instances[2 * k / flat_pad],
                &coords,
                boundary_bits,
                2 * k % flat_pad,
            ),
            flat_bit(
                &instances[(2 * k + 1) / flat_pad],
                &coords,
                boundary_bits,
                (2 * k + 1) % flat_pad,
            ),
        );
        let (dw, dq) = (w1 + w0, q0 ^ q1);
        if q0 {
            message[0] += w0;
            message[1] += dw;
        }
        message[1] += w0 * F128::from_raw(u128::from(u8::from(dq)));
        message[2] += dw * F128::from_raw(u128::from(u8::from(dq)));
    }
    let balanced = message[1] + message[2];
    if balanced != claimed_total {
        return Err(ProveError::NonVanishing);
    }
    for d in &message {
        challenger.observe(d);
    }
    let r0 = challenger.challenge();
    challenges.push(r0);
    messages.push(message);
    fold(&mut w_tab, r0);

    // The flat table's fold of round zero: `q[k] = q0 + r0·(q0 ⊕ q1)` for
    // each pair, the same values the whole-table fold would produce.
    let mut q_tab: Vec<F128> = Vec::with_capacity(n * flat_pad / 2);
    for k in 0..n * flat_pad / 2 {
        let (q0, q1) = (
            flat_bit(
                &instances[2 * k / flat_pad],
                &coords,
                boundary_bits,
                2 * k % flat_pad,
            ),
            flat_bit(
                &instances[(2 * k + 1) / flat_pad],
                &coords,
                boundary_bits,
                (2 * k + 1) % flat_pad,
            ),
        );
        let dq = F128::from_raw(u128::from(u8::from(q0 ^ q1)));
        q_tab.push(F128::from_raw(u128::from(u8::from(q0))) + r0 * dq);
    }

    for _round in 1..rounds {
        let half = w_tab.len() / 2;
        let mut message = [zero(), zero(), zero()];
        for k in 0..half {
            let (w0, w1) = (w_tab[2 * k], w_tab[2 * k + 1]);
            let (q0, q1) = (q_tab[2 * k], q_tab[2 * k + 1]);
            let (dw, dq) = (w1 + w0, q1 + q0);
            message[0] += w0 * q0;
            message[1] += w0 * dq + dw * q0;
            message[2] += dw * dq;
        }
        for d in &message {
            challenger.observe(d);
        }
        let r = challenger.challenge();
        challenges.push(r);
        fold(&mut w_tab, r);
        fold(&mut q_tab, r);
        messages.push(message);
    }
    let opening_value = q_tab[0];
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

/// Verify a flat Flock proof for the SHA-256 compression family and return
/// the opening on the flat table.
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
    verify_family(&netlist(), SHA256_FAMILY, log_instances, proof, challenger)
}

/// Verify a flat Flock proof of a netlist family.
///
/// The family's label must be the prover's, and the netlist the family's own:
/// a different family's proof fails the claim checks.
///
/// # Errors
/// Returns [`VerifierError`] for a malformed proof, a sum-check that does not
/// balance, or a claim inconsistent with the netlist.
pub fn verify_family<T: Challenger>(
    net: &Netlist,
    family: &[u8],
    log_instances: usize,
    proof: &Proof,
    challenger: &mut T,
) -> Result<Opening, VerifierError> {
    if log_instances > crate::MAX_LOG_INSTANCES {
        return Err(VerifierError::Shape);
    }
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
    observe_head(challenger, family, log_instances);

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

        let (coeffs, consts) = decompose(net, boundary_bits, &bases, layer, &bound_gate, flat_pad);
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
    let mut challenges = Vec::with_capacity(rounds);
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
