//! The routed flat reduction: the flat statement on the boundary table alone.
//!
//! The wire bits the flat paths commit become routed columns — virtual,
//! defined through the tensor — and the caller commits the boundary table
//! alone, the same table the layered GKR commits. The reduction:
//!
//! 1. The **check stage**: one zero-check of degree 3 over the (instance,
//!    check-gate) cube proves every check gate's residual `a·b ⊕ c`
//!    vanishes, the weight the public `eq(τ, ·)`.
//! 2. The **layer stages**, deepest layer first: every stage's three claims
//!    decompose through the routing tensor onto the sources — the boundary
//!    bits — and onto the shallower routed columns; a layer's stage
//!    certifies the claims its bus received with one cubic sum-check whose
//!    weight — the equality tables of the claims' instance points times
//!    their slot coefficients — is public on both sides. Layers whose
//!    wires no gate reads never receive a claim and have no stage.
//! 3. The **final batching sum-check**: one degree-2 sum-check over the
//!    (instance, boundary-coordinate) cube absorbs every stage's source
//!    claim and ends in one ordinary multilinear opening on the boundary
//!    table.
//!
//! The prover reveals each claim's value when the claim is created — a wire
//! claim's value when its stage decomposes, a source claim's value with the
//! stage — and the verifier checks each reveal against the stage's verified
//! combination; the next stage's sum-check then certifies the revealed wire
//! values, and the final sum-check the revealed source values, so a lying
//! reveal fails the sum-check that consumes it.
//!
//! # Security
//!
//! The reduction is a completeness- and soundness-critical protocol without a
//! Fiat-Shamir analysis: the [`Challenger`] contract is the caller's, as in
//! the Keccak and SHA-256 GKR crates. The returned [`Opening`] is an
//! ordinary multilinear evaluation of the boundary table; authenticate it
//! before accepting. No PCS is supplied.

use crate::tensor::{RoutingTensor, Stage, SEGMENT};
use crate::F128;
use crate::{ProveError, VerifierError};
use binary_jolt_sha256_gkr::netlist::{Gate, Netlist, Term};
use binary_jolt_sha256_gkr::sha256::{compress, BOUNDARY_WORDS, IV};
use binary_jolt_sha256_gkr::witness::{Boundary, HonestWitness};
use std::time::Instant;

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

/// A returned opening: authenticate the boundary table at `point` against
/// `value`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Opening {
    /// The opening point: the instance coordinates first (least
    /// significant first), then the boundary coordinate cube's variables.
    pub point: Vec<F128>,
    /// The claimed multilinear evaluation.
    pub value: F128,
}

/// One stage's cubic sum-check: the messages and the final claims.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StageProof {
    /// One cubic message per round, as coefficients `[c0, c1, c2, c3]`.
    pub messages: Vec<[F128; 4]>,
    /// The final claims `a`, `b`, `c` at the stage's bound point.
    pub claims: [F128; 3],
}

/// The final batching sum-check's messages and opening value.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FinalProof {
    /// One quadratic message per round, as coefficients `[d0, d1, d2]`.
    pub messages: Vec<[F128; 3]>,
    /// The claimed evaluation of the boundary table at the opening point.
    pub value: F128,
}

/// A complete routed reduction proof.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Proof {
    /// The check stage's zero-check.
    pub check: StageProof,
    /// The layer stages' sum-checks, deepest layer first.
    pub layers: Vec<StageProof>,
    /// The revealed claim values, in creation order: per stage, the wire
    /// claims' values for the target layers deepest first, then the source
    /// claim's value.
    pub reveals: Vec<F128>,
    /// The final batching sum-check over the boundary table.
    pub final_check: FinalProof,
}

/// Phase timings of one instrumented `prove` run, in nanoseconds.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Timings {
    /// The netlist evaluation over every instance of the padded boundary.
    pub evaluate: u64,
    /// The stages' bit tables, packed products and cubic sum-checks.
    pub stages: u64,
    /// The stages' decompositions and the revealed claim values.
    pub decompose: u64,
    /// The final weight table, the boundary table and the inner rounds.
    pub inner: u64,
}

/// One incoming claim on a layer's routed bus:
/// `Σ_j gammas[j] · bus(r_inst, j) = value`.
#[derive(Clone)]
struct Incoming {
    /// The claim's instance point.
    inst: Vec<F128>,
    /// The claim's slot coefficients over the layer's padded bus.
    gammas: Vec<F128>,
    /// The revealed claim value.
    value: F128,
}

/// One source claim on the boundary table:
/// `Σ_c mu[c] · boundary(r_inst, c) = value`.
struct SourceClaim {
    /// The claim's instance point.
    inst: Vec<F128>,
    /// The claim's coefficients over the boundary bits.
    mu: Vec<F128>,
    /// The revealed claim value.
    value: F128,
}

/// One stage's decomposition: the claims the tensor routes the stage's
/// verified combination onto.
struct Decomposition {
    /// The source coefficients over the boundary bits.
    mu: Vec<F128>,
    /// The wire coefficients per target layer, deepest layer first.
    gammas: Vec<(usize, Vec<F128>)>,
    /// The public constant the forms' flips carry.
    flips: F128,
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

/// Lift a bit to a field element.
fn bit(bit: bool) -> F128 {
    F128::from_raw(u128::from(u8::from(bit)))
}

/// The even-cell products of two bit tables, one field multiplication per
/// sixteen pairs through the RMFE-packed kernel.
fn round_zero_products(a: &[bool], b: &[bool]) -> Vec<F128> {
    let even_a: Vec<bool> = a.iter().step_by(2).copied().collect();
    let even_b: Vec<bool> = b.iter().step_by(2).copied().collect();
    binary_jolt_sha256_gkr::packed::and_packed(&even_a, &even_b)
        .iter()
        .map(|&p| bit(p))
        .collect()
}

/// One instance's boundary bits and wire buses.
#[derive(Clone)]
struct InstanceValues {
    boundary_bits: Vec<bool>,
    buses: Vec<Vec<bool>>,
}

/// The stage's gates with their indices in the stage's cube.
fn stage_gates(net: &Netlist, stage: Stage) -> Vec<(usize, &Gate)> {
    match stage {
        Stage::Check => {
            let mut gates = Vec::new();
            let mut index = 0;
            for layer in &net.layers {
                for gate in &layer.gates {
                    if gate.out.is_none() {
                        gates.push((index, gate));
                        index += 1;
                    }
                }
            }
            gates
        }
        Stage::Layer(layer) => net.layers[layer - 1]
            .gates
            .iter()
            .take(net.layers[layer - 1].wires)
            .enumerate()
            .collect(),
    }
}

/// The padded slot count of a layer's bus.
fn slot_pad(net: &Netlist, layer: usize) -> usize {
    1usize << var_log(net.layers[layer - 1].wires)
}

/// The form-value bit tables of one stage: `a`, `b` and `c` per (instance,
/// gate), the padding cells false.
fn stage_bit_tables(
    net: &Netlist,
    stage: Stage,
    instances: &[InstanceValues],
    pad: usize,
) -> [Vec<bool>; 3] {
    let n = instances.len();
    let gates = stage_gates(net, stage);
    let mut tables: [Vec<bool>; 3] = std::array::from_fn(|_| vec![false; n * pad]);
    for (g, gate) in &gates {
        for (i, instance) in instances.iter().enumerate() {
            let before = &instance.buses[..gate.layer - 1];
            tables[0][i * pad + g] = gate.a.evaluate(&instance.boundary_bits, before);
            tables[1][i * pad + g] = gate.b.evaluate(&instance.boundary_bits, before);
            tables[2][i * pad + g] = gate.c.evaluate(&instance.boundary_bits, before);
        }
    }
    tables
}

/// One degree-3 table-folding sum-check over the (instance, gate) cube with
/// the public weight `w`; the gate variables bind first, and round zero's
/// products arrive precomputed through the packed kernel.
struct CubicStage {
    messages: Vec<[F128; 4]>,
    challenges: Vec<F128>,
    claims: [F128; 3],
}

fn cubic_stage<T: Challenger>(
    challenger: &mut T,
    w: Vec<F128>,
    a: Vec<F128>,
    b: Vec<F128>,
    c: Vec<F128>,
    products: Vec<F128>,
    rounds: usize,
) -> CubicStage {
    let mut messages = Vec::new();
    let mut challenges = Vec::new();
    let mut tables: [Vec<F128>; 4] = [w, a, b, c];
    for round in 0..rounds {
        let [w, a, b, c] = &tables;
        let half = w.len() / 2;
        let mut message = [zero(), zero(), zero(), zero()];
        if round == 0 {
            // The full cube: bit-valued forms, the packed products
            // precomputed, and the bit-valued terms carried by conditional
            // adds.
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
    CubicStage {
        messages,
        challenges,
        claims: [a[0], b[0], c[0]],
    }
}

/// Replay one stage's cubic sum-check: every round balances against the
/// previous value, the public weight folds alongside, the claims are
/// observed, and the final value ties through the folded weight's
/// evaluation. Returns the challenges, the gate variables first.
fn replay_cubic<T: Challenger>(
    challenger: &mut T,
    mut w: Vec<F128>,
    stage: &StageProof,
    rounds: usize,
    claimed_total: F128,
) -> Result<Vec<F128>, VerifierError> {
    if stage.messages.len() != rounds {
        return Err(VerifierError::MessageCount);
    }
    let mut value = claimed_total;
    let mut challenges = Vec::with_capacity(rounds);
    for message in &stage.messages {
        for c in message {
            challenger.observe(c);
        }
        if value != message[1] + message[2] + message[3] {
            return Err(VerifierError::RoundMismatch);
        }
        let r = challenger.challenge();
        challenges.push(r);
        let r2 = r * r;
        value = message[0] + message[1] * r + message[2] * r2 + message[3] * r2 * r;
        fold(&mut w, r);
    }
    for claim in &stage.claims {
        challenger.observe(claim);
    }
    if value != w[0] * (stage.claims[0] * stage.claims[1] + stage.claims[2]) {
        return Err(VerifierError::ClaimMismatch);
    }
    Ok(challenges)
}

/// Decompose a stage's claims through the routing tensor: the stage's
/// verified combination falls on the sources — the boundary bits — and on
/// the shallower routed columns, with the flips carried as the public
/// constant. The target layers come out deepest first.
fn decompose(
    tensor: &RoutingTensor,
    stage: Stage,
    bound_gate: &[F128],
    lambdas: &[F128; 3],
    boundary_bits: usize,
    net: &Netlist,
) -> Decomposition {
    let mut mu = vec![zero(); boundary_bits];
    let mut gammas: Vec<(usize, Vec<F128>)> = Vec::new();
    let mut flips = zero();
    for entry in tensor.entries().iter().filter(|e| e.stage == stage) {
        let weight = lambdas[entry.form] * eq_at(bound_gate, entry.gate);
        if weight == zero() {
            continue;
        }
        match entry.term {
            Term::Boundary { word, bit } => {
                mu[word * 32 + bit] += weight;
            }
            Term::Wire { layer: m, slot } => {
                let pad = slot_pad(net, m);
                let row = if let Some(row) = gammas.iter_mut().find(|(layer, _)| *layer == m) {
                    row
                } else {
                    gammas.push((m, vec![zero(); pad]));
                    let end = gammas.len() - 1;
                    &mut gammas[end]
                };
                if slot < row.1.len() {
                    row.1[slot] += weight;
                }
            }
        }
    }
    for (gate_index, gate) in stage_gates(net, stage) {
        let weight = eq_at(bound_gate, gate_index);
        if weight == zero() {
            continue;
        }
        for (form, flip) in [gate.a.flip, gate.b.flip, gate.c.flip].iter().enumerate() {
            if *flip {
                flips += lambdas[form] * weight;
            }
        }
    }
    gammas.sort_by_key(|(layer, _)| std::cmp::Reverse(*layer));
    Decomposition { mu, gammas, flips }
}

/// The value of one wire claim: `Σ_j gammas[j] · bus(r_inst, j)`.
fn bus_claim_value(
    eq_inst: &[F128],
    gammas: &[F128],
    instances: &[InstanceValues],
    layer: usize,
) -> F128 {
    let mut acc = zero();
    for (i, instance) in instances.iter().enumerate() {
        let scale = eq_inst[i];
        if scale == zero() {
            continue;
        }
        let bus = &instance.buses[layer - 1];
        let mut dot = zero();
        for (j, gamma) in gammas.iter().enumerate() {
            if *gamma != zero() && j < bus.len() && bus[j] {
                dot += *gamma;
            }
        }
        acc += scale * dot;
    }
    acc
}

/// The value of one source claim: `Σ_c mu[c] · boundary(r_inst, c)`.
fn source_claim_value(eq_inst: &[F128], mu: &[F128], instances: &[InstanceValues]) -> F128 {
    let mut acc = zero();
    for (i, instance) in instances.iter().enumerate() {
        let scale = eq_inst[i];
        if scale == zero() {
            continue;
        }
        let mut dot = zero();
        for (c, m) in mu.iter().enumerate() {
            if *m != zero() && c < instance.boundary_bits.len() && instance.boundary_bits[c] {
                dot += *m;
            }
        }
        acc += scale * dot;
    }
    acc
}

/// The combined weight of one layer stage's incoming claims:
/// `w(i, j) = Σ_s eq(r_inst^s, i) · gammas_s[j]`.
fn layer_weight(incoming: &[Incoming], n: usize, pad: usize) -> Vec<F128> {
    let mut w = vec![zero(); n * pad];
    for claim in incoming {
        let eq_inst = eq_table(&claim.inst);
        for (i, e) in eq_inst.iter().enumerate() {
            if *e == zero() {
                continue;
            }
            let row = &mut w[i * pad..(i + 1) * pad];
            for (j, gamma) in claim.gammas.iter().enumerate() {
                if *gamma != zero() && j < row.len() {
                    row[j] += *e * *gamma;
                }
            }
        }
    }
    w
}

/// The final weight table over the (instance, boundary-coordinate) cube:
/// `w(i, c) = Σ_s lambda_s · eq(r_inst^s, i) · mu_s[c]`.
fn final_weight(
    source_claims: &[SourceClaim],
    lambdas: &[F128],
    n: usize,
    pad: usize,
) -> Vec<F128> {
    let mut w = vec![zero(); n * pad];
    for (s, claim) in source_claims.iter().enumerate() {
        let eq_inst = eq_table(&claim.inst);
        for (i, e) in eq_inst.iter().enumerate() {
            let scale = lambdas[s] * *e;
            if scale == zero() {
                continue;
            }
            let row = &mut w[i * pad..(i + 1) * pad];
            for (c, m) in claim.mu.iter().enumerate() {
                if *m != zero() && c < row.len() {
                    row[c] += scale * *m;
                }
            }
        }
    }
    w
}

/// The boundary table lifted over the (instance, coordinate) cube, padded.
fn boundary_table(instances: &[InstanceValues], pad: usize) -> Vec<F128> {
    let mut table = Vec::with_capacity(instances.len() * pad);
    for instance in instances {
        for c in 0..pad {
            table.push(bit(
                c < instance.boundary_bits.len() && instance.boundary_bits[c]
            ));
        }
    }
    table
}

/// The shared protocol head: both sides observe the domain and the dimensions.
fn observe_head<T: Challenger>(
    challenger: &mut T,
    log_instances: usize,
    log_padded: usize,
    check_log: usize,
    coord_log: usize,
) {
    challenger.observe_bytes(ROUTER_DOMAIN);
    challenger.observe(&F128::from_raw(u128::try_from(log_instances).unwrap_or(0)));
    challenger.observe(&F128::from_raw(u128::try_from(log_padded).unwrap_or(0)));
    challenger.observe(&F128::from_raw(u128::try_from(check_log).unwrap_or(0)));
    challenger.observe(&F128::from_raw(u128::try_from(coord_log).unwrap_or(0)));
}

/// Sample a point of `vars` coordinates.
fn sample_point<T: Challenger>(challenger: &mut T, vars: usize) -> Vec<F128> {
    (0..vars).map(|_| challenger.challenge()).collect()
}

/// Prove that the boundary table follows the compression, with every routed
/// column certified through the tensor.
///
/// Bind the commitment digest to the challenger before calling. The proof
/// opens the boundary table at the point returned by [`verify`]; the caller
/// authenticates the value.
///
/// # Errors
/// Returns [`ProveError`] for a batch outside the admitted range, a
/// witness whose length does not match the batch, or a witness whose check
/// gates do not vanish — in which case no proof exists.
pub fn prove<T: Challenger>(
    challenger: &mut T,
    log_instances: usize,
    witness: &HonestWitness,
) -> Result<Proof, ProveError> {
    prove_impl(challenger, log_instances, witness, None)
}

/// Prove, returning the phase timings of the run.
///
/// The same reduction as [`prove`], with [`Timings`] for the
/// host-calibration measurements; the instrumentation observes no
/// challenges and changes no messages.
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

/// The boundary row of one padding instance: the initial chaining value
/// under a zero block, the padding the witness generation treats like any
/// honest call.
#[must_use]
pub fn padding_row() -> [u32; BOUNDARY_WORDS] {
    let trace = compress(&IV, &[0; 16]);
    let mut row = [0u32; BOUNDARY_WORDS];
    row[..8].copy_from_slice(&IV);
    row[24..88].copy_from_slice(&trace.a);
    row[88..152].copy_from_slice(&trace.e);
    row[152..200].copy_from_slice(&trace.w[16..64]);
    row[200..208].copy_from_slice(&trace.out);
    row
}

/// Pad a boundary to `log_padded` instances with honest padding rows.
///
/// # Errors
/// Returns [`ProveError::InputLength`] when the boundary already has more
/// rows than the padded batch.
pub fn pad_boundary(boundary: &Boundary, log_padded: usize) -> Result<Boundary, ProveError> {
    let padded = 1usize << log_padded;
    if boundary.words.len() > padded {
        return Err(ProveError::InputLength);
    }
    let mut words = boundary.words.clone();
    while words.len() < padded {
        words.push(padding_row());
    }
    Ok(Boundary { words })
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
    let tensor = RoutingTensor::new();
    let net = tensor.netlist();
    let log_padded = log_instances.max(SEGMENT.ilog2() as usize);
    let boundary = pad_boundary(&witness.boundary, log_padded)?;
    let boundary_bits = tensor.boundary_bits();
    let coord_log = var_log(boundary_bits);
    let n = 1usize << log_padded;
    let check_log = var_log(tensor.check_gates());
    let claimed = tensor.stage_layers();

    observe_head(challenger, log_instances, log_padded, check_log, coord_log);
    let tau = sample_point(challenger, log_padded + check_log);

    // The instances: one netlist evaluation per padded boundary row, with
    // the non-vanishing check in the same pass — a witness whose check
    // gates do not all vanish has no proof.
    let start = Instant::now();
    let instances: Vec<InstanceValues> = boundary
        .words
        .iter()
        .map(|row| {
            let bits = row
                .iter()
                .flat_map(|word| (0..32).map(move |bit| word >> bit & 1 == 1))
                .collect::<Vec<bool>>();
            let (buses, checks) = net.evaluate(&bits);
            if checks.iter().any(|layer| layer.iter().any(|v| *v)) {
                return Err(ProveError::NonVanishing);
            }
            Ok(InstanceValues {
                boundary_bits: bits,
                buses,
            })
        })
        .collect::<Result<Vec<_>, _>>()?;
    let evaluate_ns = start.elapsed().as_nanos() as u64;

    // The per-layer claim registry: the incoming claims each layer's stage
    // certifies, appended as the stages decompose.
    let mut incoming: Vec<Vec<Incoming>> = vec![Vec::new(); net.layers.len()];
    let mut source_claims: Vec<SourceClaim> = Vec::new();
    let mut reveals: Vec<F128> = Vec::new();
    let mut layer_proofs: Vec<StageProof> = Vec::new();
    let mut stages_ns = 0u64;
    let mut decompose_ns = 0u64;

    // The check stage: the zero-check over the (instance, check-gate) cube.
    let start = Instant::now();
    let check_pad = 1usize << check_log;
    let [a_bits, b_bits, c_bits] = stage_bit_tables(net, Stage::Check, &instances, check_pad);
    let products = round_zero_products(&a_bits, &b_bits);
    let check = cubic_stage(
        challenger,
        eq_table(&tau),
        a_bits.iter().copied().map(bit).collect(),
        b_bits.iter().copied().map(bit).collect(),
        c_bits.iter().copied().map(bit).collect(),
        products,
        check_log + log_padded,
    );
    stages_ns += start.elapsed().as_nanos() as u64;
    for claim in &check.claims {
        challenger.observe(claim);
    }
    let bound_gate: Vec<F128> = check.challenges[..check_log].to_vec();
    let bound_inst: Vec<F128> = check.challenges[check_log..].to_vec();

    let start = Instant::now();
    let lambdas = [
        challenger.challenge(),
        challenger.challenge(),
        challenger.challenge(),
    ];
    let decomposed = decompose(
        &tensor,
        Stage::Check,
        &bound_gate,
        &lambdas,
        boundary_bits,
        net,
    );
    let eq_inst = eq_table(&bound_inst);
    for (m, gammas) in &decomposed.gammas {
        let value = bus_claim_value(&eq_inst, gammas, &instances, *m);
        reveals.push(value);
        challenger.observe(&reveals[reveals.len() - 1]);
        incoming[m - 1].push(Incoming {
            inst: bound_inst.clone(),
            gammas: gammas.clone(),
            value,
        });
    }
    let source_value = source_claim_value(&eq_inst, &decomposed.mu, &instances);
    reveals.push(source_value);
    challenger.observe(&reveals[reveals.len() - 1]);
    source_claims.push(SourceClaim {
        inst: bound_inst,
        mu: decomposed.mu,
        value: source_value,
    });
    decompose_ns += start.elapsed().as_nanos() as u64;

    // The layer stages, deepest layer first: each certifies the claims its
    // bus received, and its decomposition feeds the shallower buses.
    for m in &claimed {
        let m = *m;
        let pad = slot_pad(net, m);
        let slot_log = var_log(net.layers[m - 1].wires);
        let start = Instant::now();
        let w = layer_weight(&incoming[m - 1], n, pad);
        let [a_bits, b_bits, c_bits] = stage_bit_tables(net, Stage::Layer(m), &instances, pad);
        let products = round_zero_products(&a_bits, &b_bits);
        let stage = cubic_stage(
            challenger,
            w,
            a_bits.iter().copied().map(bit).collect(),
            b_bits.iter().copied().map(bit).collect(),
            c_bits.iter().copied().map(bit).collect(),
            products,
            slot_log + log_padded,
        );
        stages_ns += start.elapsed().as_nanos() as u64;
        for claim in &stage.claims {
            challenger.observe(claim);
        }
        layer_proofs.push(StageProof {
            messages: stage.messages,
            claims: stage.claims,
        });
        let bound_gate: Vec<F128> = stage.challenges[..slot_log].to_vec();
        let bound_inst: Vec<F128> = stage.challenges[slot_log..].to_vec();

        let start = Instant::now();
        let lambdas = [
            challenger.challenge(),
            challenger.challenge(),
            challenger.challenge(),
        ];
        let decomposed = decompose(
            &tensor,
            Stage::Layer(m),
            &bound_gate,
            &lambdas,
            boundary_bits,
            net,
        );
        let eq_inst = eq_table(&bound_inst);
        for (target, gammas) in &decomposed.gammas {
            let value = bus_claim_value(&eq_inst, gammas, &instances, *target);
            reveals.push(value);
            challenger.observe(&reveals[reveals.len() - 1]);
            incoming[target - 1].push(Incoming {
                inst: bound_inst.clone(),
                gammas: gammas.clone(),
                value,
            });
        }
        let source_value = source_claim_value(&eq_inst, &decomposed.mu, &instances);
        reveals.push(source_value);
        challenger.observe(&reveals[reveals.len() - 1]);
        source_claims.push(SourceClaim {
            inst: bound_inst,
            mu: decomposed.mu,
            value: source_value,
        });
        decompose_ns += start.elapsed().as_nanos() as u64;
    }

    // The final batching sum-check over the boundary table.
    let start = Instant::now();
    let lambdas_f: Vec<F128> = source_claims
        .iter()
        .map(|_| challenger.challenge())
        .collect();
    let claimed_total = source_claims
        .iter()
        .zip(&lambdas_f)
        .fold(zero(), |acc, (claim, lambda)| acc + *lambda * claim.value);
    let coord_pad = 1usize << coord_log;
    let w_tab = final_weight(&source_claims, &lambdas_f, n, coord_pad);
    let table = boundary_table(&instances, coord_pad);

    let rounds = coord_log + log_padded;
    let mut messages = Vec::new();
    let mut challenges = Vec::new();
    let mut tables = [w_tab, table];
    for round in 0..rounds {
        let [w, q] = &tables;
        let half = w.len() / 2;
        let mut message = [zero(), zero(), zero()];
        for k in 0..half {
            let (w0, w1) = (w[2 * k], w[2 * k + 1]);
            let (q0, q1) = (q[2 * k], q[2 * k + 1]);
            let (dw, dq) = (w1 + w0, q1 + q0);
            if round == 0 {
                // The boundary table is bits: the weighted terms are
                // conditional adds.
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
        t.stages = stages_ns;
        t.decompose = decompose_ns;
        t.inner = inner_ns;
    }

    Ok(Proof {
        check: StageProof {
            messages: check.messages,
            claims: check.claims,
        },
        layers: layer_proofs,
        reveals,
        final_check: FinalProof {
            messages,
            value: opening_value,
        },
    })
}

/// Verify a routed reduction proof and return the opening on the boundary
/// table.
///
/// Bind the same commitment digest to the challenger before calling.
/// Authenticate the returned [`Opening`] against the committed boundary
/// table before accepting.
///
/// # Errors
/// Returns [`VerifierError`] for a malformed proof, an unbalanced round, a
/// reveal that does not sum to its stage's combination, or a claim
/// inconsistent with the netlist.
pub fn verify<T: Challenger>(
    log_instances: usize,
    proof: &Proof,
    challenger: &mut T,
) -> Result<Opening, VerifierError> {
    if log_instances > crate::MAX_LOG_INSTANCES {
        return Err(VerifierError::StageMismatch);
    }
    let tensor = RoutingTensor::new();
    let net = tensor.netlist();
    let log_padded = log_instances.max(SEGMENT.ilog2() as usize);
    let boundary_bits = tensor.boundary_bits();
    let coord_log = var_log(boundary_bits);
    let n = 1usize << log_padded;
    let check_log = var_log(tensor.check_gates());
    let claimed = tensor.stage_layers();
    if proof.layers.len() != claimed.len() {
        return Err(VerifierError::StageMismatch);
    }

    observe_head(challenger, log_instances, log_padded, check_log, coord_log);
    let tau = sample_point(challenger, log_padded + check_log);

    let mut incoming: Vec<Vec<Incoming>> = vec![Vec::new(); net.layers.len()];
    let mut source_claims: Vec<SourceClaim> = Vec::new();
    let mut reveal_at = 0usize;
    let next_reveal = |reveals: &[F128], at: &mut usize| -> Result<F128, VerifierError> {
        if *at >= reveals.len() {
            return Err(VerifierError::RevealMismatch);
        }
        let value = reveals[*at];
        *at += 1;
        Ok(value)
    };

    // The check stage.
    let challenges = replay_cubic(
        challenger,
        eq_table(&tau),
        &proof.check,
        check_log + log_padded,
        zero(),
    )?;
    let bound_gate: Vec<F128> = challenges[..check_log].to_vec();
    let bound_inst: Vec<F128> = challenges[check_log..].to_vec();
    let lambdas = [
        challenger.challenge(),
        challenger.challenge(),
        challenger.challenge(),
    ];
    let combined = lambdas[0] * proof.check.claims[0]
        + lambdas[1] * proof.check.claims[1]
        + lambdas[2] * proof.check.claims[2];
    let decomposed = decompose(
        &tensor,
        Stage::Check,
        &bound_gate,
        &lambdas,
        boundary_bits,
        net,
    );
    let mut sum = decomposed.flips;
    for (m, gammas) in &decomposed.gammas {
        let value = next_reveal(&proof.reveals, &mut reveal_at)?;
        challenger.observe(&value);
        sum += value;
        incoming[m - 1].push(Incoming {
            inst: bound_inst.clone(),
            gammas: gammas.clone(),
            value,
        });
    }
    let source_value = next_reveal(&proof.reveals, &mut reveal_at)?;
    challenger.observe(&source_value);
    sum += source_value;
    if combined != sum {
        return Err(VerifierError::RevealMismatch);
    }
    source_claims.push(SourceClaim {
        inst: bound_inst,
        mu: decomposed.mu,
        value: source_value,
    });

    // The layer stages.
    for (m, stage) in claimed.iter().zip(&proof.layers) {
        let m = *m;
        let pad = slot_pad(net, m);
        let slot_log = var_log(net.layers[m - 1].wires);
        let claimed_total = incoming[m - 1]
            .iter()
            .fold(zero(), |acc, claim| acc + claim.value);
        let w = layer_weight(&incoming[m - 1], n, pad);
        let challenges = replay_cubic(challenger, w, stage, slot_log + log_padded, claimed_total)?;
        let bound_gate: Vec<F128> = challenges[..slot_log].to_vec();
        let bound_inst: Vec<F128> = challenges[slot_log..].to_vec();
        let lambdas = [
            challenger.challenge(),
            challenger.challenge(),
            challenger.challenge(),
        ];
        let combined = lambdas[0] * stage.claims[0]
            + lambdas[1] * stage.claims[1]
            + lambdas[2] * stage.claims[2];
        let decomposed = decompose(
            &tensor,
            Stage::Layer(m),
            &bound_gate,
            &lambdas,
            boundary_bits,
            net,
        );
        let mut sum = decomposed.flips;
        for (target, gammas) in &decomposed.gammas {
            let value = next_reveal(&proof.reveals, &mut reveal_at)?;
            challenger.observe(&value);
            sum += value;
            incoming[target - 1].push(Incoming {
                inst: bound_inst.clone(),
                gammas: gammas.clone(),
                value,
            });
        }
        let source_value = next_reveal(&proof.reveals, &mut reveal_at)?;
        challenger.observe(&source_value);
        sum += source_value;
        if combined != sum {
            return Err(VerifierError::RevealMismatch);
        }
        source_claims.push(SourceClaim {
            inst: bound_inst,
            mu: decomposed.mu,
            value: source_value,
        });
    }
    if reveal_at != proof.reveals.len() {
        return Err(VerifierError::RevealMismatch);
    }

    // The final batching sum-check over the boundary table.
    let lambdas_f: Vec<F128> = source_claims
        .iter()
        .map(|_| challenger.challenge())
        .collect();
    let claimed_total = source_claims
        .iter()
        .zip(&lambdas_f)
        .fold(zero(), |acc, (claim, lambda)| acc + *lambda * claim.value);
    let coord_pad = 1usize << coord_log;
    let mut w_tab = final_weight(&source_claims, &lambdas_f, n, coord_pad);

    let inner_rounds = coord_log + log_padded;
    if proof.final_check.messages.len() != inner_rounds {
        return Err(VerifierError::MessageCount);
    }
    let mut inner_value = claimed_total;
    let mut challenges = Vec::with_capacity(inner_rounds);
    for message in &proof.final_check.messages {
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
    challenger.observe(&proof.final_check.value);
    if inner_value != w_tab[0] * proof.final_check.value {
        return Err(VerifierError::ClaimMismatch);
    }
    let mut point: Vec<F128> = challenges[coord_log..].to_vec();
    point.extend_from_slice(&challenges[..coord_log]);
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
