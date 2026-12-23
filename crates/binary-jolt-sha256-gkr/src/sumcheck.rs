//! The layered GKR reduction of a fixed compression netlist, family-generic.
//!
//! One batch of `2^n` compressions shares one boundary table `Q(instance, word, bit)`,
//! each instance's words zero-padded to a power of two — SHA-256's 208 words to 256,
//! BLAKE2s' 355 to 512 — so the table's word coordinate stays a whole number of
//! variables. After the caller binds its commitment digest, both sides sample the
//! instance point `rho`. Then, per layer from the top down, the protocol runs one
//! cubic sumcheck over the (instance, gate) indices whose weight table gamma-mixes
//! the layer's residual zero-test with the claims absorbed from the layers above.
//! The sumcheck binds the gate variables first and the instance variables after,
//! least significant bit first. Its final claims `a(tau)`, `b(tau)` and `c(tau)`
//! decompose, through the netlist's affine coefficients, into claims on the shallower
//! wire buses and the boundary. After the bottom layer, one quadratic sumcheck
//! collapses the accumulated boundary claims into a single point opening on `Q`,
//! which [`verify_netlist`] returns for the caller to authenticate against its
//! commitment.
//!
//! [`prove_netlist`] and its companions take any netlist, its transcript domain
//! label and its boundary rows; the table width follows the netlist's
//! `boundary_words` through [`Netlist::boundary_pad`](crate::netlist::Netlist::boundary_pad).
//! The SHA-256 wrappers [`prove`], [`prove_timed`] and [`verify`] bind the
//! SHA-256 netlist and its domain; the BLAKE2s crate binds its own through the
//! same entry points.
//!
//! The round computation is the table-folding version, clear over clever but no
//! longer purely scalar: the prover materializes the weight and form-value tables
//! once per layer and folds them in half each round — in place, into their front
//! halves. See [`crate::packed`] for the RMFE-packed product kernel that carries
//! sixteen gates per field multiplication, the model for making wide layers
//! competitive. The kernel rides inside the reduction: the zeroth round of every
//! layer's sumcheck — the one over the full `(instance, gate)` cube, where the
//! form tables are still bits — forms its even-cell products `a_0 · b_0` through
//! the packed kernel, one field multiplication per sixteen cells, so a
//! `2^16`-wide layer spends 4,096 products where the scalar path spends 65,536.
//! The coefficients the messages carry are unchanged, so the protocol and the
//! verifier are exactly the scalar ones.

use crate::error::{ProveError, VerifierError};
use crate::netlist::{Netlist, Term};
use crate::sha256::netlist as sha256_netlist;
use crate::{packed, HonestWitness, F128, MAX_LOG_INSTANCES};
use std::time::Instant;

/// The SHA-256 family's transcript domain label.
pub const SHA256_GKR_DOMAIN: &[u8] = b"binary-jolt-sha256-gkr-v1";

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

/// A returned opening: authenticate `Q` at `point` against `value`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Opening {
    /// The opening point: the instance coordinates first (least significant
    /// first), then the word coordinates of `word * 32 + bit`.
    pub point: Vec<F128>,
    /// The claimed multilinear evaluation.
    pub value: F128,
}

/// One layer's messages and final claims.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LayerProof {
    /// One cubic message per round, as coefficients `[c0, c1, c2, c3]`.
    pub messages: Vec<[F128; 4]>,
    /// The final claims `a`, `b`, `c` at the bound point.
    pub claims: [F128; 3],
    /// The decomposed claim values: three per target, the wire buses `1..layer`
    /// then the boundary.
    pub buses: Vec<F128>,
}

/// The boundary sumcheck's messages and final value.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BoundaryProof {
    /// One quadratic message per round, as coefficients `[d0, d1, d2]`.
    pub messages: Vec<[F128; 3]>,
    /// The claimed evaluation of `Q` at the opening point.
    pub value: F128,
}

/// A complete reduction proof.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Proof {
    /// The layers' sumchecks, top layer first.
    pub layers: Vec<LayerProof>,
    /// The boundary sumcheck.
    pub boundary: BoundaryProof,
}

/// An absorbed linear claim on one bus: `sum inst[i] * gate[v] * bus[i, v] = value`.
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

/// Bind a table's leading (least significant) variable to `r`, in place: the
/// multilinear extension becomes `(1 + r)` times the even entries plus `r` times
/// the odd, written back into the table's front half.
fn fold(table: &mut Vec<F128>, r: F128) {
    let half = table.len() / 2;
    for k in 0..half {
        let (even, odd) = (table[2 * k], table[2 * k + 1]);
        table[k] = even + r * (even + odd);
    }
    table.truncate(half);
}

/// Fold a bit-valued table's leading (least significant) variable to `r` in
/// place, through the four constants the fold of bits can take.
///
/// The fold of bits `e, o` is `e + r · (e + o)`, which is zero when both
/// clear, `r` when only the odd entry is set, one when both are set (equal
/// bits' difference vanishes) and `1 + r` when only the even entry is set —
/// four constants, so the zeroth round's bit tables fold without the general
/// fold's field multiplication per entry.
fn fold_bits(table: &mut Vec<F128>, r: F128) {
    let half = table.len() / 2;
    for k in 0..half {
        let (e, o) = (table[2 * k], table[2 * k + 1]);
        table[k] = match (e != zero(), o != zero()) {
            (true, true) => one(),
            (true, false) => one() + r,
            (false, true) => r,
            (false, false) => zero(),
        };
    }
    table.truncate(half);
}

/// The number of sumcheck variables of a gate count.
fn var_log(count: usize) -> usize {
    count.next_power_of_two().ilog2() as usize
}

/// The shared protocol head: both sides observe the domain and the batch dimension.
fn observe_head<T: Challenger>(challenger: &mut T, domain: &[u8], log_instances: usize) {
    challenger.observe_bytes(domain);
    challenger.observe(&F128::from_raw(u128::try_from(log_instances).unwrap_or(0)));
}

/// Sample a point of `vars` coordinates.
fn sample_point<T: Challenger>(challenger: &mut T, vars: usize) -> Vec<F128> {
    (0..vars).map(|_| challenger.challenge()).collect()
}

/// One instance's boundary bits and wire buses.
#[derive(Clone)]
struct InstanceValues {
    /// The boundary bits, `net.boundary_words * 32` of them.
    boundary_bits: Vec<bool>,
    /// The wire buses, `buses[layer][slot]`.
    buses: Vec<Vec<bool>>,
}

/// Evaluate the netlist for every instance of a boundary's rows.
fn evaluate_all(net: &Netlist, rows: &[Vec<u32>]) -> Vec<InstanceValues> {
    rows.iter()
        .map(|row| {
            let mut boundary_bits = vec![false; net.boundary_words * 32];
            for (word, value) in row.iter().enumerate() {
                for bit in 0..32 {
                    boundary_bits[word * 32 + bit] = (value >> bit) & 1 == 1;
                }
            }
            let (buses, _checks) = net.evaluate(&boundary_bits);
            InstanceValues {
                boundary_bits,
                buses,
            }
        })
        .collect()
}

/// The form-value bit tables of one layer: `a`, `b` and `c` per (instance, gate).
///
/// The forms evaluate to bits, and the zeroth sumcheck round — the one over the
/// full cube — multiplies them as bits: [`round_zero_products`] packs those
/// products sixteen per field multiplication through [`crate::packed`].
fn form_bit_tables(
    net: &Netlist,
    instances: &[InstanceValues],
    layer: usize,
    gate_pad: usize,
) -> [Vec<bool>; 3] {
    let n = instances.len();
    let gates = &net.layers[layer].gates;
    let mut tables = [
        vec![false; n * gate_pad],
        vec![false; n * gate_pad],
        vec![false; n * gate_pad],
    ];
    for (i, instance) in instances.iter().enumerate() {
        let before = &instance.buses[..layer];
        for (g, gate) in gates.iter().enumerate() {
            let forms = [&gate.a, &gate.b, &gate.c];
            for (t, form) in forms.iter().enumerate() {
                tables[t][i * gate_pad + g] = form.evaluate(&instance.boundary_bits, before);
            }
        }
    }
    tables
}

/// Lift a bit table to field elements.
fn lift(bits: &[bool]) -> Vec<F128> {
    bits.iter()
        .map(|&bit| F128::from_raw(u128::from(u8::from(bit))))
        .collect()
}

/// The even-cell bit products of two form tables: the four products the
/// zeroth round's message needs, one field multiplication per sixteen pairs
/// each through the RMFE-packed kernel.
///
/// Pair `k`'s products are `a[2k] · b[2k]`, `a[2k] · db`, `da · b[2k]` and
/// `da · db`, where `da` and `db` are the pair differences. Every product the
/// zeroth round's cubic message carries is one of these four or the carry bit
/// `c0` and `dc`, so the round runs on the packed tables alone.
#[derive(Clone, Debug, Default)]
struct RoundZeroProducts {
    /// `a0 · b0`.
    p: Vec<bool>,
    /// `a0 · db`.
    e1: Vec<bool>,
    /// `da · b0`.
    e2: Vec<bool>,
    /// `da · db`.
    e3: Vec<bool>,
}

fn round_zero_products(a: &[bool], b: &[bool]) -> RoundZeroProducts {
    let even_a: Vec<bool> = a.iter().step_by(2).copied().collect();
    let even_b: Vec<bool> = b.iter().step_by(2).copied().collect();
    let da: Vec<bool> = a.chunks(2).map(|pair| pair[0] ^ pair[1]).collect();
    let db: Vec<bool> = b.chunks(2).map(|pair| pair[0] ^ pair[1]).collect();
    RoundZeroProducts {
        p: packed::and_packed(&even_a, &even_b),
        e1: packed::and_packed(&even_a, &db),
        e2: packed::and_packed(&da, &even_b),
        e3: packed::and_packed(&da, &db),
    }
}

/// The gamma-mixed weight table over the (instance, gate) space.
///
/// Zero gate weights (the residual claim's vector is sparse) contribute zero
/// terms and are skipped.
fn weight_table(claims: &[(&Claim, F128)], gate_pad: usize) -> Vec<F128> {
    let n = claims.first().map_or(1, |(c, _)| c.inst.len());
    let mut table = vec![zero(); n * gate_pad];
    for (claim, gamma) in claims {
        for (i, inst_w) in claim.inst.iter().enumerate() {
            let scale = *gamma * *inst_w;
            if scale == zero() {
                continue;
            }
            let row = &mut table[i * gate_pad..(i + 1) * gate_pad];
            for (g, gate_w) in claim.gate.iter().enumerate() {
                if *gate_w == zero() {
                    continue;
                }
                row[g] += scale * *gate_w;
            }
        }
    }
    table
}

/// One cubic table-folding sumcheck over the (instance, gate) space; the gate
/// variables bind first. The tables fold in half per round. The zeroth round
/// runs over the full cube, where the form tables are bits and the round is
/// multiplication-free: its four bit products arrive precomputed through the
/// RMFE-packed kernel (`RoundZeroProducts`, one field multiplication per
/// sixteen pairs each), every weighted term adds the weight exactly when its
/// bit is set, and the bit tables fold through the constants of
/// [`fold_bits`] — only the weight table's fold keeps its per-entry
/// multiplication.
struct LayerSumcheck {
    messages: Vec<[F128; 4]>,
    challenges: Vec<F128>,
    a: F128,
    b: F128,
    c: F128,
}

fn layer_sumcheck<T: Challenger>(
    challenger: &mut T,
    w: Vec<F128>,
    a: Vec<F128>,
    b: Vec<F128>,
    c: Vec<F128>,
    products: RoundZeroProducts,
    rounds: usize,
) -> LayerSumcheck {
    debug_assert_eq!(
        products.p.len(),
        w.len() / 2,
        "one even-cell product per pair"
    );
    let mut messages = Vec::new();
    let mut challenges = Vec::new();
    let mut tables: [Vec<F128>; 4] = [w, a, b, c];
    for round in 0..rounds {
        let [w, a, b, c] = &tables;
        let half = w.len() / 2;
        let mut message = [zero(), zero(), zero(), zero()];
        if round == 0 {
            // The full cube: bit-valued forms, packed products, no field
            // multiplication. The cubic message over the pair is
            // `w(X)·a(X)·b(X) + w(X)·c(X)` with `w(X) = w0 + X·dw` and the
            // bit differences `da`, `db`, `dc`; its products of bits — `p`,
            // `e1`, `e2`, `e3` — arrive through the packed kernel, and in
            // characteristic two each weighted term is the weight itself or
            // zero, so the round only adds: `m1`'s `w0 · (a0·db + da·b0 +
            // dc)` is three conditional adds of `w0`, `m2`'s and `m3`'s
            // terms likewise.
            for k in 0..half {
                let (w0, w1) = (w[2 * k], w[2 * k + 1]);
                let dw = w1 + w0;
                let c0 = c[2 * k] != zero();
                let dc = c[2 * k] != c[2 * k + 1];
                let (p, e1, e2, e3) = (
                    products.p[k],
                    products.e1[k],
                    products.e2[k],
                    products.e3[k],
                );
                if p {
                    message[0] += w0;
                    message[1] += dw;
                }
                if c0 {
                    message[0] += w0;
                    message[1] += dw;
                }
                // `m1 += w0 · (e1 + e2 + dc)`.
                if e1 {
                    message[1] += w0;
                }
                if e2 {
                    message[1] += w0;
                }
                if dc {
                    message[1] += w0;
                }
                // `m2 += w0 · e3 + dw · (e1 + e2 + dc)`.
                if e3 {
                    message[2] += w0;
                }
                if e1 {
                    message[2] += dw;
                }
                if e2 {
                    message[2] += dw;
                }
                if dc {
                    message[2] += dw;
                }
                // `m3 += dw · e3`.
                if e3 {
                    message[3] += dw;
                }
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
        if round == 0 {
            // The form tables are bits: their fold takes the constants of
            // [`fold_bits`]. Only the weight table keeps the general fold.
            fold(&mut tables[0], r);
            fold_bits(&mut tables[1], r);
            fold_bits(&mut tables[2], r);
            fold_bits(&mut tables[3], r);
        } else {
            for table in &mut tables {
                fold(table, r);
            }
        }
        messages.push(message);
    }
    let [_, a, b, c] = &tables;
    LayerSumcheck {
        messages,
        challenges,
        a: a[0],
        b: b[0],
        c: c[0],
    }
}

/// The decomposition of the final claims of one layer: one coefficient vector per
/// claim over each wire bus `1..layer` and the boundary, plus the constants.
fn decompose(net: &Netlist, layer: usize, bound_gate: &[F128]) -> (Vec<[Vec<F128>; 3]>, [F128; 3]) {
    let targets = layer; // wire buses 1..layer, then the boundary
    let mut coeffs: Vec<[Vec<F128>; 3]> = (0..targets)
        .map(|t| {
            let pad = if t + 1 < targets {
                net.layers[t].gates.len().next_power_of_two()
            } else {
                net.boundary_pad() * 32
            };
            std::array::from_fn(|_| vec![zero(); pad])
        })
        .collect();
    let mut consts = [zero(), zero(), zero()];
    for (g, gate) in net.layers[layer - 1].gates.iter().enumerate() {
        let weight = eq_at(bound_gate, g);
        let forms = [&gate.a, &gate.b, &gate.c];
        for (t, form) in forms.iter().enumerate() {
            for term in &form.terms {
                match *term {
                    Term::Boundary { word, bit } => {
                        let v = word * 32 + bit;
                        coeffs[targets - 1][t][v] += weight;
                    }
                    Term::Wire { layer: l, slot } => {
                        coeffs[l - 1][t][slot] += weight;
                    }
                }
            }
            if form.flip {
                consts[t] += weight;
            }
        }
    }
    (coeffs, consts)
}

/// The value of one absorbed wire-bus claim.
///
/// The bus entries are bits, so each weighted term is the weight itself or
/// zero: the inner sum adds the weights of the set bits, one field
/// multiplication per instance instead of one per gate.
fn wire_bus_value(
    instances: &[InstanceValues],
    bus: usize,
    weights: &[F128],
    inst_table: &[F128],
    net: &Netlist,
) -> F128 {
    let wires = net.layers[bus - 1].wires;
    let mut value = zero();
    for (i, instance) in instances.iter().enumerate() {
        let scale = inst_table[i];
        let mut inner = zero();
        let bus_bits = &instance.buses[bus - 1];
        for (g, weight) in weights.iter().enumerate() {
            if g < wires && bus_bits[g] {
                inner += *weight;
            }
        }
        value += scale * inner;
    }
    value
}

/// The value of one absorbed boundary claim.
///
/// The boundary entries are bits, so each weighted term is the weight itself or
/// zero: the inner sum adds the weights of the set bits, one field
/// multiplication per instance instead of one per word-bit.
fn boundary_claim_value(
    instances: &[InstanceValues],
    weights: &[F128],
    inst_table: &[F128],
) -> F128 {
    let mut value = zero();
    for (i, instance) in instances.iter().enumerate() {
        let scale = inst_table[i];
        let mut inner = zero();
        let bits = &instance.boundary_bits;
        for (v, weight) in weights.iter().enumerate() {
            if v < bits.len() && bits[v] {
                inner += *weight;
            }
        }
        value += scale * inner;
    }
    value
}

/// The padded boundary table of all instances.
fn boundary_q_table(instances: &[InstanceValues], boundary_pad: usize) -> Vec<F128> {
    let mut table = vec![zero(); instances.len() * boundary_pad];
    for (i, instance) in instances.iter().enumerate() {
        for (v, bit) in instance.boundary_bits.iter().enumerate() {
            table[i * boundary_pad + v] = F128::from_raw(u128::from(u8::from(*bit)));
        }
    }
    table
}

/// Prove that the committed boundary follows the SHA-256 compression.
///
/// Bind the commitment digest to the challenger before calling. The proof opens `Q`
/// at the point returned by [`verify`]; the caller authenticates the value.
///
/// # Errors
/// Returns [`ProveError`] for a batch outside the admitted range or a witness whose
/// length does not match the batch.
pub fn prove<T: Challenger>(
    challenger: &mut T,
    log_instances: usize,
    witness: &HonestWitness,
) -> Result<Proof, ProveError> {
    prove_netlist(
        challenger,
        log_instances,
        &sha256_netlist(),
        SHA256_GKR_DOMAIN,
        &witness.boundary.words,
    )
}

/// Prove, returning the phase timings of the run.
///
/// The same reduction as [`prove`], with [`Timings`] for the host-calibration
/// measurements the book's open items ask for; the instrumentation observes no
/// challenges and changes no messages.
///
/// # Errors
/// Returns the same errors as [`prove`].
pub fn prove_timed<T: Challenger>(
    challenger: &mut T,
    log_instances: usize,
    witness: &HonestWitness,
) -> Result<(Proof, Timings), ProveError> {
    prove_timed_netlist(
        challenger,
        log_instances,
        &sha256_netlist(),
        SHA256_GKR_DOMAIN,
        &witness.boundary.words,
    )
}

/// Prove that the committed rows follow the netlist's compression, for any
/// netlist family: the SHA-256 wrappers bind this crate's netlist, the BLAKE2s
/// crate binds its own through the same entry point.
///
/// Bind the commitment digest to the challenger before calling. The proof opens
/// `Q` at the point returned by [`verify_netlist`]; the caller authenticates the
/// value.
///
/// # Errors
/// Returns [`ProveError`] for a batch outside the admitted range or rows whose
/// count does not match the batch.
pub fn prove_netlist<T: Challenger>(
    challenger: &mut T,
    log_instances: usize,
    net: &Netlist,
    domain: &[u8],
    rows: &[Vec<u32>],
) -> Result<Proof, ProveError> {
    prove_impl(challenger, log_instances, net, domain, rows, None)
}

/// Prove, returning the phase timings of the run, for any netlist family.
///
/// The same reduction as [`prove_netlist`], with [`Timings`] for the
/// host-calibration measurements the book's open items ask for; the
/// instrumentation observes no challenges and changes no messages.
///
/// # Errors
/// Returns the same errors as [`prove_netlist`].
pub fn prove_timed_netlist<T: Challenger>(
    challenger: &mut T,
    log_instances: usize,
    net: &Netlist,
    domain: &[u8],
    rows: &[Vec<u32>],
) -> Result<(Proof, Timings), ProveError> {
    let mut timings = Timings::default();
    let proof = prove_impl(
        challenger,
        log_instances,
        net,
        domain,
        rows,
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
    /// The boundary sumcheck: its weight and `Q` tables and its rounds.
    pub boundary: u64,
}

/// One layer's phases, in nanoseconds.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct LayerTimings {
    /// The gamma-mixed weight table over the (instance, gate) space.
    pub weight: u64,
    /// The form-value bit tables and their lift to field elements.
    pub forms: u64,
    /// The RMFE-packed round-zero product table.
    pub products: u64,
    /// The layer's cubic sumcheck rounds.
    pub rounds: u64,
    /// The absorbed claims' values, their observations and pool updates.
    pub buses: u64,
}

fn prove_impl<T: Challenger>(
    challenger: &mut T,
    log_instances: usize,
    net: &Netlist,
    domain: &[u8],
    rows: &[Vec<u32>],
    mut timings: Option<&mut Timings>,
) -> Result<Proof, ProveError> {
    if log_instances > MAX_LOG_INSTANCES {
        return Err(ProveError::Shape);
    }
    let n = 1usize << log_instances;
    if rows.len() != n {
        return Err(ProveError::InputLength);
    }
    observe_head(challenger, domain, log_instances);
    let rho = sample_point(challenger, log_instances);
    let rho_table = eq_table(&rho);

    let depth = net.depth();
    let start = Instant::now();
    let instances = evaluate_all(net, rows);
    let evaluate_ns = start.elapsed().as_nanos() as u64;
    let checks = net.check_positions();

    let mut pools: Vec<Vec<Claim>> = vec![Vec::new(); depth + 1];
    let mut layer_proofs = Vec::new();

    for layer in (1..=depth).rev() {
        let gates = &net.layers[layer - 1].gates;
        let gate_pad = gates.len().next_power_of_two();
        let m = var_log(gates.len());
        let mut claims: Vec<Claim> = Vec::new();
        if !checks[layer - 1].is_empty() {
            let sigma = sample_point(challenger, var_log(checks[layer - 1].len()));
            let mut gate_weights = vec![zero(); gate_pad];
            for (j, g) in checks[layer - 1].iter().enumerate() {
                gate_weights[*g] = eq_at(&sigma, j);
            }
            claims.push(Claim {
                inst: rho_table.clone(),
                gate: gate_weights,
                value: zero(),
            });
        }
        claims.append(&mut pools[layer]);

        let gammas: Vec<F128> = claims.iter().map(|_| challenger.challenge()).collect();
        let weighted: Vec<(&Claim, F128)> =
            claims.iter().zip(&gammas).map(|(c, g)| (c, *g)).collect();
        let start = Instant::now();
        let w = weight_table(&weighted, gate_pad);
        let weight_ns = start.elapsed().as_nanos() as u64;
        let start = Instant::now();
        let [a_bits, b_bits, c_bits] = form_bit_tables(net, &instances, layer - 1, gate_pad);
        let forms_ns = start.elapsed().as_nanos() as u64;
        let start = Instant::now();
        let products = round_zero_products(&a_bits, &b_bits);
        let products_ns = start.elapsed().as_nanos() as u64;
        let start = Instant::now();
        let [a, b, c] = [lift(&a_bits), lift(&b_bits), lift(&c_bits)];
        let lift_ns = start.elapsed().as_nanos() as u64;

        let start = Instant::now();
        let sumcheck = layer_sumcheck(challenger, w, a, b, c, products, log_instances + m);
        let rounds_ns = start.elapsed().as_nanos() as u64;
        let bound_gate: Vec<F128> = sumcheck.challenges[..m].to_vec();
        let bound_inst: Vec<F128> = sumcheck.challenges[m..].to_vec();
        for claim in [&sumcheck.a, &sumcheck.b, &sumcheck.c] {
            challenger.observe(claim);
        }

        let start = Instant::now();
        let (coeffs, _consts) = decompose(net, layer, &bound_gate);
        let inst_table = eq_table(&bound_inst);
        let mut buses: Vec<F128> = Vec::new();
        for (t, _claim) in [&sumcheck.a, &sumcheck.b, &sumcheck.c].iter().enumerate() {
            for bus in 1..layer {
                let v = wire_bus_value(&instances, bus, &coeffs[bus - 1][t], &inst_table, net);
                challenger.observe(&v);
                buses.push(v);
                pools[bus].push(Claim {
                    inst: inst_table.clone(),
                    gate: coeffs[bus - 1][t].clone(),
                    value: v,
                });
            }
            let v = boundary_claim_value(&instances, &coeffs[layer - 1][t], &inst_table);
            challenger.observe(&v);
            buses.push(v);
            pools[0].push(Claim {
                inst: inst_table.clone(),
                gate: coeffs[layer - 1][t].clone(),
                value: v,
            });
        }
        let buses_ns = start.elapsed().as_nanos() as u64;
        layer_proofs.push(LayerProof {
            messages: sumcheck.messages,
            claims: [sumcheck.a, sumcheck.b, sumcheck.c],
            buses,
        });
        if let Some(t) = &mut timings {
            t.layers.push(LayerTimings {
                weight: weight_ns,
                forms: forms_ns + lift_ns,
                products: products_ns,
                rounds: rounds_ns,
                buses: buses_ns,
            });
        }
    }

    let boundary_pad = net.boundary_pad() * 32;
    let word_log = net.boundary_log();
    let start = Instant::now();
    let claims = std::mem::take(&mut pools[0]);
    let gammas: Vec<F128> = claims.iter().map(|_| challenger.challenge()).collect();
    let weighted: Vec<(&Claim, F128)> = claims.iter().zip(&gammas).map(|(c, g)| (c, *g)).collect();
    let w = weight_table(&weighted, boundary_pad);
    let q = boundary_q_table(&instances, boundary_pad);

    let rounds = log_instances + word_log;
    let mut messages = Vec::new();
    let mut challenges = Vec::new();
    let mut tables = [w, q];
    for round in 0..rounds {
        let [w, q] = &tables;
        let half = w.len() / 2;
        let mut message = [zero(), zero(), zero()];
        for k in 0..half {
            let (w0, w1) = (w[2 * k], w[2 * k + 1]);
            let (q0, q1) = (q[2 * k], q[2 * k + 1]);
            let (dw, dq) = (w1 + w0, q1 + q0);
            if round == 0 {
                // The boundary is bits: every weighted term is the weight
                // itself or zero — the quadratic's `dw · dq` included, its
                // `dq` a bit — so round zero's message carries all of them
                // without a field multiplication.
                if q0 != zero() {
                    message[0] += w0;
                    message[1] += dw;
                }
                if dq != zero() {
                    message[1] += w0;
                    message[2] += dw;
                }
            } else {
                message[0] += w0 * q0;
                message[1] += w0 * dq + dw * q0;
                message[2] += dw * dq;
            }
        }
        for v in &message {
            challenger.observe(v);
        }
        let r = challenger.challenge();
        challenges.push(r);
        if round == 0 {
            // The Q table is bits: its fold takes the constants of
            // [`fold_bits`]. Only the weight table keeps the general fold.
            fold(&mut tables[0], r);
            fold_bits(&mut tables[1], r);
        } else {
            for table in &mut tables {
                fold(table, r);
            }
        }
        messages.push(message);
    }
    let [_, q] = &tables;
    let opening_value = q[0];
    challenger.observe(&opening_value);
    let boundary_ns = start.elapsed().as_nanos() as u64;
    if let Some(t) = &mut timings {
        t.evaluate = evaluate_ns;
        t.boundary = boundary_ns;
    }

    Ok(Proof {
        layers: layer_proofs,
        boundary: BoundaryProof {
            messages,
            value: opening_value,
        },
    })
}

/// Verify a reduction proof and return the opening on `Q`.
///
/// Bind the same commitment digest to the challenger before calling. Authenticate
/// the returned [`Opening`] against the committed table before accepting.
///
/// # Errors
/// Returns [`VerifierError`] for a malformed proof, a sumcheck that does not
/// balance, or a claim inconsistent with the netlist.
pub fn verify<T: Challenger>(
    log_instances: usize,
    proof: &Proof,
    challenger: &mut T,
) -> Result<Opening, VerifierError> {
    verify_netlist(
        log_instances,
        &sha256_netlist(),
        SHA256_GKR_DOMAIN,
        proof,
        challenger,
    )
}

/// The SHA-256 carry-hint family's transcript domain label, distinct from the
/// record-minimal family's.
pub const SHA256_GKR_HINT_DOMAIN: &[u8] = b"binary-jolt-sha256-gkr-hints-v1";

/// Prove that the committed boundary follows the SHA-256 compression, on the
/// depth-1 carry-hint netlist.
///
/// Bind the commitment digest to the challenger before calling. The rows are
/// the 752-word carry-hint rows of
/// [`generate_honest_carry_hint`](crate::generate_honest_carry_hint).
///
/// # Errors
/// Returns [`ProveError`] for a batch outside the admitted range or a witness whose
/// length does not match the batch.
pub fn prove_carry_hint<T: Challenger>(
    challenger: &mut T,
    log_instances: usize,
    witness: &HonestWitness,
) -> Result<Proof, ProveError> {
    prove_netlist(
        challenger,
        log_instances,
        &crate::sha256::netlist_carry_hint(),
        SHA256_GKR_HINT_DOMAIN,
        &witness.boundary.words,
    )
}

/// Prove on the carry-hint netlist, returning the phase timings of the run.
///
/// The same reduction as [`prove_carry_hint`], with [`Timings`] for the
/// host-calibration measurements.
///
/// # Errors
/// Returns the same errors as [`prove_carry_hint`].
pub fn prove_timed_carry_hint<T: Challenger>(
    challenger: &mut T,
    log_instances: usize,
    witness: &HonestWitness,
) -> Result<(Proof, Timings), ProveError> {
    prove_timed_netlist(
        challenger,
        log_instances,
        &crate::sha256::netlist_carry_hint(),
        SHA256_GKR_HINT_DOMAIN,
        &witness.boundary.words,
    )
}

/// Verify a carry-hint reduction proof and return the opening on `Q`.
///
/// Bind the same commitment digest to the challenger before calling. Authenticate
/// the returned [`Opening`] against the committed table before accepting.
///
/// # Errors
/// Returns [`VerifierError`] for a malformed proof, a sumcheck that does not
/// balance, or a claim inconsistent with the netlist.
pub fn verify_carry_hint<T: Challenger>(
    log_instances: usize,
    proof: &Proof,
    challenger: &mut T,
) -> Result<Opening, VerifierError> {
    verify_netlist(
        log_instances,
        &crate::sha256::netlist_carry_hint(),
        SHA256_GKR_HINT_DOMAIN,
        proof,
        challenger,
    )
}

/// Verify a reduction proof of any netlist family and return the opening on `Q`:
/// the SHA-256 wrapper binds this crate's netlist, the BLAKE2s crate its own.
///
/// Bind the same commitment digest to the challenger before calling. Authenticate
/// the returned [`Opening`] against the committed table before accepting.
///
/// # Errors
/// Returns [`VerifierError`] for a malformed proof, a sumcheck that does not
/// balance, or a claim inconsistent with the netlist.
pub fn verify_netlist<T: Challenger>(
    log_instances: usize,
    net: &Netlist,
    domain: &[u8],
    proof: &Proof,
    challenger: &mut T,
) -> Result<Opening, VerifierError> {
    if log_instances > MAX_LOG_INSTANCES {
        return Err(VerifierError::Shape);
    }
    let depth = net.depth();
    if proof.layers.len() != depth {
        return Err(VerifierError::MessageCount);
    }
    observe_head(challenger, domain, log_instances);
    let rho = sample_point(challenger, log_instances);
    let rho_table = eq_table(&rho);
    let checks = net.check_positions();

    let mut pools: Vec<Vec<Claim>> = vec![Vec::new(); depth + 1];
    for (top, layer_proof) in proof.layers.iter().enumerate() {
        let layer = depth - top;
        let gates = &net.layers[layer - 1].gates;
        let gate_pad = gates.len().next_power_of_two();
        let m = var_log(gates.len());
        let rounds = log_instances + m;
        if layer_proof.messages.len() != rounds {
            return Err(VerifierError::MessageCount);
        }
        let mut claims: Vec<Claim> = Vec::new();
        if !checks[layer - 1].is_empty() {
            let sigma = sample_point(challenger, var_log(checks[layer - 1].len()));
            let mut gate_weights = vec![zero(); gate_pad];
            for (j, g) in checks[layer - 1].iter().enumerate() {
                gate_weights[*g] = eq_at(&sigma, j);
            }
            claims.push(Claim {
                inst: rho_table.clone(),
                gate: gate_weights,
                value: zero(),
            });
        }
        claims.append(&mut pools[layer]);
        let gammas: Vec<F128> = claims.iter().map(|_| challenger.challenge()).collect();
        let mut value: F128 = claims
            .iter()
            .zip(&gammas)
            .fold(zero(), |acc, (claim, g)| acc + *g * claim.value);

        let mut gate_vectors: Vec<Vec<F128>> = claims.iter().map(|c| c.gate.clone()).collect();
        let mut inst_vectors: Vec<Vec<F128>> = claims.iter().map(|c| c.inst.clone()).collect();

        let mut bound_gate = Vec::with_capacity(m);
        let mut bound_inst = Vec::with_capacity(log_instances);
        for message in &layer_proof.messages {
            for c in message {
                challenger.observe(c);
            }
            if value != message[1] + message[2] + message[3] {
                return Err(VerifierError::RoundMismatch);
            }
            let r = challenger.challenge();
            let gate_round = bound_gate.len() < m;
            if gate_round {
                bound_gate.push(r);
            } else {
                bound_inst.push(r);
            }
            let r2 = r * r;
            value = message[0] + message[1] * r + message[2] * r2 + message[3] * r2 * r;
            if gate_round {
                for vector in &mut gate_vectors {
                    fold(vector, r);
                }
            } else {
                for vector in &mut inst_vectors {
                    fold(vector, r);
                }
            }
        }
        for claim in &layer_proof.claims {
            challenger.observe(claim);
        }
        let w_val: F128 = gammas
            .iter()
            .zip(gate_vectors.iter().zip(inst_vectors.iter()))
            .fold(zero(), |acc, (g, (gv, iv))| acc + *g * gv[0] * iv[0]);
        if value != w_val * (layer_proof.claims[0] * layer_proof.claims[1] + layer_proof.claims[2])
        {
            return Err(VerifierError::ClaimMismatch);
        }

        let (coeffs, consts) = decompose(net, layer, &bound_gate);
        if layer_proof.buses.len() != 3 * layer {
            return Err(VerifierError::MessageCount);
        }
        let mut bus_values = layer_proof.buses.iter();
        let inst_table = eq_table(&bound_inst);
        for (t, claim_value) in layer_proof.claims.iter().enumerate() {
            let mut decomposed = zero();
            for bus in 1..layer {
                let v = bus_values
                    .next()
                    .copied()
                    .ok_or(VerifierError::MessageCount)?;
                challenger.observe(&v);
                decomposed += v;
                pools[bus].push(Claim {
                    inst: inst_table.clone(),
                    gate: coeffs[bus - 1][t].clone(),
                    value: v,
                });
            }
            let v = bus_values
                .next()
                .copied()
                .ok_or(VerifierError::MessageCount)?;
            challenger.observe(&v);
            decomposed += v;
            pools[0].push(Claim {
                inst: inst_table.clone(),
                gate: coeffs[layer - 1][t].clone(),
                value: v,
            });
            if *claim_value != decomposed + consts[t] {
                return Err(VerifierError::ClaimMismatch);
            }
        }
    }

    let claims = std::mem::take(&mut pools[0]);
    let gammas: Vec<F128> = claims.iter().map(|_| challenger.challenge()).collect();
    let mut value: F128 = claims
        .iter()
        .zip(&gammas)
        .fold(zero(), |acc, (claim, g)| acc + *g * claim.value);
    let word_log = net.boundary_log();
    let rounds = log_instances + word_log;
    if proof.boundary.messages.len() != rounds {
        return Err(VerifierError::MessageCount);
    }
    let mut gate_vectors: Vec<Vec<F128>> = claims.iter().map(|c| c.gate.clone()).collect();
    let mut inst_vectors: Vec<Vec<F128>> = claims.iter().map(|c| c.inst.clone()).collect();
    let mut challenges = Vec::new();
    for (round, message) in proof.boundary.messages.iter().enumerate() {
        for d in message {
            challenger.observe(d);
        }
        if value != message[1] + message[2] {
            return Err(VerifierError::RoundMismatch);
        }
        let r = challenger.challenge();
        challenges.push(r);
        value = message[0] + message[1] * r + message[2] * r * r;
        if round < word_log {
            for vector in &mut gate_vectors {
                fold(vector, r);
            }
        } else {
            for vector in &mut inst_vectors {
                fold(vector, r);
            }
        }
    }
    challenger.observe(&proof.boundary.value);
    let w_val: F128 = gammas
        .iter()
        .zip(gate_vectors.iter().zip(inst_vectors.iter()))
        .fold(zero(), |acc, (g, (gv, iv))| acc + *g * gv[0] * iv[0]);
    if value != w_val * proof.boundary.value {
        return Err(VerifierError::ClaimMismatch);
    }
    let mut point: Vec<F128> = challenges[word_log..].to_vec();
    point.extend_from_slice(&challenges[..word_log]);
    Ok(Opening {
        point,
        value: proof.boundary.value,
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
