//! The layered GKR reduction of the SHA-256 compression netlist, packed at the
//! protocol level.
//!
//! One batch of `2^n` compressions, `n >= 4`, shares one boundary table
//! `Q(instance, word, bit)`, zero-padded to 256 words per instance. The instance
//! dimension rides the reverse multiplication-friendly embedding: a batch splits
//! into packs of sixteen instances, the low four instance coordinates never become
//! sumcheck challenges, and every claim weighs a pack's instances by `mu` — the
//! unit-vector embeddings evaluated at a product point, as the Keccak GKR's claims
//! do.
//!
//! Per layer, top down, the claims arriving on the layer's wires — one family per
//! distinct instance weighting — split into groups. Each group opens with its
//! **product polynomial**: the weighted sum of the packs' unprojected gate
//! polynomials, forty-seven coefficients, each pack's polynomial the product of the
//! two input embeddings plus the linear part riding the all-ones embedding, two
//! field multiplications per sixteen cells. The verifier checks the group's claim
//! against the polynomial's mu-projection, and after every group's polynomial is
//! fixed, one product point `s` is sampled for the whole layer: the fresh instance
//! weights `mu' = instance_weights(s)` and their sum `kappa` carry the layer's
//! tables.
//!
//! Each group then runs one cubic sumcheck over the (gate, pack) indices — the gate
//! variables first, then the pack variables — with the summand
//! `w * (a * b + kappa * c)` on the pack-level tables the subset sums of `mu'`
//! build from the pack's bits. The final claims `a(tau)`, `b(tau)` and `c(tau)`
//! decompose, through the netlist's affine coefficients, into claims on the
//! shallower wire buses and the boundary, all carrying the fresh `mu'`, so the
//! packing propagates down the layers. A layer's own claims, arriving from the
//! layers above with their weightings, keep one family each, so a layer's families
//! number its sources.
//!
//! After the bottom layer, the boundary claims — one family per layer's `mu'` —
//! each collapse through one quadratic sumcheck over the (word-bit, pack) indices
//! to a pack-level claim. That claim is the eq-weighted sum of the per-instance
//! boundary values at the bound point, so a four-round sumcheck over the pack's
//! sixteen instances, against the public `mu'` table, resolves it into a single
//! point opening on `Q`, one opening per family, which [`verify`] returns for the
//! caller to authenticate against its commitment.
//!
//! The field-multiplication counts follow the packing: the products cost two per
//! pack of sixteen cells, the sumchecks fold tables sixteen cells wide, and the
//! weights enter the product polynomial's coefficients by addition — see
//! `examples/throughput.rs` and `docs/reports/sha256-netlist-throughput.md` for the
//! measurements.

use crate::error::{ProveError, VerifierError};
use crate::netlist::{Netlist, Term};
use crate::packed::{
    gate_product, instance_weights, kappa, project_mu, weight_tables, weighted, PACK, PROD_BITS,
};
use crate::sha256::netlist as sha256_netlist;
use crate::{Boundary, HonestWitness, F128, MAX_LOG_INSTANCES};

/// The transcript domain label.
pub const SHA256_GKR_DOMAIN: &[u8] = b"binary-jolt-sha256-gkr-v2";

/// The smallest batch the packing admits: one full pack of sixteen instances.
pub const MIN_LOG_INSTANCES: usize = 4;

/// The word-bit coordinates of the boundary table `Q`, the thirteen of
/// `word * 32 + bit` over the zero-padded 256 words.
const WORD_BIT_VARS: usize = 13;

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
///
/// The point's coordinates are least significant first: the four inner instance
/// coordinates, the pack coordinates, then the thirteen coordinates of
/// `word * 32 + bit`. One opening per boundary family, five at the fixed depth.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Opening {
    /// The opening point.
    pub point: Vec<F128>,
    /// The claimed multilinear evaluation.
    pub value: F128,
}

/// One family's messages: the product polynomial, the sumcheck and its terminals.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GroupProof {
    /// The product polynomial's coefficients, constant term first.
    pub product: [F128; PROD_BITS],
    /// One cubic message per round, as coefficients `[c0, c1, c2, c3]`: the gate
    /// rounds first, then the pack rounds.
    pub messages: Vec<[F128; 4]>,
    /// The final claims `a`, `b` and `c` at the bound point.
    pub claims: [F128; 3],
    /// The decomposed claim values: three per target, the wire buses `1..layer`
    /// then the boundary.
    pub buses: Vec<F128>,
}

/// One layer's families, one per distinct incoming instance weighting.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LayerProof {
    /// The families, deepest source layer first; the first carries the layer's
    /// check claim.
    pub groups: Vec<GroupProof>,
}

/// One boundary family's messages.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BoundaryProof {
    /// One quadratic message per round: the thirteen word-bit rounds, then the pack
    /// rounds.
    pub messages: Vec<[F128; 3]>,
    /// The claimed pack-level value at the bound (word-bit, pack) point.
    pub pack_claim: F128,
    /// The pack expansion's four quadratic messages over the pack's sixteen
    /// instances.
    pub expansion: [[F128; 3]; 4],
    /// The claimed evaluation of `Q` at the opening point.
    pub value: F128,
}

/// A complete reduction proof.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Proof {
    /// The layers' families, top layer first.
    pub layers: Vec<LayerProof>,
    /// The boundary families, source layer five down to one.
    pub boundaries: Vec<BoundaryProof>,
}

/// A claim on one table: `sum over packs, gates of pack[p] * gate[g] * table[p, g]`.
///
/// The instance weighting is the family's `mu`, shared by every claim of the family
/// the claim travels with.
#[derive(Clone, Debug)]
struct Claim {
    pack: Vec<F128>,
    gate: Vec<F128>,
    value: F128,
}

/// A family of claims sharing one instance weighting.
#[derive(Clone)]
struct Family {
    mu: [F128; PACK],
    claims: Vec<Claim>,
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

/// Bind a table's leading (least significant) variable to `r`: the multilinear
/// extension becomes `(1 + r)` times the even entries plus `r` times the odd.
fn fold(table: &[F128], r: F128) -> Vec<F128> {
    table
        .as_chunks::<2>()
        .0
        .iter()
        .map(|pair| pair[0] + r * (pair[0] + pair[1]))
        .collect()
}

/// The equality table of the four inner instance coordinates, as the sixteen
/// weights of one pack.
fn inner_weights(point: &[F128]) -> [F128; PACK] {
    let mut table = [one(); PACK];
    for (j, weight) in table.iter_mut().enumerate() {
        *weight = (0..4).fold(one(), |value, t| {
            let r = point[t];
            if (j >> t) & 1 == 1 {
                value * r
            } else {
                value * (one() + r)
            }
        });
    }
    table
}

/// The number of sumcheck variables of a gate count.
fn var_log(count: usize) -> usize {
    count.next_power_of_two().ilog2() as usize
}

/// The shared protocol head: both sides observe the domain and the batch dimension.
fn observe_head<T: Challenger>(challenger: &mut T, log_instances: usize) {
    challenger.observe_bytes(SHA256_GKR_DOMAIN);
    challenger.observe(&F128::from_raw(u128::try_from(log_instances).unwrap_or(0)));
}

/// Sample a point of `vars` coordinates.
fn sample_point<T: Challenger>(challenger: &mut T, vars: usize) -> Vec<F128> {
    (0..vars).map(|_| challenger.challenge()).collect()
}

/// The layer's check claim, if the layer has check gates, with the freshly sampled
/// sigma weighing them.
fn check_claim<T: Challenger>(
    challenger: &mut T,
    layer: usize,
    checks: &[Vec<usize>],
    gate_pad: usize,
    pack_table: &[F128],
) -> Option<Claim> {
    let positions = &checks[layer - 1];
    if positions.is_empty() {
        return None;
    }
    let sigma = sample_point(challenger, var_log(positions.len()));
    let mut gate_weights = vec![zero(); gate_pad];
    for (j, g) in positions.iter().enumerate() {
        gate_weights[*g] = eq_at(&sigma, j);
    }
    Some(Claim {
        pack: pack_table.to_vec(),
        gate: gate_weights,
        value: zero(),
    })
}

/// Evaluate a polynomial's coefficients at a point, constant term first.
fn poly_eval(coefficients: &[F128], s: F128) -> F128 {
    coefficients
        .iter()
        .rev()
        .fold(zero(), |acc, &c| acc * s + c)
}

/// The value a set of claims takes under its gammas.
fn mixed_value(claims: &[&Claim], gammas: &[F128]) -> F128 {
    claims
        .iter()
        .zip(gammas)
        .fold(zero(), |acc, (claim, gamma)| acc + *gamma * claim.value)
}

/// The families a layer processes: the claims accumulated on its bus, one family
/// per source layer, with the layer's check claim joining the first.
fn incoming_families<T: Challenger>(
    challenger: &mut T,
    layer: usize,
    checks: &[Vec<usize>],
    gate_pad: usize,
    pack_table: &[F128],
    pools: &mut [Vec<Family>],
    mu_0: &[F128; PACK],
) -> Vec<Family> {
    let mut families = std::mem::take(&mut pools[layer]);
    let check = check_claim(challenger, layer, checks, gate_pad, pack_table);
    if families.is_empty() {
        families.push(Family {
            mu: *mu_0,
            claims: Vec::new(),
        });
    }
    if let Some(claim) = check {
        families[0].claims.push(claim);
    }
    families
}

/// The batch in the packed view: boundary words, transposed boundary bits, the
/// transposed wire buses and the pack-word form values of every layer.
///
/// The wire buses live transposed: `bus_words[layer - 1][slot][pack]` holds the
/// sixteen instances of a pack as one bit field, so a form's wire terms read one
/// word per term, and the gate evaluation itself runs bitwise over the packs: the
/// wire outputs are `(a & b) ^ c` on pack words.
struct Witness {
    /// The batch's boundary words, `words[instance]` its 208 words.
    words: Vec<[u32; crate::sha256::BOUNDARY_WORDS]>,
    /// The transposed boundary bits: `bit_masks[coordinate * packs + pack]` is the
    /// pack's sixteen bits at that word-bit coordinate, zero in the padding.
    bit_masks: Vec<u16>,
    /// The transposed wire buses, one vector of pack words per (layer, slot).
    bus_words: Vec<Vec<Vec<u16>>>,
    /// The pack-word form values of each layer's gates, one `FormWords` per layer.
    forms: Vec<FormWords>,
}

/// Evaluate the netlist for the whole batch in the packed view: the boundary bits
/// transpose once, every layer's gate forms evaluate pack-wise — boundary terms
/// reading the transposed bits and wire terms the transposed buses — and the wire
/// outputs are bitwise on pack words.
fn evaluate_witness(net: &Netlist, boundary: &Boundary, packs: usize) -> Witness {
    let words = boundary.words.clone();
    let mut bit_masks = vec![0u16; 256 * 32 * packs];
    for (index, row) in boundary.words.iter().enumerate() {
        let pack = index / PACK;
        let inner = index % PACK;
        for (word, value) in row.iter().enumerate() {
            for bit in 0..32 {
                if (value >> bit) & 1 == 1 {
                    bit_masks[(word * 32 + bit) * packs + pack] |= 1 << inner;
                }
            }
        }
    }
    let mut bus_words: Vec<Vec<Vec<u16>>> = net
        .layers
        .iter()
        .map(|layer| {
            (0..layer.wires)
                .map(|_| vec![0u16; packs])
                .collect::<Vec<_>>()
        })
        .collect();
    let mut forms = Vec::with_capacity(net.layers.len());
    for (index, layer) in net.layers.iter().enumerate() {
        let gate_pad = layer.gates.len().next_power_of_two();
        let mut a = vec![0u16; packs * gate_pad];
        let mut b = vec![0u16; packs * gate_pad];
        let mut c = vec![0u16; packs * gate_pad];
        let targets = [&mut a, &mut b, &mut c];
        for (g, gate) in layer.gates.iter().enumerate() {
            for (t, form) in [&gate.a, &gate.b, &gate.c].iter().enumerate() {
                let flip = if form.flip { u16::MAX } else { 0 };
                for p in 0..packs {
                    let mut value = flip;
                    for term in &form.terms {
                        let mask = match *term {
                            Term::Boundary { word, bit } => {
                                bit_masks[(word * 32 + bit) * packs + p]
                            }
                            Term::Wire { layer: l, slot } => bus_words[l - 1][slot][p],
                        };
                        value ^= mask;
                    }
                    targets[t][p * gate_pad + g] = value;
                }
            }
        }
        // The wire outputs, bitwise on the pack words.
        for (g, gate) in layer.gates.iter().enumerate() {
            let slot = match gate.out {
                Some(slot) => slot,
                None => continue,
            };
            for p in 0..packs {
                bus_words[index][slot][p] =
                    (a[p * gate_pad + g] & b[p * gate_pad + g]) ^ c[p * gate_pad + g];
            }
        }
        forms.push(FormWords { a, b, c });
    }
    Witness {
        words,
        bit_masks,
        bus_words,
        forms,
    }
}

/// The form-value words of one layer: the sixteen instances of each pack as one bit
/// field, per gate and per form `a`, `b`, `c`, zero-padded to the gate dimension.
struct FormWords {
    a: Vec<u16>,
    b: Vec<u16>,
    c: Vec<u16>,
}

impl FormWords {
    /// The layer's unprojected gate polynomials, one per (pack, gate) cell of the
    /// padded gate space.
    fn gate_polynomials(&self) -> Vec<u64> {
        let mut polys = vec![0u64; self.a.len()];
        for ((poly, &a), (&b, &c)) in polys
            .iter_mut()
            .zip(&self.a)
            .zip(self.b.iter().zip(&self.c))
        {
            *poly = gate_product(a, b, c).to_raw() as u64;
        }
        polys
    }
}

/// The mu-weighted pack table of one form's words: `sum_i mu[i] * word bit i` per
/// entry.
fn pack_table(words: &[u16], tables: &[[F128; 256]; 2]) -> Vec<F128> {
    words.iter().map(|&word| weighted(word, tables)).collect()
}

/// The bit field of a pack's sixteen boundary bits at one word-bit coordinate,
/// zero in the padded words.
fn boundary_bit_word(witness: &Witness, pack: usize, packs: usize, word: usize, bit: usize) -> u16 {
    if word >= crate::sha256::BOUNDARY_WORDS {
        return 0;
    }
    witness.bit_masks[(word * 32 + bit) * packs + pack]
}

/// The weight table of a family's claims over the (pack, gate) space.
fn weight_table(claims: &[(&Claim, F128)], packs: usize, gate_pad: usize) -> Vec<F128> {
    let mut table = vec![zero(); packs * gate_pad];
    for (claim, gamma) in claims {
        for (p, pack_w) in claim.pack.iter().enumerate() {
            let scale = *gamma * *pack_w;
            if scale == zero() {
                continue;
            }
            for (g, gate_w) in claim.gate.iter().enumerate() {
                table[p * gate_pad + g] += scale * *gate_w;
            }
        }
    }
    table
}

/// One cubic sumcheck over the (gate, pack) space of a family's tables; the gate
/// variables bind first, and the summand is `w * (a * b + kappa * c)`.
struct PackedSumcheck {
    messages: Vec<[F128; 4]>,
    challenges: Vec<F128>,
    a: F128,
    b: F128,
    c: F128,
}

fn packed_sumcheck<T: Challenger>(
    challenger: &mut T,
    w: Vec<F128>,
    a: Vec<F128>,
    b: Vec<F128>,
    c: Vec<F128>,
    kappa: F128,
    rounds: usize,
) -> PackedSumcheck {
    let mut messages = Vec::new();
    let mut challenges = Vec::new();
    let mut tables: [Vec<F128>; 4] = [w, a, b, c];
    for _ in 0..rounds {
        let [w, a, b, c] = &tables;
        let half = w.len() / 2;
        let mut message = [zero(), zero(), zero(), zero()];
        for k in 0..half {
            let (w0, w1) = (w[2 * k], w[2 * k + 1]);
            let (a0, a1) = (a[2 * k], a[2 * k + 1]);
            let (b0, b1) = (b[2 * k], b[2 * k + 1]);
            let (c0, c1) = (c[2 * k], c[2 * k + 1]);
            let (dw, da, db, dc) = (w1 + w0, a1 + a0, b1 + b0, c1 + c0);
            // f(x) = (w0 + x dw) ((a0 + x da)(b0 + x db) + kappa (c0 + x dc)).
            let base = a0 * b0 + kappa * c0;
            let cross = a0 * db + da * b0 + kappa * dc;
            let dadb = da * db;
            message[0] += w0 * base;
            message[1] += w0 * cross + dw * base;
            message[2] += w0 * dadb + dw * cross;
            message[3] += dw * dadb;
        }
        for value in &message {
            challenger.observe(value);
        }
        let r = challenger.challenge();
        challenges.push(r);
        for table in &mut tables {
            *table = fold(table, r);
        }
        messages.push(message);
    }
    let [_, a, b, c] = &tables;
    PackedSumcheck {
        messages,
        challenges,
        a: a[0],
        b: b[0],
        c: c[0],
    }
}

/// The decomposition of a family's final claims: one coefficient vector per claim
/// over each wire bus `1..layer` and the boundary, plus the constants the forms'
/// flips contribute, which the terminals check scaled by `kappa`.
fn decompose(net: &Netlist, layer: usize, bound_gate: &[F128]) -> (Vec<[Vec<F128>; 3]>, [F128; 3]) {
    let targets = layer; // wire buses 1..layer, then the boundary
    let mut coeffs: Vec<[Vec<F128>; 3]> = (0..targets)
        .map(|t| {
            let pad = if t + 1 < targets {
                net.layers[t].gates.len().next_power_of_two()
            } else {
                256 * 32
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

/// The pack-level boundary table of a family: `Q_mu(p, v) = sum_i mu[i] Q(p, v, i)`.
fn boundary_pack_table(witness: &Witness, tables: &[[F128; 256]; 2], packs: usize) -> Vec<F128> {
    let mut table = vec![zero(); packs * 256 * 32];
    for p in 0..packs {
        for word in 0..256 {
            for bit in 0..32 {
                table[p * 256 * 32 + word * 32 + bit] =
                    weighted(boundary_bit_word(witness, p, packs, word, bit), tables);
            }
        }
    }
    table
}

/// The per-instance boundary values of a family at the bound (word-bit, pack)
/// point: `v_i = sum_p eq(pack point)[p] * Q(p, word-bit point, i)`, whose dot with
/// the family's `mu` is the pack-level claim.
fn per_instance_values(witness: &Witness, bound_word: &[F128], bound_pack: &[F128]) -> Vec<F128> {
    let eq_pack = eq_table(bound_pack);
    let eq_word = eq_table(bound_word);
    let mut values = vec![zero(); PACK];
    for (pack_w, words) in eq_pack.iter().zip(witness.words.as_chunks::<PACK>().0) {
        if *pack_w == zero() {
            continue;
        }
        for (i, value) in values.iter_mut().enumerate() {
            let mut inner = zero();
            for (v, word_w) in eq_word.iter().enumerate() {
                if *word_w == zero() {
                    continue;
                }
                let word = v / 32;
                if (0..crate::sha256::BOUNDARY_WORDS).contains(&word)
                    && (words[i][word] >> (v % 32)) & 1 == 1
                {
                    inner += *word_w;
                }
            }
            *value += *pack_w * inner;
        }
    }
    values
}

/// Prove that the committed boundary follows the SHA-256 compression.
///
/// Bind the commitment digest to the challenger before calling. The proof opens `Q`
/// at the points returned by [`verify`], one per boundary family; the caller
/// authenticates each value.
///
/// # Errors
/// Returns [`ProveError`] for a batch outside the admitted range or a witness whose
/// length does not match the batch.
#[expect(
    clippy::needless_range_loop,
    reason = "the target index reads the same position across the buses and the boundary"
)]
pub fn prove<T: Challenger>(
    challenger: &mut T,
    log_instances: usize,
    witness: &HonestWitness,
) -> Result<Proof, ProveError> {
    if !(MIN_LOG_INSTANCES..=MAX_LOG_INSTANCES).contains(&log_instances) {
        return Err(ProveError::Shape);
    }
    let n = 1usize << log_instances;
    if witness.boundary.words.len() != n {
        return Err(ProveError::InputLength);
    }
    let packs = n / PACK;
    let log_packs = log_instances - 4;

    observe_head(challenger, log_instances);
    let rho = sample_point(challenger, log_instances);
    let pack_weights = eq_table(&rho[4..]);
    let mu_0 = inner_weights(&rho[..4]);

    let net = sha256_netlist();
    let depth = net.depth();
    let witness = evaluate_witness(&net, &witness.boundary, packs);
    let checks = net.check_positions();

    // The claim families per bus: one per layer above the bus, its fresh weighting.
    let mut pools: Vec<Vec<Family>> = vec![Vec::new(); depth + 1];
    // The boundary claims, one family per layer's fresh weighting.
    let mut boundary_pools: Vec<Vec<Claim>> = vec![Vec::new(); depth];
    // Each layer's fresh weighting, for its boundary family.
    let mut layer_mu: Vec<[F128; PACK]> = vec![mu_0; depth + 1];
    let mut layer_proofs = Vec::new();

    for layer in (1..=depth).rev() {
        let gates = &net.layers[layer - 1].gates;
        let gate_pad = gates.len().next_power_of_two();
        let m = var_log(gates.len());

        let families = incoming_families(
            challenger,
            layer,
            &checks,
            gate_pad,
            &pack_weights,
            &mut pools,
            &mu_0,
        );

        let forms = &witness.forms[layer - 1];
        let polys = forms.gate_polynomials();

        // Every family's product polynomial, then one product point for the layer.
        let mut group_proofs = Vec::new();
        let mut group_weights = Vec::new();
        for family in &families {
            let gammas: Vec<F128> = family
                .claims
                .iter()
                .map(|_| challenger.challenge())
                .collect();
            let weighted_claims: Vec<(&Claim, F128)> = family
                .claims
                .iter()
                .zip(&gammas)
                .map(|(claim, gamma)| (claim, *gamma))
                .collect();
            let w = weight_table(&weighted_claims, packs, gate_pad);

            // The product polynomial: each set bit of a pack's gate polynomial
            // accumulates the cell's weight, additions only.
            let mut product = [zero(); PROD_BITS];
            for p in 0..packs {
                for g in 0..gates.len() {
                    let weight = w[p * gate_pad + g];
                    if weight == zero() {
                        continue;
                    }
                    let mut bits = polys[p * gate_pad + g];
                    while bits != 0 {
                        product[bits.trailing_zeros() as usize] += weight;
                        bits &= bits - 1;
                    }
                }
            }
            for value in &product {
                challenger.observe(value);
            }
            group_proofs.push(GroupProof {
                product,
                messages: Vec::new(),
                claims: [zero(), zero(), zero()],
                buses: Vec::new(),
            });
            group_weights.push(w);
        }

        let s = challenger.challenge();
        let mu = instance_weights(s);
        let layer_kappa = kappa(&mu);
        let tables = weight_tables(&mu);
        layer_mu[layer - 1] = mu;

        let a = pack_table(&forms.a, &tables);
        let b = pack_table(&forms.b, &tables);
        let c = pack_table(&forms.c, &tables);
        let rounds = m + log_packs;

        for (i, _family) in families.iter().enumerate() {
            let sumcheck = packed_sumcheck(
                challenger,
                group_weights.remove(0),
                a.clone(),
                b.clone(),
                c.clone(),
                layer_kappa,
                rounds,
            );
            let bound_gate: Vec<F128> = sumcheck.challenges[..m].to_vec();
            let bound_pack: Vec<F128> = sumcheck.challenges[m..].to_vec();
            for claim in [&sumcheck.a, &sumcheck.b, &sumcheck.c] {
                challenger.observe(claim);
            }

            let (coeffs, _consts) = decompose(&net, layer, &bound_gate);
            let pack_eq = eq_table(&bound_pack);
            let mut buses = Vec::new();
            let mut bus_claims: Vec<Vec<Claim>> = (0..layer).map(|_| Vec::new()).collect();
            let mut boundary_claims = Vec::new();
            for t in 0..3 {
                for bus in 1..layer {
                    let mut value = zero();
                    let bus_wires = net.layers[bus - 1].wires;
                    for (g, coefficient) in coeffs[bus - 1][t].iter().enumerate() {
                        if *coefficient == zero() || g >= bus_wires {
                            continue;
                        }
                        // The pack sum first: one mu-weighted bus value per slot,
                        // then the coefficient weighs it.
                        let packed: F128 = pack_eq[..packs]
                            .iter()
                            .zip(&witness.bus_words[bus - 1][g])
                            .map(|(pack_w, &word)| *pack_w * weighted(word, &tables))
                            .fold(zero(), |acc, term| acc + term);
                        value += *coefficient * packed;
                    }
                    challenger.observe(&value);
                    buses.push(value);
                    bus_claims[bus - 1].push(Claim {
                        pack: pack_eq.clone(),
                        gate: coeffs[bus - 1][t].clone(),
                        value,
                    });
                }
                let mut value = zero();
                for (v, coefficient) in coeffs[layer - 1][t].iter().enumerate() {
                    if *coefficient == zero() {
                        continue;
                    }
                    // The pack sum first, the coefficient after, as the bus values.
                    let packed: F128 = (0..packs)
                        .map(|p| {
                            pack_eq[p]
                                * weighted(
                                    boundary_bit_word(&witness, p, packs, v / 32, v % 32),
                                    &tables,
                                )
                        })
                        .fold(zero(), |acc, term| acc + term);
                    value += *coefficient * packed;
                }
                challenger.observe(&value);
                buses.push(value);
                boundary_claims.push(Claim {
                    pack: pack_eq.clone(),
                    gate: coeffs[layer - 1][t].clone(),
                    value,
                });
            }
            for bus in 1..layer {
                pools[bus].push(Family {
                    mu,
                    claims: bus_claims[bus - 1].clone(),
                });
            }
            boundary_pools[layer - 1].extend(boundary_claims);
            group_proofs[i].messages = sumcheck.messages;
            group_proofs[i].claims = [sumcheck.a, sumcheck.b, sumcheck.c];
            group_proofs[i].buses = buses;
        }

        layer_proofs.push(LayerProof {
            groups: group_proofs,
        });
    }

    // The boundary families, source layer five down to one.
    let mut boundary_proofs = Vec::new();
    for layer in (1..=depth).rev() {
        let claims = std::mem::take(&mut boundary_pools[layer - 1]);
        let mu = layer_mu[layer - 1];
        let tables = weight_tables(&mu);
        let gammas: Vec<F128> = claims.iter().map(|_| challenger.challenge()).collect();
        let weighted_claims: Vec<(&Claim, F128)> = claims
            .iter()
            .zip(&gammas)
            .map(|(claim, gamma)| (claim, *gamma))
            .collect();

        let word_pad = 256 * 32;
        let w = weight_table(&weighted_claims, packs, word_pad);
        let q = boundary_pack_table(&witness, &tables, packs);

        let rounds = WORD_BIT_VARS + log_packs;
        let mut messages = Vec::new();
        let mut challenges = Vec::new();
        let mut fold_tables: [Vec<F128>; 2] = [w, q];
        for _ in 0..rounds {
            let [w, q] = &fold_tables;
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
            for value in &message {
                challenger.observe(value);
            }
            let r = challenger.challenge();
            challenges.push(r);
            for table in &mut fold_tables {
                *table = fold(table, r);
            }
            messages.push(message);
        }
        let [_, q] = &fold_tables;
        let pack_claim = q[0];
        challenger.observe(&pack_claim);

        // The pack expansion: the pack's sixteen per-instance values at the bound
        // (word-bit, pack) point, weighed by the family's mu. The final folded
        // value is the plain evaluation of `Q` at the opening point.
        let bound_word: Vec<F128> = challenges[..WORD_BIT_VARS].to_vec();
        let bound_pack: Vec<F128> = challenges[WORD_BIT_VARS..].to_vec();
        let mut per_instance = per_instance_values(&witness, &bound_word, &bound_pack);
        let mut mu_table = mu.to_vec();
        let mut expansion = [[zero(), zero(), zero()]; 4];
        for message in &mut expansion {
            let half = mu_table.len() / 2;
            let mut round_message = [zero(), zero(), zero()];
            for k in 0..half {
                let (m0, m1) = (mu_table[2 * k], mu_table[2 * k + 1]);
                let (q0, q1) = (per_instance[2 * k], per_instance[2 * k + 1]);
                let (dm, dq) = (m1 + m0, q1 + q0);
                round_message[0] += m0 * q0;
                round_message[1] += m0 * dq + dm * q0;
                round_message[2] += dm * dq;
            }
            for coefficient in &round_message {
                challenger.observe(coefficient);
            }
            let r = challenger.challenge();
            challenges.push(r);
            mu_table = fold(&mu_table, r);
            per_instance = fold(&per_instance, r);
            *message = round_message;
        }
        let opening_value = per_instance[0];
        challenger.observe(&opening_value);

        let mut point: Vec<F128> = challenges[WORD_BIT_VARS + log_packs..].to_vec();
        point.extend_from_slice(&challenges[WORD_BIT_VARS..WORD_BIT_VARS + log_packs]);
        point.extend_from_slice(&challenges[..WORD_BIT_VARS]);
        boundary_proofs.push(BoundaryProof {
            messages,
            pack_claim,
            expansion,
            value: opening_value,
        });
    }

    Ok(Proof {
        layers: layer_proofs,
        boundaries: boundary_proofs,
    })
}

/// Verify a reduction proof and return the openings on `Q`.
///
/// Bind the same commitment digest to the challenger before calling. Authenticate
/// each returned [`Opening`] against the committed table before accepting.
///
/// # Errors
/// Returns [`VerifierError`] for a malformed proof, a sumcheck that does not
/// balance, or a claim inconsistent with the netlist.
pub fn verify<T: Challenger>(
    log_instances: usize,
    proof: &Proof,
    challenger: &mut T,
) -> Result<Vec<Opening>, VerifierError> {
    if !(MIN_LOG_INSTANCES..=MAX_LOG_INSTANCES).contains(&log_instances) {
        return Err(VerifierError::Shape);
    }
    let log_packs = log_instances - 4;

    observe_head(challenger, log_instances);
    let rho = sample_point(challenger, log_instances);
    let pack_weights = eq_table(&rho[4..]);
    let mu_0 = inner_weights(&rho[..4]);

    let net = sha256_netlist();
    let depth = net.depth();
    if proof.layers.len() != depth || proof.boundaries.len() != depth {
        return Err(VerifierError::MessageCount);
    }
    let checks = net.check_positions();

    let mut pools: Vec<Vec<Family>> = vec![Vec::new(); depth + 1];
    let mut boundary_pools: Vec<Vec<Claim>> = vec![Vec::new(); depth];
    let mut layer_mu: Vec<[F128; PACK]> = vec![mu_0; depth + 1];

    for (top, layer_proof) in proof.layers.iter().enumerate() {
        let layer = depth - top;
        let gates = &net.layers[layer - 1].gates;
        let gate_pad = gates.len().next_power_of_two();
        let m = var_log(gates.len());

        let families = incoming_families(
            challenger,
            layer,
            &checks,
            gate_pad,
            &pack_weights,
            &mut pools,
            &mu_0,
        );
        if layer_proof.groups.len() != families.len() {
            return Err(VerifierError::MessageCount);
        }

        // Every family's product polynomial checks against its mixed claim, then
        // one product point for the layer. The gammas and products interleave as
        // the prover sends them, one family at a time.
        let mut group_gammas = Vec::new();
        for (family, group) in families.iter().zip(&layer_proof.groups) {
            let gammas: Vec<F128> = family
                .claims
                .iter()
                .map(|_| challenger.challenge())
                .collect();
            for value in &group.product {
                challenger.observe(value);
            }
            let references: Vec<&Claim> = family.claims.iter().collect();
            let value = mixed_value(&references, &gammas);
            if project_mu(&group.product, &family.mu) != value {
                return Err(VerifierError::ClaimMismatch);
            }
            group_gammas.push(gammas);
        }

        let s = challenger.challenge();
        let mu = instance_weights(s);
        let layer_kappa = kappa(&mu);
        layer_mu[layer - 1] = mu;

        for (j, (family, group)) in families.iter().zip(&layer_proof.groups).enumerate() {
            let rounds = m + log_packs;
            if group.messages.len() != rounds {
                return Err(VerifierError::MessageCount);
            }
            let gammas = &group_gammas[j];
            // The sumcheck starts from the product polynomial at the layer's
            // product point; the mu-projection check discharged the claim value.
            let mut value = poly_eval(&group.product, s);
            let mut gate_vectors: Vec<Vec<F128>> =
                family.claims.iter().map(|c| c.gate.clone()).collect();
            let mut pack_vectors: Vec<Vec<F128>> =
                family.claims.iter().map(|c| c.pack.clone()).collect();

            let mut bound_gate = Vec::with_capacity(m);
            let mut bound_pack = Vec::with_capacity(log_packs);
            for message in &group.messages {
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
                    bound_pack.push(r);
                }
                let r2 = r * r;
                value = message[0] + message[1] * r + message[2] * r2 + message[3] * r2 * r;
                if gate_round {
                    for vector in &mut gate_vectors {
                        *vector = fold(vector, r);
                    }
                } else {
                    for vector in &mut pack_vectors {
                        *vector = fold(vector, r);
                    }
                }
            }
            for claim in &group.claims {
                challenger.observe(claim);
            }
            let w_val: F128 = gammas
                .iter()
                .zip(gate_vectors.iter().zip(pack_vectors.iter()))
                .fold(zero(), |acc, (g, (gv, pv))| acc + *g * gv[0] * pv[0]);
            if value != w_val * (group.claims[0] * group.claims[1] + layer_kappa * group.claims[2])
            {
                return Err(VerifierError::ClaimMismatch);
            }

            let (coeffs, consts) = decompose(&net, layer, &bound_gate);
            if group.buses.len() != 3 * layer {
                return Err(VerifierError::MessageCount);
            }
            let mut bus_values = group.buses.iter();
            let pack_eq = eq_table(&bound_pack);
            let mut bus_claims: Vec<Vec<Claim>> = (0..layer).map(|_| Vec::new()).collect();
            let mut boundary_claims = Vec::new();
            for (t, claim_value) in group.claims.iter().enumerate() {
                let mut decomposed = zero();
                for bus in 1..layer {
                    let v = bus_values
                        .next()
                        .copied()
                        .ok_or(VerifierError::MessageCount)?;
                    challenger.observe(&v);
                    decomposed += v;
                    bus_claims[bus - 1].push(Claim {
                        pack: pack_eq.clone(),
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
                boundary_claims.push(Claim {
                    pack: pack_eq.clone(),
                    gate: coeffs[layer - 1][t].clone(),
                    value: v,
                });
                if *claim_value != decomposed + layer_kappa * consts[t] {
                    return Err(VerifierError::ClaimMismatch);
                }
            }
            for bus in 1..layer {
                pools[bus].push(Family {
                    mu,
                    claims: bus_claims[bus - 1].clone(),
                });
            }
            boundary_pools[layer - 1].extend(boundary_claims);
        }
    }

    // The boundary families, source layer five down to one.
    let mut openings = Vec::new();
    for (top, boundary_proof) in proof.boundaries.iter().enumerate() {
        let layer = depth - top;
        let claims = std::mem::take(&mut boundary_pools[layer - 1]);
        let mu = layer_mu[layer - 1];
        let gammas: Vec<F128> = claims.iter().map(|_| challenger.challenge()).collect();
        let references: Vec<&Claim> = claims.iter().collect();
        let mut value = mixed_value(&references, &gammas);

        let rounds = WORD_BIT_VARS + log_packs;
        if boundary_proof.messages.len() != rounds {
            return Err(VerifierError::MessageCount);
        }
        let mut gate_vectors: Vec<Vec<F128>> = claims.iter().map(|c| c.gate.clone()).collect();
        let mut pack_vectors: Vec<Vec<F128>> = claims.iter().map(|c| c.pack.clone()).collect();
        let mut challenges = Vec::with_capacity(rounds + PACK / 4);
        for message in &boundary_proof.messages {
            for d in message {
                challenger.observe(d);
            }
            if value != message[1] + message[2] {
                return Err(VerifierError::RoundMismatch);
            }
            let r = challenger.challenge();
            challenges.push(r);
            value = message[0] + message[1] * r + message[2] * r * r;
            if challenges.len() <= WORD_BIT_VARS {
                for vector in &mut gate_vectors {
                    *vector = fold(vector, r);
                }
            } else {
                for vector in &mut pack_vectors {
                    *vector = fold(vector, r);
                }
            }
        }
        challenger.observe(&boundary_proof.pack_claim);
        let w_val: F128 = gammas
            .iter()
            .zip(gate_vectors.iter().zip(pack_vectors.iter()))
            .fold(zero(), |acc, (g, (gv, pv))| acc + *g * gv[0] * pv[0]);
        if value != w_val * boundary_proof.pack_claim {
            return Err(VerifierError::ClaimMismatch);
        }

        // The pack expansion: the public mu table folds with the challenges, and the
        // final running value equals mu at the point times the opening value.
        let mut mu_table = mu.to_vec();
        let mut expansion_value = boundary_proof.pack_claim;
        for message in &boundary_proof.expansion {
            for d in message {
                challenger.observe(d);
            }
            if expansion_value != message[1] + message[2] {
                return Err(VerifierError::RoundMismatch);
            }
            let r = challenger.challenge();
            challenges.push(r);
            let r2 = r * r;
            expansion_value = message[0] + message[1] * r + message[2] * r2;
            mu_table = fold(&mu_table, r);
        }
        challenger.observe(&boundary_proof.value);
        if expansion_value != mu_table[0] * boundary_proof.value {
            return Err(VerifierError::ClaimMismatch);
        }

        let mut point: Vec<F128> = challenges[WORD_BIT_VARS + log_packs..].to_vec();
        point.extend_from_slice(&challenges[WORD_BIT_VARS..WORD_BIT_VARS + log_packs]);
        point.extend_from_slice(&challenges[..WORD_BIT_VARS]);
        if point.len() != log_instances + WORD_BIT_VARS {
            return Err(VerifierError::MessageCount);
        }
        openings.push(Opening {
            point,
            value: boundary_proof.value,
        });
    }

    Ok(openings)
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
