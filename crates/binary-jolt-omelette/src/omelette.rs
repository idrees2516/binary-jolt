//! The Omelette protocol driver: one reduction call, the recursion, and
//! the public aggregate API.
//!
//! One call of the paper's Figure 3: the sketch (`2R` moments of each
//! column, sent before any challenge); the circuit reduction to a single
//! linear claim; the column contraction combining the two columns into one
//! under a fresh `beta` with the cross terms the paper's equation (2)
//! prescribes, then the moment extension; the row contractions halving the
//! height stage by stage — each stage a verifier-drawn permutation, the
//! halves' moments, the projection of the old moments and the scalar claim
//! onto the row `(1, alpha, ..., alpha^{t-1}, 1)`, then the fold with its
//! own `beta` and its extension; the terminal column with the head
//! recovered from the moments by the Vandermonde solve and the tail sent,
//! with the remaining scalar claim checked on the full column; and the
//! sample whose positions unfold to the original groups that the next call
//! runs on, with their dependency closure and the inherited equations.
//! The recursion stops at the direct call: the prover sends the whole
//! table and the verifier checks every relation.
//!
//! All challenges come from the Fiat-Shamir stream of `hash.rs`; the
//! prover absorbs its messages and draws between them in exactly the
//! order the verifier parses, so both sides advance the same stream. The
//! inherited equations are indexed against the restricted table of the
//! next call — the paper's "q inherited equations" — and the closure of
//! the retained rows rides the dependency graph the table's wiring
//! already carries.

use crate::field::F128;
use crate::hash::ChallengeStream;
use crate::moment::{extend, moments, solve_head};
use crate::schedule::plan_for;
use crate::sumcheck::{
    prove as circuit_prove, verify as circuit_verify, CircuitMessages,
};
use crate::table::{build, layout, padded_height, RowMeta, Table, Target};
use crate::signature::{Policy, Signature};
use rayon::prelude::*;

/// The protocol parameters of one aggregate.
#[derive(Clone, Copy, Debug)]
pub struct Params {
    /// The local error bound `kappa`.
    pub kappa: u32,
    /// The row-fold stages per call.
    pub stages_l: usize,
    /// The direct-call threshold `m*`: below it the prover sends the table.
    pub direct_m: usize,
    /// The keep denominator the planner targets for the sample.
    pub keep_denominator: usize,
}

impl Params {
    /// The benchmark configuration, tuned on the sweep: the local error
    /// 2^-16 with the eighth-keep — a third off the proof bytes and twice
    /// the speed of the conservative 2^-24 sixteenth-keep, at the cost of
    /// the documented local-error margin.
    pub const BENCH: Params = Params {
        kappa: 16,
        stages_l: 6,
        direct_m: 1024,
        keep_denominator: 8,
    };

    /// The small configuration the test battery runs.
    pub const TEST: Params = Params {
        kappa: 8,
        stages_l: 2,
        direct_m: 16,
        keep_denominator: 2,
    };
}

/// One stage's messages.
#[derive(Clone, Debug, PartialEq)]
pub struct StageProof {
    /// The `p_j` moments of each half: half zero's, then half one's.
    pub halves: Vec<F128>,
    /// The cross terms `e'` and `f'` of the fold.
    pub cross: [F128; 2],
    /// The extension from `p_j` to `t_j`.
    pub extension: Vec<F128>,
}

/// One call's messages.
#[derive(Clone, Debug, PartialEq)]
pub struct CallProof {
    /// The sketch: `2R` moments of each column, the two columns in order.
    pub sketch: Vec<F128>,
    /// The circuit reduction's messages.
    pub circuit: CircuitMessages,
    /// The column fold's cross terms.
    pub column_cross: [F128; 2],
    /// The column stage's moment extension.
    pub column_extension: Vec<F128>,
    /// The row-fold stages.
    pub stages: Vec<StageProof>,
    /// The terminal tail: the last `m_l - t_l` entries.
    pub tail: Vec<F128>,
}

/// The whole aggregate proof.
#[derive(Clone, Debug, PartialEq)]
pub struct AggregateProof {
    /// The recursive calls, outermost first.
    pub calls: Vec<CallProof>,
    /// The direct call's table words, interleaved.
    pub direct: Vec<F128>,
}

/// The g-vector of the projection: `g(xi) = sum_{j < t} (alpha xi)^j`,
/// accumulated as the alpha-weighted combination of the power vectors of
/// the points.
/// The g-vector of the projection in one cache-resident pass: each
/// position's value is the geometric sum `sum_{j<t} (alpha xi)^j`, walked as
/// a per-entry power chain with four interleaved lanes.
fn projection_g(points: &[F128], alpha: F128, t: usize) -> Vec<F128> {
    // The closed form: g[i] = sum_{j<t} q^j with q = alpha·xi_i is the
    // geometric sum (q^t + 1)/(q + 1) — the sum times (q + 1) telescopes to
    // q^t + 1 — and the one degenerate position q = 1 (the denominator
    // zero) reads its t ones as t mod 2. Montgomery's batch inversion keeps
    // the whole vector at one inversion and a constant number of
    // multiplies per position beyond the exponentiation, instead of the
    // O(t) chain per position the walk form costs — the verifier's
    // dominant term at every stage.
    let m = points.len();
    let mut numer = vec![F128::ZERO; m];
    let mut denom = vec![F128::ZERO; m];
    for i in 0..m {
        let q = alpha.mul(points[i]);
        if q.0 == F128::ONE.0 {
            // q = 1: the sum of t ones is t mod 2 in characteristic two.
            numer[i] = F128((t & 1) as u128);
            denom[i] = F128::ZERO;
        } else {
            numer[i] = q.pow(t as u64).add(F128::ONE);
            denom[i] = q.add(F128::ONE);
        }
    }
    let inverses = crate::field::batch_inverse(&denom);
    let mut g = vec![F128::ZERO; m];
    for i in 0..m {
        if denom[i].0 == 0 {
            g[i] = numer[i];
        } else {
            g[i] = numer[i].mul(inverses[i].expect("the nonzero denominators invert"));
        }
    }
    g
}

/// The unfold: a terminal position back to the original flat words, as
/// `(flat position, coefficient)` pairs covering the `2^l` groups behind
/// the sample.
fn unfold(
    sample: usize,
    column_beta: F128,
    stage_perms: &[Vec<usize>],
    stage_betas: &[F128],
) -> Vec<(usize, F128)> {
    let mut positions = vec![(sample, F128::ONE)];
    for j in (0..stage_perms.len()).rev() {
        let perm = &stage_perms[j];
        let beta = stage_betas[j];
        let half = perm.len() / 2;
        let mut next = Vec::with_capacity(positions.len() * 2);
        for &(p, c) in &positions {
            next.push((perm[p], c));
            next.push((perm[half + p], c.mul(beta)));
        }
        positions = next;
    }
    // The column fold: position p of the single column came from
    // `col0[p] + beta * col1[p]`.
    let mut out = Vec::with_capacity(positions.len() * 2);
    for &(p, c) in &positions {
        out.push((2 * p, c));
        out.push((2 * p + 1, c.mul(column_beta)));
    }
    out
}

/// The restricted table for the next call: the retained rows with their
/// dependency closure, parents remapped into the restricted indexing.
fn restrict(table: &Table, retained: &[usize]) -> Table {
    let mut index_map = vec![usize::MAX; table.real];
    for (new, &old) in retained.iter().enumerate() {
        index_map[old] = new;
    }
    let mut meta: Vec<RowMeta> = Vec::with_capacity(retained.len());
    for &old in retained {
        let mut row = table.meta[old].clone();
        if let Target::Parent(p, c) = row.target {
            let mapped = index_map[p];
            debug_assert_ne!(mapped, usize::MAX, "the closure covers the parents");
            row.target = Target::Parent(mapped, c);
        }
        meta.push(row);
    }
    let real = meta.len();
    let m = padded_height(real);
    let mut col0: Vec<F128> = retained.iter().map(|&r| table.col0[r]).collect();
    let mut col1: Vec<F128> = retained.iter().map(|&r| table.col1[r]).collect();
    while meta.len() < m {
        meta.push(RowMeta::padding());
        col0.push(F128::ZERO);
        col1.push(F128::ZERO);
    }
    Table {
        m,
        real,
        meta,
        col0,
        col1,
    }
}

/// The sparse inherited equations: the sampled positions' unfold entries
/// over the restricted table's flat layout.
#[derive(Clone, Debug, PartialEq)]
pub struct SparseClaim {
    /// `(flat position, coefficient)` over the restricted table.
    pub entries: Vec<(usize, F128)>,
    /// The sampled terminal value.
    pub z: F128,
}

/// One unfolded sample as a sparse inherited equation over the restricted
/// table's flat layout, plus the rows it retains.
fn inherited_equation(
    flat_positions: &[(usize, F128)],
    value: F128,
    table: &Table,
    index_map: &[usize],
) -> (SparseClaim, Vec<usize>) {
    let mut entries = Vec::with_capacity(flat_positions.len());
    let mut rows = Vec::new();
    for &(pos, coeff) in flat_positions {
        let row = pos / 2;
        if row >= table.real {
            // A padding word: its value is zero, the term drops.
            continue;
        }
        let mapped = index_map[row];
        let sub_position = 2 * mapped + (pos % 2);
        entries.push((sub_position, coeff));
        rows.push(mapped);
    }
    (SparseClaim { entries, z: value }, rows)
}

/// The prover: aggregate the signatures into a proof.
pub fn aggregate(
    list: &[(F128, [u8; 32])],
    slots: &[usize],
    signatures: &[Signature],
    policy: Policy,
    params: Params,
) -> AggregateProof {
    aggregate_with_salt(list, slots, signatures, policy, params, &[])
}

/// The aggregate under a replay salt: the salt prefixes the canonical
/// statement, so the same witness under a different salt draws fresh
/// challenges — the extractor's replay primitive.
pub fn aggregate_with_salt(
    list: &[(F128, [u8; 32])],
    slots: &[usize],
    signatures: &[Signature],
    policy: Policy,
    params: Params,
    salt: &[u8],
) -> AggregateProof {
    aggregate_with_trace(list, slots, signatures, policy, params, salt).0
}

/// The aggregate run on a provided table — the prescribed proof of that
/// table under the salt: the extraction's exact-reproduction check runs
/// the protocol on the extracted table and compares byte for byte.
pub fn aggregate_on_table_with_salt(
    table: &Table,
    list: &[(F128, [u8; 32])],
    slots: &[usize],
    policy: Policy,
    params: Params,
    salt: &[u8],
) -> AggregateProof {
    aggregate_on_table_with_trace(table, list, slots, policy, params, salt).0
}

/// The on-table trace variant: the first call's raw sample equations ride
/// along — each sampled terminal position's unfold gives `(flat
/// positions, coefficients)` over the ORIGINAL table's words and the
/// terminal value. The extraction solves these for the straggler rows the
/// disclosures cannot reach: a leaf row only ever enters a table when
/// directly sampled, so the equations are what pin it once its neighbours
/// are known.
pub fn aggregate_on_table_with_trace(
    table: &Table,
    list: &[(F128, [u8; 32])],
    slots: &[usize],
    policy: Policy,
    params: Params,
    salt: &[u8],
) -> (AggregateProof, Vec<(Vec<(usize, F128)>, F128)>) {
    let statement = salted_statement_bytes(list, slots, policy, salt);
    let mut stream = ChallengeStream::new(&statement);
    let mut calls = Vec::new();
    let mut current = table.clone();
    let mut inherited: Vec<SparseClaim> = Vec::new();
    let mut first_equations: Vec<(Vec<(usize, F128)>, F128)> = Vec::new();
    while current.m > params.direct_m {
        let (call, next_table, next_inherited, equations) =
            prove_call(&current, &inherited, &params, &mut stream);
        if calls.is_empty() {
            first_equations = equations;
        }
        calls.push(call);
        current = next_table;
        inherited = next_inherited;
    }
    // The direct call: the interleaved words of the final table.
    let mut direct = Vec::with_capacity(2 * current.m);
    for r in 0..current.m {
        direct.push(current.col0[r]);
        direct.push(current.col1[r]);
    }
    let mut bytes = Vec::with_capacity(16 * direct.len());
    for w in &direct {
        bytes.extend_from_slice(&w.to_le());
    }
    stream.absorb_message(&bytes);
    (AggregateProof { calls, direct }, first_equations)
}

/// The signed-batch trace variant.
pub fn aggregate_with_trace(
    list: &[(F128, [u8; 32])],
    slots: &[usize],
    signatures: &[Signature],
    policy: Policy,
    params: Params,
    salt: &[u8],
) -> (AggregateProof, Vec<(Vec<(usize, F128)>, F128)>) {
    let table = build(list, slots, signatures, policy);
    aggregate_on_table_with_trace(&table, list, slots, policy, params, salt)
}

/// The statement bytes for the Fiat-Shamir stream.
pub fn statement_bytes(list: &[(F128, [u8; 32])], slots: &[usize], policy: Policy) -> Vec<u8> {
    crate::table::statement_bytes(list, slots, policy)
}

/// The salted statement bytes: the salt is prepended to the canonical
/// statement, keeping the witness-fixed parts (the digests, the selections)
/// untouched — only the challenge stream moves.
pub fn salted_statement_bytes(
    list: &[(F128, [u8; 32])],
    slots: &[usize],
    policy: Policy,
    salt: &[u8],
) -> Vec<u8> {
    let mut out = Vec::with_capacity(salt.len() + 64 + list.len() * 56);
    out.extend_from_slice(salt);
    out.extend_from_slice(&statement_bytes(list, slots, policy));
    out
}

/// The prover's side of one call.
fn prove_call(
    table: &Table,
    inherited: &[SparseClaim],
    params: &Params,
    stream: &mut ChallengeStream,
) -> (CallProof, Table, Vec<SparseClaim>, Vec<(Vec<(usize, F128)>, F128)>) {
    let schedule = plan_for(
        table.m,
        params.stages_l,
        params.kappa,
        params.keep_denominator,
    );
    // 1. The sketch: 2R moments of each column.
    let s0 = moments(&table.col0, schedule.sketch_moments);
    let s1 = moments(&table.col1, schedule.sketch_moments);
    let mut sketch_msg = Vec::with_capacity(64 * schedule.radius);
    for w in s0.iter().chain(s1.iter()) {
        sketch_msg.extend_from_slice(&w.to_le());
    }
    stream.absorb_message(&sketch_msg);
    // 2. The circuit reduction.
    let (circuit, claim) = circuit_prove(table, inherited, stream);
    // 3. The column fold.
    let m0 = table.m;
    let a0: Vec<F128> = (0..m0).map(|r| claim.a[2 * r]).collect();
    let a1: Vec<F128> = (0..m0).map(|r| claim.a[2 * r + 1]).collect();
    let col_e = F128::dot(&a1, &table.col0);
    let col_f = F128::dot(&a0, &table.col1);
    let mut cross_msg = Vec::with_capacity(32);
    cross_msg.extend_from_slice(&col_e.to_le());
    cross_msg.extend_from_slice(&col_f.to_le());
    stream.absorb_message(&cross_msg);
    let beta_column = stream.next_f128();
    let column: Vec<F128> = table
        .col0
        .par_iter()
        .zip(table.col1.par_iter())
        .map(|(x, y)| x.add(beta_column.mul(*y)))
        .collect();
    let mut claim_z = col_e
        .add(beta_column.mul(claim.z))
        .add(beta_column.square().mul(col_f));
    let mut claim_a: Vec<F128> = a1
        .par_iter()
        .zip(a0.par_iter())
        .map(|(x, y)| x.add(beta_column.mul(*y)))
        .collect();
    // The moments after the column fold, then the extension to t0.
    let s_folded: Vec<F128> = s0
        .iter()
        .zip(s1.iter())
        .map(|(x, y)| x.add(beta_column.mul(*y)))
        .collect();
    let t_column = (4 * schedule.stages[0].r)
        .max(schedule.sketch_moments)
        .min(m0);
    let s_extended = extend(&column, &s_folded, t_column);
    let column_extension: Vec<F128> =
        s_extended.iter().skip(schedule.sketch_moments).copied().collect();
    let mut ext_msg = Vec::with_capacity(16 * column_extension.len());
    for w in &column_extension {
        ext_msg.extend_from_slice(&w.to_le());
    }
    stream.absorb_message(&ext_msg);
    let mut s_current = s_extended;
    // 4. The row-fold stages.
    let mut stage_perms: Vec<Vec<usize>> = Vec::new();
    let mut stage_betas: Vec<F128> = Vec::new();
    let mut stage_proofs: Vec<StageProof> = Vec::new();
    let mut current_column = column;
    for stage in schedule.stages.iter() {
        let height = current_column.len();
        let perm = stream.next_permutation(height);
        let permuted: Vec<F128> = perm.iter().map(|&q| current_column[q]).collect();
        let half = height / 2;
        let x0 = &permuted[..half];
        let x1 = &permuted[half..];
        // The halves' moments.
        let h0 = moments(x0, stage.p);
        let h1 = moments(x1, stage.p);
        let mut halves_msg = Vec::with_capacity(32 * stage.p);
        for w in h0.iter().chain(h1.iter()) {
            halves_msg.extend_from_slice(&w.to_le());
        }
        stream.absorb_message(&halves_msg);
        // The projection of the old moments and the claim.
        let alpha = stream.next_f128();
        let points: Vec<F128> = (0..height).map(F128::point).collect();
        let g = projection_g(&points, alpha, s_current.len());
        let mut c = vec![F128::ZERO; height];
        for q in 0..height {
            let pos = perm[q];
            c[q] = g[pos].add(claim_a[pos]);
        }
let mut sigma = F128::ZERO;
        let mut alpha_power = F128::ONE;
        for w in &s_current {
            sigma = sigma.add(alpha_power.mul(*w));
            alpha_power = alpha_power.mul(alpha);
        }
        sigma = sigma.add(claim_z);
        // The fold.
        let stage_e = F128::dot(&c[half..], x0);
        let stage_f = F128::dot(&c[..half], x1);
        let mut cross_msg = Vec::with_capacity(32);
        cross_msg.extend_from_slice(&stage_e.to_le());
        cross_msg.extend_from_slice(&stage_f.to_le());
        stream.absorb_message(&cross_msg);
        let beta = stream.next_f128();
        let folded: Vec<F128> = x0
            .par_iter()
            .zip(x1.par_iter())
            .map(|(x, y)| x.add(beta.mul(*y)))
            .collect();
        claim_z = stage_e
            .add(beta.mul(sigma))
            .add(beta.square().mul(stage_f));
        claim_a = c[half..]
            .par_iter()
            .zip(c[..half].par_iter())
            .map(|(x, y)| x.add(beta.mul(*y)))
            .collect();
        let s_folded: Vec<F128> = h0
            .iter()
            .zip(h1.iter())
            .map(|(x, y)| x.add(beta.mul(*y)))
            .collect();
        let s_extended = extend(&folded, &s_folded, stage.t);
        let extension: Vec<F128> = s_extended.iter().skip(stage.p).copied().collect();
        let mut ext_msg = Vec::with_capacity(16 * extension.len());
        for w in &extension {
            ext_msg.extend_from_slice(&w.to_le());
        }
        stream.absorb_message(&ext_msg);
        s_current = s_extended;
        current_column = folded;
        stage_perms.push(perm);
        stage_betas.push(beta);
        let mut halves = Vec::with_capacity(2 * stage.p);
        halves.extend_from_slice(&h0);
        halves.extend_from_slice(&h1);
        stage_proofs.push(StageProof {
            halves,
            cross: [stage_e, stage_f],
            extension,
        });
    }
    // 5. The terminal: the tail and the claim check.
    let terminal_height = current_column.len();
    let t_l = s_current.len();
let tail: Vec<F128> = current_column[t_l..].to_vec();
    let mut tail_msg = Vec::with_capacity(16 * tail.len());
    for w in &tail {
        tail_msg.extend_from_slice(&w.to_le());
    }
    stream.absorb_message(&tail_msg);
    debug_assert_eq!(F128::dot(&claim_a, &current_column), claim_z);
    // 6. The sample, the retained closure, and the inherited equations.
    let sample_q = schedule.sample_q.min(terminal_height);
    let samples = stream.next_sample(sample_q, terminal_height);
    let mut retained_rows: Vec<usize> = Vec::new();
    let mut equations: Vec<(Vec<(usize, F128)>, F128)> = Vec::new();
    for &p in &samples {
        let value = current_column[p];
        let flat_positions = unfold(p, beta_column, &stage_perms, &stage_betas);
        for &(pos, _) in &flat_positions {
            if pos / 2 < table.real {
                retained_rows.push(pos / 2);
            }
        }
        equations.push((flat_positions, value));
    }
    let mut retained = table.closure(&retained_rows);
    retained.sort_unstable();
    retained.dedup();
    let mut index_map = vec![usize::MAX; table.real];
    for (new, &old) in retained.iter().enumerate() {
        index_map[old] = new;
    }
    let mut inherited_next: Vec<SparseClaim> = Vec::with_capacity(equations.len());
    let mut next_retained_rows: Vec<usize> = Vec::new();
    for (flat_positions, value) in &equations {
        let (claim, rows) = inherited_equation(flat_positions, *value, table, &index_map);
        inherited_next.push(claim);
        next_retained_rows.extend(rows);
    }
    let next_table = restrict(table, &retained);
    let proof = CallProof {
        sketch: s0.iter().chain(s1.iter()).copied().collect(),
        circuit,
        column_cross: [col_e, col_f],
        column_extension,
        stages: stage_proofs,
        tail,
    };
    let _ = next_retained_rows;
    (proof, next_table, inherited_next, equations)
}

/// The verifier: check an aggregate against the statement.
pub fn verify(
    list: &[(F128, [u8; 32])],
    slots: &[usize],
    proof: &AggregateProof,
    policy: Policy,
    params: Params,
) -> bool {
    verify_with_salt(list, slots, proof, policy, params, &[])
}

/// The verifier under a replay salt — the extraction's acceptance gate.
pub fn verify_with_salt(
    list: &[(F128, [u8; 32])],
    slots: &[usize],
    proof: &AggregateProof,
    policy: Policy,
    params: Params,
    salt: &[u8],
) -> bool {
    let statement = salted_statement_bytes(list, slots, policy, salt);
    let mut stream = ChallengeStream::new(&statement);
    // The layout returns the metadata already padded to the power of two
    // the prover's table uses, with the real row count before the padding:
    // the padding tests ride the difference.
    let (meta, real) = layout(list, slots, policy);
    let m = meta.len();
    let mut current = Table {
        m,
        real,
        meta,
        col0: vec![F128::ZERO; m],
        col1: vec![F128::ZERO; m],
    };
    let mut inherited: Vec<SparseClaim> = Vec::new();
    for (call_index, call) in proof.calls.iter().enumerate() {
        match verify_call(&current, &inherited, call, &params, &mut stream) {
            Some((next_table, next_inherited, _)) => {
                current = next_table;
                inherited = next_inherited;
            }
            None => {
return false; }
        }
    }
    // The direct call: rebuild the words and check every relation.
    if proof.direct.len() != 2 * current.m {
return false;
    }
    let mut bytes = Vec::with_capacity(16 * proof.direct.len());
    for w in &proof.direct {
        bytes.extend_from_slice(&w.to_le());
    }
    stream.absorb_message(&bytes);
    for r in 0..current.m {
        current.col0[r] = proof.direct[2 * r];
        current.col1[r] = proof.direct[2 * r + 1];
    }
    if !current.check() {
        return false;
    }
    for claim in &inherited {
        // The sparse dot of the inherited equation against the final table.
        let mut acc = F128::ZERO;
        for &(pos, coeff) in &claim.entries {
            let value = if pos % 2 == 0 {
                current.col0[pos / 2]
            } else {
                current.col1[pos / 2]
            };
            acc = acc.add(coeff.mul(value));
        }
        if acc != claim.z {
            return false;
        }
    }
    true
}

/// The disclosure walk: the rows of the ORIGINAL table that an accepted
/// proof carries verbatim — the direct call's words, mapped back through
/// the restriction chain. Each call's retained set is composed into an
/// origin map, and the final direct words disclose the original rows they
/// stand for. This is the extraction's per-replay progress source: fresh
/// salts draw fresh samples, so successive replays disclose fresh subsets.
pub fn walk_disclosures(
    list: &[(F128, [u8; 32])],
    slots: &[usize],
    proof: &AggregateProof,
    policy: Policy,
    params: Params,
    salt: &[u8],
) -> Option<Vec<(usize, F128, F128)>> {
    let statement = salted_statement_bytes(list, slots, policy, salt);
    let mut stream = ChallengeStream::new(&statement);
    let (meta, real0) = layout(list, slots, policy);
    let m = meta.len();
    let mut current = Table {
        m,
        real: real0,
        meta,
        col0: vec![F128::ZERO; m],
        col1: vec![F128::ZERO; m],
    };
    // The origin map: current row i stands for original row origin[i].
    let mut origin: Vec<usize> = (0..m).collect();
    let mut inherited: Vec<SparseClaim> = Vec::new();
    for call in &proof.calls {
        let (next_table, next_inherited, retained) =
            verify_call(&current, &inherited, call, &params, &mut stream)?;
        let mut next_origin = vec![usize::MAX; next_table.m];
        for (i, &r) in retained.iter().enumerate() {
            next_origin[i] = origin[r];
        }
        origin = next_origin;
        current = next_table;
        inherited = next_inherited;
    }
    if proof.direct.len() != 2 * current.m {
        return None;
    }
    let mut out = Vec::with_capacity(current.real);
    for i in 0..current.real.min(origin.len()) {
        if origin[i] != usize::MAX && origin[i] < real0 {
            out.push((origin[i], proof.direct[2 * i], proof.direct[2 * i + 1]));
        }
    }
    Some(out)
}

/// The verifier's side of one call.
fn verify_call(
    table: &Table,
    inherited: &[SparseClaim],
    call: &CallProof,
    params: &Params,
    stream: &mut ChallengeStream,
) -> Option<(Table, Vec<SparseClaim>, Vec<usize>)> {
    let schedule = plan_for(
        table.m,
        params.stages_l,
        params.kappa,
        params.keep_denominator,
    );
    // 1. The sketch.
    if call.sketch.len() != 4 * schedule.radius {
return None;
    }
    let mut sketch_msg = Vec::with_capacity(64 * schedule.radius);
    for w in &call.sketch {
        sketch_msg.extend_from_slice(&w.to_le());
    }
    stream.absorb_message(&sketch_msg);
    // 2. The circuit reduction.
    let claim = circuit_verify(table, &call.circuit, inherited, stream)?;
    // 3. The column fold.
    let m0 = table.m;
    let a0: Vec<F128> = (0..m0).map(|r| claim.a[2 * r]).collect();
    let a1: Vec<F128> = (0..m0).map(|r| claim.a[2 * r + 1]).collect();
    let [col_e, col_f] = call.column_cross;
    let mut cross_msg = Vec::with_capacity(32);
    cross_msg.extend_from_slice(&col_e.to_le());
    cross_msg.extend_from_slice(&col_f.to_le());
    stream.absorb_message(&cross_msg);
    let beta_column = stream.next_f128();
    let mut claim_z = col_e
        .add(beta_column.mul(claim.z))
        .add(beta_column.square().mul(col_f));
    let mut claim_a: Vec<F128> = a1
        .iter()
        .zip(a0.iter())
        .map(|(x, y)| x.add(beta_column.mul(*y)))
        .collect();
    let s0: Vec<F128> = call.sketch[..schedule.radius * 2].to_vec();
    let s1: Vec<F128> = call.sketch[schedule.radius * 2..].to_vec();
    let s_folded: Vec<F128> = s0
        .iter()
        .zip(s1.iter())
        .map(|(x, y)| x.add(beta_column.mul(*y)))
        .collect();
    // The column-stage extension.
    let t_column = (4 * schedule.stages[0].r)
        .max(schedule.sketch_moments)
        .min(m0);
    if call.column_extension.len() != t_column - schedule.sketch_moments {
return None;
    }
    let mut ext_msg = Vec::with_capacity(16 * call.column_extension.len());
    for w in &call.column_extension {
        ext_msg.extend_from_slice(&w.to_le());
    }
    stream.absorb_message(&ext_msg);
    let mut s_current: Vec<F128> = s_folded
        .into_iter()
        .chain(call.column_extension.iter().copied())
        .collect();
    // 4. The row-fold stages.
    let mut stage_perms: Vec<Vec<usize>> = Vec::new();
    let mut stage_betas: Vec<F128> = Vec::new();
    let mut height = m0;
    if call.stages.len() != schedule.stages.len() {
return None;
    }
    for (stage, proof) in schedule.stages.iter().zip(call.stages.iter()) {
        let half = height / 2;
        let perm = stream.next_permutation(height);
        // The halves' moments.
        if proof.halves.len() != 2 * stage.p {
return None;
        }
        let mut halves_msg = Vec::with_capacity(32 * stage.p);
        for w in &proof.halves {
            halves_msg.extend_from_slice(&w.to_le());
        }
        stream.absorb_message(&halves_msg);
        let h0: Vec<F128> = proof.halves[..stage.p].to_vec();
        let h1: Vec<F128> = proof.halves[stage.p..].to_vec();
        // The projection of the old moments and the claim.
        let alpha = stream.next_f128();
        let points: Vec<F128> = (0..height).map(F128::point).collect();
        let g = projection_g(&points, alpha, s_current.len());
        let mut c = vec![F128::ZERO; height];
        for q in 0..height {
            let pos = perm[q];
            c[q] = g[pos].add(claim_a[pos]);
        }
let mut sigma = F128::ZERO;
        let mut alpha_power = F128::ONE;
        for w in &s_current {
            sigma = sigma.add(alpha_power.mul(*w));
            alpha_power = alpha_power.mul(alpha);
        }
        sigma = sigma.add(claim_z);
        // The fold.
        let [stage_e, stage_f] = proof.cross;
        let mut cross_msg = Vec::with_capacity(32);
        cross_msg.extend_from_slice(&stage_e.to_le());
        cross_msg.extend_from_slice(&stage_f.to_le());
        stream.absorb_message(&cross_msg);
        let beta = stream.next_f128();
        claim_z = stage_e
            .add(beta.mul(sigma))
            .add(beta.square().mul(stage_f));
        claim_a = c[half..]
            .iter()
            .zip(c[..half].iter())
            .map(|(x, y)| x.add(beta.mul(*y)))
            .collect();
        let s_folded: Vec<F128> = h0
            .iter()
            .zip(h1.iter())
            .map(|(x, y)| x.add(beta.mul(*y)))
            .collect();
        if proof.extension.len() != stage.t - stage.p {
return None;
        }
        let mut ext_msg = Vec::with_capacity(16 * proof.extension.len());
        for w in &proof.extension {
            ext_msg.extend_from_slice(&w.to_le());
        }
        stream.absorb_message(&ext_msg);
        s_current = s_folded
            .into_iter()
            .chain(proof.extension.iter().copied())
            .collect();
        stage_perms.push(perm);
        stage_betas.push(beta);
        height /= 2;
    }
    // 5. The terminal: solve the head, check the claim.
    let t_l = s_current.len();
    if call.tail.len() != height - t_l {
return None;
    }
    let mut tail_msg = Vec::with_capacity(16 * call.tail.len());
    for w in &call.tail {
        tail_msg.extend_from_slice(&w.to_le());
    }
    stream.absorb_message(&tail_msg);
    let head = solve_head(&s_current, &call.tail);
    let column: Vec<F128> = head.into_iter().chain(call.tail.iter().copied()).collect();
if F128::dot(&claim_a, &column) != claim_z {
return None;
    }
    // 6. The sample and the inherited equations.
    let sample_q = schedule.sample_q.min(height);
    let samples = stream.next_sample(sample_q, height);
    let mut retained_rows: Vec<usize> = Vec::new();
    let mut equations: Vec<(Vec<(usize, F128)>, F128)> = Vec::new();
    for &p in &samples {
        let value = column[p];
        let flat_positions = unfold(p, beta_column, &stage_perms, &stage_betas);
        for &(pos, _) in &flat_positions {
            if pos / 2 < table.real {
                retained_rows.push(pos / 2);
            }
        }
        equations.push((flat_positions, value));
    }
    let mut retained = table.closure(&retained_rows);
    retained.sort_unstable();
    retained.dedup();
    let mut index_map = vec![usize::MAX; table.real];
    for (new, &old) in retained.iter().enumerate() {
        index_map[old] = new;
    }
    let mut inherited_next: Vec<SparseClaim> = Vec::with_capacity(equations.len());
    for (flat_positions, value) in &equations {
        let (claim, _) = inherited_equation(flat_positions, *value, table, &index_map);
        inherited_next.push(claim);
    }
    let next_table = restrict(table, &retained);
    Some((next_table, inherited_next, retained))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::hash::message_digest;
    use crate::signature::{keygen, sign};

    /// The naive per-position walk: the reference the closed form is
    /// differential-tested against.
    fn projection_g_walk(points: &[F128], alpha: F128, t: usize) -> Vec<F128> {
        points
            .iter()
            .map(|xi| {
                let q = alpha.mul(*xi);
                let mut acc = F128::ZERO;
                let mut term = F128::ONE;
                for _ in 0..t {
                    acc = acc.add(term);
                    term = term.mul(q);
                }
                acc
            })
            .collect()
    }

    #[test]
    fn the_projection_closed_form_matches_the_walk() {
        use rand::SeedableRng;
        let mut rng = rand_chacha::ChaCha20Rng::seed_from_u64(0x6E0);
        use rand::RngCore;
        for (m, t) in [(17_usize, 5_usize), (64, 1), (64, 2), (33, 40), (128, 100)] {
            let alpha = F128((rng.next_u64() as u128) | ((rng.next_u64() as u128) << 64) | 1);
            let points: Vec<F128> = (0..m).map(F128::point).collect();
            assert_eq!(
                projection_g(&points, alpha, t),
                projection_g_walk(&points, alpha, t),
                "m={m} t={t}"
            );
        }
    }

    #[test]
    fn the_projection_handles_the_degenerate_position() {
        // alpha = xi_3^{-1} makes q = 1 at position 3: the closed form must
        // read its t ones as t mod 2, exactly as the walk does.
        for t in [1_usize, 2, 3, 7, 40] {
            let points: Vec<F128> = (0..16).map(F128::point).collect();
            let alpha = points[3].inv();
            assert_eq!(
                projection_g(&points, alpha, t),
                projection_g_walk(&points, alpha, t),
                "t={t}"
            );
        }
    }

    #[test]
    fn the_batch_inverse_matches_scalar_inverses() {
        use crate::field::batch_inverse;
        use rand::SeedableRng;
        let mut rng = rand_chacha::ChaCha20Rng::seed_from_u64(0xB07C);
        use rand::RngCore;
        let values: Vec<F128> = (0..256)
            .map(|i| {
                if i % 17 == 0 {
                    F128::ZERO
                } else {
                    F128((rng.next_u64() as u128) | ((rng.next_u64() as u128) << 64) | 1)
                }
            })
            .collect();
        let inverses = batch_inverse(&values);
        for (v, inv) in values.iter().zip(inverses.iter()) {
            match (v.0 == 0, inv) {
                (true, None) => {}
                (false, Some(i)) => assert_eq!(v.mul(*i), F128::ONE),
                _ => panic!("zero/ nonzero mismatch"),
            }
        }
    }

    /// Build a signed batch of `keys` keys with `policy.slots` messages
    /// each, with everything the aggregate needs.
    fn signed_batch(keys: usize, policy: Policy) -> (
        Vec<(F128, [u8; 32])>,
        Vec<usize>,
        Vec<Signature>,
        Vec<F128>,
    ) {
        let mut list = Vec::new();
        let mut slots = Vec::new();
        let mut signatures = Vec::new();
        let mut public_keys = Vec::new();
        for k in 0..keys {
            let mut seed = [0_u8; 32];
            seed[..4].copy_from_slice(&(k as u32).to_le_bytes());
            let (pk, mut sk) = keygen(seed, policy);
            public_keys.push(pk);
            for i in 0..policy.slots {
                let message = format!("aggregate message {k}/{i}");
                let sig = sign(&mut sk, message.as_bytes(), policy).expect("signs");
                list.push((pk, message_digest(message.as_bytes())));
                slots.push(sig.slot);
                signatures.push(sig);
            }
        }
        (list, slots, signatures, public_keys)
    }

    #[test]
    fn the_aggregate_verifies_end_to_end() {
        let policy = Policy::TEST;
        let (list, slots, signatures, _) = signed_batch(4, policy);
        let proof = aggregate(&list, &slots, &signatures, policy, Params::TEST);
        assert!(verify(&list, &slots, &proof, policy, Params::TEST));
    }

    #[test]
    fn a_tampered_proof_rejects() {
        let policy = Policy::TEST;
        let (list, slots, signatures, _) = signed_batch(4, policy);
        let mut proof = aggregate(&list, &slots, &signatures, policy, Params::TEST);
        // Tamper the direct table: the row checks fail.
        proof.direct[0] = proof.direct[0].add(F128(1));
        assert!(!verify(&list, &slots, &proof, policy, Params::TEST));
    }

    #[test]
    fn a_tampered_statement_rejects() {
        let policy = Policy::TEST;
        let (list, slots, signatures, _) = signed_batch(2, policy);
        let proof = aggregate(&list, &slots, &signatures, policy, Params::TEST);
        // The same proof under a different message digest: the Fiat-Shamir
        // stream and the relations diverge.
        let mut bad_list = list.clone();
        bad_list[0].1 = message_digest(b"a different message");
        assert!(!verify(&bad_list, &slots, &proof, policy, Params::TEST));
    }

    #[test]
    fn a_tampered_terminal_tail_rejects() {
        let policy = Policy::TEST;
        let (list, slots, signatures, _) = signed_batch(4, policy);
        let mut proof = aggregate(&list, &slots, &signatures, policy, Params::TEST);
        if let Some(call) = proof.calls.first_mut() {
            if !call.tail.is_empty() {
                let index = call.tail.len() - 1;
                call.tail[index] = call.tail[index].add(F128(1));
                assert!(!verify(&list, &slots, &proof, policy, Params::TEST));
            }
        }
    }

    #[test]
    fn a_retargeted_signature_rejects() {
        // The history-binding smoke: a signature moved to a different slot
        // fails its own verification, and an aggregate built from it fails
        // the row checks at the slot geometry.
        let policy = Policy::TEST;
        let (list, slots, mut signatures, pks) = signed_batch(2, policy);
        // Retarget: move the first signature to another slot and rebuild
        // the statement's slot index to match.
        let retargeted = (signatures[0].slot + 1) % policy.slots;
        signatures[0].slot = retargeted;
        let mut bad_slots = slots.clone();
        bad_slots[0] = retargeted;
        // The individual verification fails first.
        assert!(!crate::signature::verify(
            pks[0],
            b"aggregate message 0/0",
            &signatures[0],
            policy
        ));
        // The aggregate's row checks fail at the mismatched geometry.
        let proof = aggregate(&list, &bad_slots, &signatures, policy, Params::TEST);
        assert!(!verify(&list, &bad_slots, &proof, policy, Params::TEST));
    }

    #[test]
    fn the_recursion_depth_is_small() {
        let policy = Policy::TEST;
        let (list, slots, signatures, _) = signed_batch(6, policy);
        let proof = aggregate(&list, &slots, &signatures, policy, Params::TEST);
        // The table shrinks geometrically: a handful of calls suffices.
        assert!(proof.calls.len() <= 16, "calls: {}", proof.calls.len());
        assert!(verify(&list, &slots, &proof, policy, Params::TEST));
    }
}
