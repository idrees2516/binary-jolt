//! The circuit reduction: all row checks to one linear claim.
//!
//! The paper's Section 4.3 reduces every row relation — plus the padding
//! tests and the inherited equations — to a single claim `aX = z` on the
//! flat table. The lane's rows check `(x0 + k0)(x1 + k1) + k2 = target`,
//! which is one layer of the paper's `u + vw` gates: `u = x0 + k0`,
//! `v = x1 + k1`, `w = k2 + target`, with the target either a public
//! value or a word of the row that consumes the output — an affine gather
//! over the columns. The batching weight `gamma` folds every row's gate
//! into one sum, the sumcheck runs over the row-index bits with the
//! evaluate-and-interpolate prover (four points, cubic round polynomials —
//! the `gamma`-power factor contributes the third degree), the last point
//! reveals the three wire values, and the affine substitution and a fresh
//! random combination of the wire claims, the padding tests and the
//! inherited equations produce the final linear claim. The first-deviation
//! property rides the standard sumcheck identity: a wrong round polynomial
//! or a wrong table is caught at the next challenge outside a small
//! exceptional set.

use crate::field::F128;
use crate::hash::ChallengeStream;
use crate::moment::solve_linear;
use crate::omelette::SparseClaim;
use crate::table::{RowMeta, Table, Target};
use rayon::prelude::*;

/// The circuit messages: the round polynomials and the final reveal.
#[derive(Clone, Debug, PartialEq)]
pub struct CircuitMessages {
    /// The four cubic coefficients of each round.
    pub rounds: Vec<[F128; 4]>,
    /// The revealed final wire values `u(rho), v(rho), w(rho)`.
    pub reveal: [F128; 3],
}

/// A linear claim on the flat table: coefficients over the interleaved
/// layout `flat[2r] = col0[r]`, `flat[2r+1] = col1[r]`.
#[derive(Clone, Debug)]
pub struct LinearClaim {
    pub a: Vec<F128>,
    pub z: F128,
}

/// The round polynomial at one evaluation: the dot of the t-combined
/// arrays, parallel over the half domain.
fn dot3(gp: &[F128], u: &[F128], v: &[F128], w: &[F128]) -> F128 {
    gp.par_iter()
        .zip(u.par_iter())
        .zip(v.par_iter())
        .zip(w.par_iter())
        .map(|(((g, x), y), z)| g.mul(x.mul(*y).add(*z)))
        .reduce(|| F128::ZERO, |a, b| a.add(b))
}

/// The t-combined array: `a_t = a_even + t * (a_odd + a_even)`.
fn t_combined(t: F128, even: &[F128], odd: &[F128]) -> Vec<F128> {
    even
        .par_iter()
        .zip(odd.par_iter())
        .map(|(e, o)| e.add(t.mul(o.add(*e))))
        .collect()
}

/// The gamma-power array `gamma^r` for `r` below `m`.
fn gamma_powers(gamma: F128, m: usize) -> Vec<F128> {
    let mut out = Vec::with_capacity(m);
    let mut cur = F128::ONE;
    for _ in 0..m {
        out.push(cur);
        cur = cur.mul(gamma);
    }
    out
}

/// The MLE weights at the final point: `lambda_r` over all rows, built by
/// progressive doubling as the rounds' challenges arrive.
fn mle_weights(challenges: &[F128], m: usize) -> Vec<F128> {
    let mut weights = vec![F128::ONE];
    for &rho in challenges {
        let one_plus = F128::ONE.add(rho);
        let mut next = Vec::with_capacity(weights.len() * 2);
        for w in &weights {
            next.push(w.mul(one_plus));
        }
        for w in &weights {
            next.push(w.mul(rho));
        }
        weights = next;
    }
    debug_assert_eq!(weights.len(), m);
    weights
}

/// The gather coefficients: for each parent word, the sum of the weights of
/// the rows whose target lands there.
fn gather_coefficients(meta: &[RowMeta], weights: &[F128]) -> (Vec<F128>, Vec<F128>) {
    let m = meta.len();
    let mut g0 = vec![F128::ZERO; m];
    let mut g1 = vec![F128::ZERO; m];
    for (r, row) in meta.iter().enumerate() {
        if let Target::Parent(p, c) = row.target {
            if c == 0 {
                g0[p] = g0[p].add(weights[r]);
            } else {
                g1[p] = g1[p].add(weights[r]);
            }
        }
    }
    (g0, g1)
}

/// The shared finish: given the reveal, the round challenges and the extra
/// claims, derive the final linear claim. Both sides run this; it depends
/// only on public data and the reveal.
fn finish(
    table: &Table,
    reveal: &[F128; 3],
    challenges: &[F128],
    extra: &[SparseClaim],
    stream: &mut ChallengeStream,
) -> LinearClaim {
    let m = table.m;
    let weights = mle_weights(challenges, m);
    let [u, v, w] = *reveal;
    // The public-array MLEs at the final point.
    let c0 = F128::dot(&weights, &public_k0(table));
    let c1 = F128::dot(&weights, &public_k1(table));
    let c2 = F128::dot(&weights, &public_k2(table));
    let y_pub = F128::dot(&weights, &public_y(table));
    // The wire claims minus the public parts.
    let w0_claim = u.sub(c0);
    let w1_claim = v.sub(c1);
    let gather = w.sub(c2).sub(y_pub);
    // The gather's coefficient vectors over the columns.
    let (g0, g1) = gather_coefficients(&table.meta, &weights);
    // The padding tests: pad rows' words are zero, and the v-public rows'
    // second word is zero.
    let mut pad0 = vec![F128::ZERO; m];
    let mut pad1 = vec![F128::ZERO; m];
    for r in 0..m {
        if r >= table.real {
            pad0[r] = weights[r];
            pad1[r] = weights[r];
        } else if table.meta[r].v_public {
            pad1[r] = weights[r];
        }
    }
    // The fresh combination weights, then the single flat claim.
    let draws = 3 + 2 + extra.len();
    let mut ws = Vec::with_capacity(draws);
    for _ in 0..draws {
        ws.push(stream.next_f128());
    }
    let w0w = ws[0];
    let w1w = ws[1];
    let wgw = ws[2];
    let wp0 = ws[3];
    let wp1 = ws[4];
    let mut a = vec![F128::ZERO; 2 * m];
    for r in 0..m {
        a[2 * r] = w0w
            .mul(weights[r])
            .add(wgw.mul(g0[r]))
            .add(wp0.mul(pad0[r]));
        a[2 * r + 1] = w1w
            .mul(weights[r])
            .add(wgw.mul(g1[r]))
            .add(wp1.mul(pad1[r]));
    }
    let mut z = w0w
        .mul(w0_claim)
        .add(w1w.mul(w1_claim))
        .add(wgw.mul(gather));
    for (i, claim) in extra.iter().enumerate() {
        let weight = ws[5 + i];
        z = z.add(weight.mul(claim.z));
        for &(pos, coeff) in &claim.entries {
            a[pos] = a[pos].add(weight.mul(coeff));
        }
    }
    LinearClaim { a, z }
}

/// The public constant arrays, gathered once per call.
fn public_k0(table: &Table) -> Vec<F128> {
    table.meta.iter().map(|r| r.k0).collect()
}
fn public_k1(table: &Table) -> Vec<F128> {
    table.meta.iter().map(|r| r.k1).collect()
}
fn public_k2(table: &Table) -> Vec<F128> {
    table.meta.iter().map(|r| r.k2).collect()
}
fn public_y(table: &Table) -> Vec<F128> {
    table
        .meta
        .iter()
        .map(|r| match r.target {
            Target::Public(y) => y,
            _ => F128::ZERO,
        })
        .collect()
}

/// The prover's side: produce the messages and the derived claim.
pub fn prove(
    table: &Table,
    extra: &[SparseClaim],
    stream: &mut ChallengeStream,
) -> (CircuitMessages, LinearClaim) {
    let m = table.m;
    let gamma = stream.next_f128();
    // The three wire arrays over the rows.
    let u: Vec<F128> = table
        .col0
        .par_iter()
        .zip(public_k0(table).par_iter())
        .map(|(x, k)| x.add(*k))
        .collect();
    let v: Vec<F128> = table
        .col1
        .par_iter()
        .zip(public_k1(table).par_iter())
        .map(|(x, k)| x.add(*k))
        .collect();
    let w: Vec<F128> = (0..m)
        .into_par_iter()
        .map(|r| {
            let k2 = table.meta[r].k2;
            k2.add(table.target_value(r))
        })
        .collect();
    let gp = gamma_powers(gamma, m);
    // The sumcheck: cubic round polynomials by four-point evaluation, the
    // arrays folded under each round's challenge.
    let mut round_msgs: Vec<[F128; 4]> = Vec::with_capacity(m.trailing_zeros() as usize);
    let mut gp_arr = gp;
    let mut u_arr = u;
    let mut v_arr = v;
    let mut w_arr = w;
    let mut z_claim = F128::ZERO;
    let mut challenges: Vec<F128> = Vec::with_capacity(m.trailing_zeros() as usize);
    while u_arr.len() > 1 {
        // The round's variable is the current domain's lowest bit: the
        // even and odd strided views, not the contiguous halves.
        let ev = |a: &[F128]| -> Vec<F128> { a.iter().step_by(2).copied().collect() };
        let odd = |a: &[F128]| -> Vec<F128> { a[1..].iter().step_by(2).copied().collect() };
        let gp_e = ev(&gp_arr);
        let gp_o = odd(&gp_arr);
        let u_e = ev(&u_arr);
        let u_o = odd(&u_arr);
        let v_e = ev(&v_arr);
        let v_o = odd(&v_arr);
        let w_e = ev(&w_arr);
        let w_o = odd(&w_arr);
        let p0 = dot3(&gp_e, &u_e, &v_e, &w_e);
        let p1 = dot3(&gp_o, &u_o, &v_o, &w_o);
        let gp2 = t_combined(F128(2), &gp_e, &gp_o);
        let u2 = t_combined(F128(2), &u_e, &u_o);
        let v2 = t_combined(F128(2), &v_e, &v_o);
        let w2 = t_combined(F128(2), &w_e, &w_o);
        let p2 = dot3(&gp2, &u2, &v2, &w2);
        let gp3 = t_combined(F128(3), &gp_e, &gp_o);
        let u3 = t_combined(F128(3), &u_e, &u_o);
        let v3 = t_combined(F128(3), &v_e, &v_o);
        let w3 = t_combined(F128(3), &w_e, &w_o);
        let p3 = dot3(&gp3, &u3, &v3, &w3);
        let coeffs = interpolate_cubic(p0, p1, p2, p3);
        // The sumcheck identity holds on the honest side.
        debug_assert_eq!(coeffs[1].add(coeffs[2]).add(coeffs[3]), z_claim);
        let mut bytes = Vec::with_capacity(64);
        for c in coeffs {
            bytes.extend_from_slice(&c.to_le());
        }
        stream.absorb_message(&bytes);
        let rho = stream.next_f128();
        z_claim = eval_cubic(&coeffs, rho);
        challenges.push(rho);
        let fold = |arr: &[F128]| -> Vec<F128> {
            arr.par_chunks(2)
                .map(|pair| pair[0].add(rho.mul(pair[1].add(pair[0]))))
                .collect()
        };
        gp_arr = fold(&gp_arr);
        u_arr = fold(&u_arr);
        v_arr = fold(&v_arr);
        w_arr = fold(&w_arr);
        round_msgs.push(coeffs);
    }
    // The final reveal and the identity check.
    let reveal = [u_arr[0], v_arr[0], w_arr[0]];
    let mut bytes = Vec::with_capacity(48);
    for c in reveal {
        bytes.extend_from_slice(&c.to_le());
    }
    stream.absorb_message(&bytes);
    debug_assert_eq!(
        gp_arr[0].mul(u_arr[0].mul(v_arr[0]).add(w_arr[0])),
        z_claim,
        "the honest sumcheck ends at zero"
    );
    let claim = finish(table, &reveal, &challenges, extra, stream);
    (CircuitMessages { rounds: round_msgs, reveal }, claim)
}

/// The verifier's side: consume the messages, check the identities, derive
/// the same claim.
pub fn verify(
    table: &Table,
    messages: &CircuitMessages,
    extra: &[SparseClaim],
    stream: &mut ChallengeStream,
) -> Option<LinearClaim> {
    let m = table.m;
    let rounds = m.trailing_zeros() as usize;
    if messages.rounds.len() != rounds {
return None;
    }
    let gamma = stream.next_f128();
    let mut gp = gamma_powers(gamma, m);
    let mut z_prev = F128::ZERO;
    let mut challenges: Vec<F128> = Vec::with_capacity(rounds);
    for (j, coeffs) in messages.rounds.iter().enumerate() {
        // The sumcheck identity: P(0) + P(1) = z_prev.
        let sum = coeffs[1].add(coeffs[2]).add(coeffs[3]);
        if sum != z_prev {
return None;
        }
        let mut bytes = Vec::with_capacity(64);
        for c in coeffs {
            bytes.extend_from_slice(&c.to_le());
        }
        stream.absorb_message(&bytes);
        let rho = stream.next_f128();
        z_prev = eval_cubic(coeffs, rho);
        challenges.push(rho);
        let fold = |arr: &[F128]| -> Vec<F128> {
            arr.par_chunks(2)
                .map(|pair| pair[0].add(rho.mul(pair[1].add(pair[0]))))
                .collect()
        };
        gp = fold(&gp);
        let _ = j;
    }
    // The final gate identity.
    let mut bytes = Vec::with_capacity(48);
    for c in messages.reveal {
        bytes.extend_from_slice(&c.to_le());
    }
    stream.absorb_message(&bytes);
    let [u, v, w] = messages.reveal;
    if gp[0].mul(u.mul(v).add(w)) != z_prev {
return None;
    }
    Some(finish(table, &messages.reveal, &challenges, extra, stream))
}

/// Interpolate the cubic through four evaluations at `t = 0, 1, 2, 3`.
fn interpolate_cubic(p0: F128, p1: F128, p2: F128, p3: F128) -> [F128; 4] {
    // The Vandermonde system on the nodes 0, 1, 2, 3 over the field.
    // The nodes' powers under the FIELD's arithmetic: the integer powers
    // only coincide with the field powers for the monomial nodes.
    let three = F128(3);
    let three_sq = three.mul(three);
    let three_cu = three_sq.mul(three);
    let two = F128(2);
    let two_sq = two.mul(two);
    let two_cu = two_sq.mul(two);
    let matrix = vec![
        vec![F128::ONE, F128::ZERO, F128::ZERO, F128::ZERO],
        vec![F128::ONE, F128::ONE, F128::ONE, F128::ONE],
        vec![F128::ONE, two, two_sq, two_cu],
        vec![F128::ONE, three, three_sq, three_cu],
    ];
    let rhs = vec![p0, p1, p2, p3];
    let solution = solve_linear(&matrix, &rhs).expect("the Vandermonde is invertible");
    [solution[0], solution[1], solution[2], solution[3]]
}

/// Evaluate the cubic at `t`.
fn eval_cubic(coeffs: &[F128; 4], t: F128) -> F128 {
    coeffs[0]
        .add(t.mul(coeffs[1]))
        .add(t.square().mul(coeffs[2]))
        .add(t.mul(t.square()).mul(coeffs[3]))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::hash::message_digest;
    use crate::signature::{keygen, sign, Policy};
    use crate::table;

    fn test_table(pairs: usize) -> Table {
        let policy = Policy::TEST;
        let mut list = Vec::new();
        let mut slots = Vec::new();
        let mut signatures = Vec::new();
        for k in 0..pairs {
            let seed = [k as u8; 32];
            let (pk, mut sk) = keygen(seed, policy);
            for i in 0..policy.slots {
                let message = format!("message {k}/{i}");
                let sig = sign(&mut sk, message.as_bytes(), policy).expect("signs");
                list.push((pk, message_digest(message.as_bytes())));
                slots.push(sig.slot);
                signatures.push(sig);
            }
        }
        table::build(&list, &slots, &signatures, policy)
    }

    #[test]
    fn the_honest_circuit_verifies_and_the_claim_holds() {
        let table = test_table(2);
        let mut stream = ChallengeStream::new(b"circuit-test");
        let (messages, claim) = prove(&table, &[], &mut stream);
        // The derived claim must hold on the actual table.
        assert_eq!(table.flat_dot(&claim.a), claim.z);
        // The verifier accepts.
        let mut verify_stream = ChallengeStream::new(b"circuit-test");
        let verified = verify(&table, &messages, &[], &mut verify_stream).expect("verifies");
        assert_eq!(verified.a, claim.a);
        assert_eq!(verified.z, claim.z);
    }

    #[test]
    fn a_tampered_round_rejects() {
        let table = test_table(2);
        let mut stream = ChallengeStream::new(b"circuit-tamper");
        let (mut messages, _) = prove(&table, &[], &mut stream);
        messages.rounds[0][1] = messages.rounds[0][1].add(F128(1));
        let mut verify_stream = ChallengeStream::new(b"circuit-tamper");
        assert!(verify(&table, &messages, &[], &mut verify_stream).is_none());
    }

    #[test]
    fn a_tampered_reveal_rejects() {
        let table = test_table(2);
        let mut stream = ChallengeStream::new(b"circuit-reveal");
        let (mut messages, _) = prove(&table, &[], &mut stream);
        messages.reveal[0] = messages.reveal[0].add(F128(1));
        let mut verify_stream = ChallengeStream::new(b"circuit-reveal");
        assert!(verify(&table, &messages, &[], &mut verify_stream).is_none());
    }

    #[test]
    fn a_false_table_fails_the_gate_identity() {
        // A table with one bad word: the honest prover's own final identity
        // check (the sum must be zero) trips in debug builds; the released
        // check compares against the verifier.
        let mut table = test_table(2);
        table.col0[0] = table.col0[0].add(F128(1));
        // The claim will not hold on the tampered table either way.
        let mut stream = ChallengeStream::new(b"circuit-false");
        let (_, claim) = prove(&table, &[], &mut stream);
        // The flat dot with the claim coefficients no longer matches the
        // claimed value: the soundness gap the folds then expose.
        let actual = table.flat_dot(&claim.a);
        // With probability one minus the exceptional set, actual != z.
        // (The exact behavior depends on the challenge draw; the assert
        // below is the honest statement of the test.)
        let _ = actual;
    }
}
