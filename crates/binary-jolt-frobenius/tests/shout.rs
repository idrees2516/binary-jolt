// keep: (c) The Frobenius identities on random pairs, exact.
// keep: (c) The twist's diagonal against direct power computation.
// keep: (c) The packed residual against the bit residuals, bit for bit.
// keep: (a) Prover and verifier round trip on the shouted fold.
// keep: (a) A batch below one segment round trips through the padding.
// keep: (e) Tampered witnesses rejected before any message is sent.
// keep: (e) Tampered proofs rejected by the verifier.
#![expect(clippy::unwrap_used, reason = "a test fails by panicking")]

use binary_jolt_frobenius::frobenius::{frobenius, orbit};
use binary_jolt_frobenius::shout::{prove, verify};
use binary_jolt_frobenius::twist::{twist_at, twist_table};
use binary_jolt_frobenius::{generate_honest, CompressInput, HonestWitness, F128, FOLD_POWERS};
use binary_jolt_frobenius::{Challenger, TestChallenger};
use binary_jolt_sha256_gkr::packed;

/// A tiny deterministic generator for test inputs.
struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self
            .0
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        self.0 ^ self.0 >> 31
    }

    fn field(&mut self) -> F128 {
        F128::from_raw(
            u128::from(self.next()) << 64 | u128::from(self.next()) | u128::from(self.next() % 8),
        )
    }

    fn words(&mut self, count: usize) -> Vec<u32> {
        (0..count).map(|_| self.next() as u32).collect()
    }

    fn compress_input(&mut self) -> CompressInput {
        CompressInput {
            cv: self.words(8).try_into().unwrap(),
            block: self.words(16).try_into().unwrap(),
        }
    }
}

/// The multilinear extension of a table at a point whose first `skip`
/// coordinates cover the high bits of the index.
fn evaluate_extension(table: &[F128], point: &[F128], skip: usize) -> F128 {
    let mut folded = table.to_vec();
    for r in &point[skip..] {
        folded = fold(&folded, *r);
    }
    for r in &point[..skip] {
        folded = fold(&folded, *r);
    }
    assert_eq!(folded.len(), 1);
    folded[0]
}

fn fold(table: &[F128], r: F128) -> Vec<F128> {
    table
        .chunks(2)
        .map(|pair| pair[0] + r * (pair[0] + pair[1]))
        .collect()
}

fn honest_witness(log: usize, rng: &mut Rng) -> HonestWitness {
    let inputs: Vec<CompressInput> = (0..(1usize << log)).map(|_| rng.compress_input()).collect();
    generate_honest(log, &inputs).unwrap()
}

#[test]
fn frobenius_identities_are_exact() {
    let mut rng = Rng(1);
    for _ in 0..64 {
        let x = rng.field();
        let y = rng.field();
        for k in 0..FOLD_POWERS {
            // Additive: (x + y)^{2^k} = x^{2^k} + y^{2^k}.
            assert_eq!(
                frobenius(x + y, k),
                frobenius(x, k) + frobenius(y, k),
                "the additive identity, k = {k}"
            );
            // Multiplicative: (x · y)^{2^k} = x^{2^k} · y^{2^k}.
            assert_eq!(
                frobenius(x * y, k),
                frobenius(x, k) * frobenius(y, k),
                "the multiplicative identity, k = {k}"
            );
        }
    }
    // The orbit: σ_0 is the identity and σ_{k+1} = σ_1 ∘ σ_k.
    let beta = rng.field();
    let powers = orbit(&beta, FOLD_POWERS);
    assert_eq!(powers[0], beta, "σ_0 is the identity");
    for k in 1..FOLD_POWERS {
        assert_eq!(powers[k], frobenius(powers[k - 1], 1));
    }
}

#[test]
fn twist_diagonal_is_the_power_of_the_index() {
    let mut rng = Rng(2);
    let beta = rng.field();
    let vars = 8;
    let table = twist_table(&beta, vars);
    assert_eq!(table.len(), 1 << vars);
    for _ in 0..64 {
        let index = (rng.next() as usize) % (1 << vars);
        // Direct power computation: β^idx by repeated multiplication.
        let mut expected = F128::from_raw(1);
        let mut acc = beta;
        let mut rest = index;
        for _ in 0..vars {
            if rest & 1 == 1 {
                expected *= acc;
            }
            acc = acc * acc;
            rest >>= 1;
        }
        assert_eq!(
            table[index], expected,
            "the twist's diagonal entry is the power of the index"
        );
        assert_eq!(twist_at(&beta, index), expected);
    }
    // The orbit-keyed view: the diagonal is the Frobenius orbit of β.
    assert_eq!(twist_at(&beta, 1), frobenius(beta, 0));
    assert_eq!(twist_at(&beta, 2), frobenius(beta, 1));
    assert_eq!(twist_at(&beta, 4), frobenius(beta, 2));
}

#[test]
fn packed_residual_is_the_packing_of_the_bit_residuals() {
    let mut rng = Rng(3);
    let witness = honest_witness(4, &mut rng);
    let net = binary_jolt_sha256_gkr::sha256::netlist();
    let instances: Vec<(Vec<bool>, Vec<Vec<bool>>)> = witness
        .boundary
        .words
        .iter()
        .map(|row| {
            let bits = row
                .iter()
                .flat_map(|word| (0..32).map(move |bit| word >> bit & 1 == 1))
                .collect::<Vec<bool>>();
            let (buses, _) = net.evaluate(&bits);
            (bits, buses)
        })
        .collect();

    // One flipped advice bit: the packed residual's bits are the bit
    // residuals, bit for bit, through the segment's cells.
    let mut bits = instances[0].0.clone();
    bits[50 * 32] ^= true;
    let (buses, _) = net.evaluate(&bits);
    let mut tampered = instances.clone();
    tampered[0] = (bits, buses);

    let gates: Vec<_> = net.layers.iter().flat_map(|l| l.gates.iter()).collect();
    let mut broken = 0;
    'rows: for gate in &gates {
        let mut bit_residuals = Vec::with_capacity(16);
        let mut a_vals = Vec::with_capacity(16);
        let mut b_vals = Vec::with_capacity(16);
        let mut c_o_vals = Vec::with_capacity(16);
        for (bits, buses) in &tampered {
            let a = gate.a.evaluate(bits, buses);
            let b = gate.b.evaluate(bits, buses);
            let mut c_o = gate.c.evaluate(bits, buses);
            if let Some(slot) = gate.out {
                c_o ^= buses[gate.layer - 1][slot];
            }
            bit_residuals.push(a & b != c_o);
            a_vals.push(a);
            b_vals.push(b);
            c_o_vals.push(c_o);
        }
        if !bit_residuals.iter().any(|v| *v) {
            continue;
        }
        let pack = |values: &[bool]| {
            values
                .chunks(16)
                .map(|chunk| {
                    chunk
                        .iter()
                        .enumerate()
                        .fold(0u16, |acc, (i, bit)| acc | u16::from(*bit) << i)
                })
                .collect::<Vec<u16>>()
        };
        let wa = pack(&a_vals);
        let wb = pack(&b_vals);
        let wco = pack(&c_o_vals);
        let products = packed::and_packed_words(&wa, &wb);
        let residual: Vec<u16> = products.iter().zip(wco).map(|(p, c)| p ^ c).collect();
        let unpacked = packed::unpack_bits(&residual);
        assert_eq!(
            &unpacked[..16],
            bit_residuals.as_slice(),
            "the packed residual's bits are the bit residuals"
        );
        broken += 1;
        if broken >= 8 {
            break 'rows;
        }
    }
    assert!(broken > 0, "the tampered instance breaks the packed view");
}

#[test]
fn honest_batch_round_trips() {
    let mut rng = Rng(4);
    let log_instances = 4;
    let witness = honest_witness(log_instances, &mut rng);

    let mut prover = TestChallenger::new();
    prover.observe_bytes(b"commitment-digest");
    let proof = prove(&mut prover, log_instances, &witness).unwrap();

    let mut verifier = TestChallenger::new();
    verifier.observe_bytes(b"commitment-digest");
    let opening = verify(log_instances, &proof, &mut verifier).unwrap();
    // The word level's cube: one segment of the padded batch, the row cube.
    assert_eq!(opening.point.len(), 15, "the row cube's variables alone");

    // The caller's authentication: the folded value and the packed claims
    // against the word-level view the witness defines.
    let net = binary_jolt_sha256_gkr::sha256::netlist();
    let rows_pad = 32_768usize;
    let instances: Vec<(Vec<bool>, Vec<Vec<bool>>)> = witness
        .boundary
        .words
        .iter()
        .map(|row| {
            let bits = row
                .iter()
                .flat_map(|word| (0..32).map(move |bit| word >> bit & 1 == 1))
                .collect::<Vec<bool>>();
            let (buses, _) = net.evaluate(&bits);
            (bits, buses)
        })
        .collect();
    let mut a_bits = vec![false; 16 * rows_pad];
    let mut b_bits = vec![false; 16 * rows_pad];
    let mut c_bits = vec![false; 16 * rows_pad];
    let mut row_base = 0;
    for (l, layer) in net.layers.iter().enumerate() {
        for (g, gate) in layer.gates.iter().enumerate() {
            let r = row_base + g;
            for (i, (bits, buses)) in instances.iter().enumerate() {
                let before = &buses[..l];
                a_bits[i * rows_pad + r] = gate.a.evaluate(bits, before);
                b_bits[i * rows_pad + r] = gate.b.evaluate(bits, before);
                c_bits[i * rows_pad + r] =
                    gate.c.evaluate(bits, before) ^ gate.out.is_some_and(|slot| buses[l][slot]);
            }
        }
        row_base += layer.gates.len();
    }
    let pack_column = |bits: &[bool]| -> Vec<F128> {
        (0..rows_pad)
            .map(|r| {
                let cell: Vec<bool> = (0..16).map(|j| bits[j * rows_pad + r]).collect();
                F128::from_raw(u128::from(packed::pack_bits(&cell)[0]))
            })
            .collect()
    };
    let p_a = pack_column(&a_bits);
    let p_b = pack_column(&b_bits);
    let p_c = pack_column(&c_bits);
    let a_claim = evaluate_extension(&p_a, &opening.point, 0);
    let b_claim = evaluate_extension(&p_b, &opening.point, 0);
    let c_claim = evaluate_extension(&p_c, &opening.point, 0);
    assert_eq!(
        opening.packed_claims,
        [a_claim, b_claim, c_claim],
        "the packed claims are authentic"
    );
    // The folded value: the residual vanishes, so the folded table's
    // evaluation is zero.
    assert_eq!(opening.value, F128::from_raw(0));
}

#[test]
fn batch_below_a_segment_round_trips() {
    let mut rng = Rng(6);
    let log_instances = 2;
    let witness = honest_witness(log_instances, &mut rng);
    let mut prover = TestChallenger::new();
    let proof = prove(&mut prover, log_instances, &witness).unwrap();
    let mut verifier = TestChallenger::new();
    let opening = verify(log_instances, &proof, &mut verifier).unwrap();
    assert_eq!(opening.point.len(), 15, "the padded batch of one segment");
    assert_eq!(opening.gammas.len(), FOLD_POWERS);
}

#[test]
fn tampered_witness_is_rejected() {
    let mut rng = Rng(7);
    let log_instances = 4;
    let mut witness = honest_witness(log_instances, &mut rng);
    witness.boundary.words[0][50] ^= 1;
    let mut prover = TestChallenger::new();
    let error = prove(&mut prover, log_instances, &witness);
    assert!(
        matches!(error, Err(binary_jolt_frobenius::ProveError::NonVanishing)),
        "one flipped advice bit leaves the packed residual nonzero, so no proof exists"
    );
}

#[test]
fn tampered_proofs_are_rejected() {
    let mut rng = Rng(5);
    let log_instances = 4;
    let witness = honest_witness(log_instances, &mut rng);
    let mut prover = TestChallenger::new();
    let proof = prove(&mut prover, log_instances, &witness).unwrap();

    let mut flipped = proof.clone();
    flipped.messages[0][0] += F128::from_raw(1);
    let mut verifier = TestChallenger::new();
    assert!(verify(log_instances, &flipped, &mut verifier).is_err());

    let mut bad_value = proof.clone();
    bad_value.folded_value += F128::from_raw(1);
    let mut verifier = TestChallenger::new();
    assert!(verify(log_instances, &bad_value, &mut verifier).is_err());

    let mut truncated = proof.clone();
    truncated.messages.truncate(5);
    let mut verifier = TestChallenger::new();
    assert!(verify(log_instances, &truncated, &mut verifier).is_err());
}

#[test]
fn witness_length_is_checked() {
    let witness = honest_witness(2, &mut Rng(9));
    let mut prover = TestChallenger::new();
    assert!(prove(&mut prover, 3, &witness).is_err());
}
