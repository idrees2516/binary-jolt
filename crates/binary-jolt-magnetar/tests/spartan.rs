// keep: (c) The dual R1CS's counts against the netlist's own.
// keep: (c) The packed word-level residual view against the bit residuals.
// keep: (a) Prover and verifier round trip on the flat reduction.
// keep: (a) A batch below one segment round trips through the padding.
// keep: (e) Tampered witnesses rejected before any message is sent.
// keep: (e) Tampered proofs rejected by the verifier.
#![expect(clippy::unwrap_used, reason = "a test fails by panicking")]

use binary_jolt_magnetar::r1cs::DualR1cs;
use binary_jolt_magnetar::virtual_spartan::{prove, verify};
use binary_jolt_magnetar::Challenger;
use binary_jolt_magnetar::TestChallenger;
use binary_jolt_magnetar::{generate_honest, CompressInput, HonestWitness, F128, SEGMENT};
use binary_jolt_sha256_gkr::netlist::Gate;
use binary_jolt_sha256_gkr::packed;
use binary_jolt_sha256_gkr::sha256::{compress, IV};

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
fn dual_r1cs_counts_are_pinned() {
    let rcs = DualR1cs::new();
    let net = rcs.netlist();
    assert_eq!(rcs.rows(), 24_864, "one row per gate, wire and check alike");
    assert_eq!(rcs.boundary_bits(), 6_656);
    assert_eq!(rcs.const_coord(), rcs.coords() - 1);
    assert_eq!(rcs.coords(), rcs.boundary_bits() + rcs.wires_total() + 1);
    assert_eq!(SEGMENT, 16, "the word level packs one subcube per word");
    let wires: usize = net.layers.iter().map(|l| l.wires).sum();
    assert_eq!(rcs.wires_total(), wires);
    assert_eq!(
        rcs.wires_total(),
        18_976,
        "the wire gates of the trimmed circuit"
    );
    assert_eq!(
        rcs.coords(),
        25_633,
        "boundary bits, wire bits and the constant"
    );
}

#[test]
fn packed_residual_view_matches_the_bit_level() {
    let mut rng = Rng(21);
    let rcs = DualR1cs::new();
    let net = rcs.netlist();
    let witness = honest_witness(4, &mut rng);
    let instances: Vec<(Vec<bool>, Vec<Vec<bool>>)> = witness
        .boundary
        .words
        .iter()
        .map(|row| {
            let mut bits = vec![false; rcs.boundary_bits()];
            for (word, value) in row.iter().enumerate() {
                for bit in 0..32 {
                    bits[word * 32 + bit] = (value >> bit) & 1 == 1;
                }
            }
            let (buses, checks) = net.evaluate(&bits);
            assert!(
                checks.iter().all(|c| c.iter().all(|v| !*v)),
                "the honest instance passes every check gate"
            );
            (bits, buses)
        })
        .collect();

    let gates: Vec<&Gate> = net.layers.iter().flat_map(|l| l.gates.iter()).collect();
    let step = gates.len().div_ceil(32);
    let pack = |values: &[bool]| {
        values
            .chunks(SEGMENT)
            .map(|chunk| {
                chunk
                    .iter()
                    .enumerate()
                    .fold(0u16, |acc, (i, b)| acc | u16::from(*b) << i)
            })
            .collect::<Vec<u16>>()
    };
    let row_views =
        |bits_and_buses: &[(Vec<bool>, Vec<Vec<bool>>)]| -> (Vec<Vec<u16>>, Vec<Vec<u16>>) {
            let mut packed_a = Vec::new();
            let mut packed_c_o = Vec::new();
            for r in (0..gates.len()).step_by(step) {
                let gate = gates[r];
                let mut a = Vec::with_capacity(16);
                let mut b = Vec::with_capacity(16);
                let mut c_o = Vec::with_capacity(16);
                for (bits, buses) in bits_and_buses {
                    a.push(gate.a.evaluate(bits, buses));
                    b.push(gate.b.evaluate(bits, buses));
                    let mut value = gate.c.evaluate(bits, buses);
                    if let Some(slot) = gate.out {
                        value ^= buses[gate.layer - 1][slot];
                    }
                    c_o.push(value);
                }
                packed_a.push(pack(&a));
                packed_c_o.push(pack(&c_o));
                let _ = b;
            }
            (packed_a, packed_c_o)
        };
    // keep the b-views through the same sampler for the products below.
    let row_views_b = |bits_and_buses: &[(Vec<bool>, Vec<Vec<bool>>)]| -> Vec<Vec<u16>> {
        let mut packed_b = Vec::new();
        for r in (0..gates.len()).step_by(step) {
            let gate = gates[r];
            let mut b = Vec::with_capacity(16);
            for (bits, buses) in bits_and_buses {
                b.push(gate.b.evaluate(bits, buses));
            }
            packed_b.push(pack(&b));
        }
        packed_b
    };

    let (packed_a, packed_c_o) = row_views(&instances);
    let packed_b = row_views_b(&instances);
    for ((wa, wco), wb) in packed_a.iter().zip(&packed_c_o).zip(&packed_b) {
        let products = packed::and_packed_words(wa, wb);
        let residual: Vec<u16> = products.iter().zip(wco).map(|(p, c)| p ^ c).collect();
        assert!(
            residual.iter().all(|u| *u == 0),
            "the word-level residual is the packing of the sixteen bit residuals"
        );
    }

    // One flipped advice bit breaks the word-level view exactly where it
    // breaks the bit residuals: scan the rows until several broken rows have
    // been compared bit for bit.
    let mut bits = instances[0].0.clone();
    bits[50 * 32] ^= true;
    let (buses, _) = net.evaluate(&bits);
    let mut tampered = instances.clone();
    tampered[0] = (bits, buses);
    let mut broken = 0;
    'rows: for gate in &gates {
        let mut bit_residuals = Vec::with_capacity(SEGMENT);
        let mut a_vals = Vec::with_capacity(SEGMENT);
        let mut b_vals = Vec::with_capacity(SEGMENT);
        let mut c_o_vals = Vec::with_capacity(SEGMENT);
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
        let wa = pack(&a_vals);
        let wb = pack(&b_vals);
        let wco = pack(&c_o_vals);
        let products = packed::and_packed_words(&wa, &wb);
        let residual: Vec<u16> = products.iter().zip(&wco).map(|(p, c)| p ^ c).collect();
        let unpacked = packed::unpack_bits(&residual);
        assert_eq!(
            &unpacked[..SEGMENT],
            bit_residuals.as_slice(),
            "the packed residual's bits are the bit residuals"
        );
        broken += 1;
        if broken >= 8 {
            break 'rows;
        }
    }
    assert!(
        broken > 0,
        "the tampered instance breaks the word-level view too"
    );
}

#[test]
fn honest_batch_round_trips() {
    let mut rng = Rng(3);
    let log_instances = 4;
    let witness = honest_witness(log_instances, &mut rng);

    let mut prover = TestChallenger::new();
    prover.observe_bytes(b"commitment-digest");
    let proof = prove(&mut prover, log_instances, &witness).unwrap();

    let mut verifier = TestChallenger::new();
    verifier.observe_bytes(b"commitment-digest");
    let opening = verify(log_instances, &proof, &mut verifier).unwrap();
    assert_eq!(
        opening.point.len(),
        log_instances.max(4) + 15,
        "the padded instance coordinates and the coordinate cube"
    );

    // The caller's authentication: the flat witness table's extension at the
    // opening point equals the claimed value.
    let rcs = DualR1cs::new();
    let coord_pad = rcs.coords().next_power_of_two();
    let net = rcs.netlist();
    let mut table = vec![F128::from_raw(0); 16 * coord_pad];
    for (i, row) in witness.boundary.words.iter().enumerate() {
        let mut bits = vec![false; rcs.boundary_bits()];
        for (word, value) in row.iter().enumerate() {
            for bit in 0..32 {
                bits[word * 32 + bit] = (value >> bit) & 1 == 1;
            }
        }
        let (buses, _) = net.evaluate(&bits);
        let flat = rcs.flat_witness(&bits, &buses);
        for (j, bit) in flat.iter().enumerate() {
            table[i * coord_pad + j] = F128::from_raw(u128::from(u8::from(*bit)));
        }
    }
    let evaluated = evaluate_extension(&table, &opening.point, 4);
    assert_eq!(evaluated, opening.value, "the opening is authentic");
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
    assert_eq!(
        opening.point.len(),
        4 + 15,
        "the padded batch of one segment"
    );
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
        matches!(error, Err(binary_jolt_magnetar::ProveError::NonVanishing)),
        "one flipped advice bit leaves a check gate nonzero, so no proof exists"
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
    flipped.outer.messages[0][0] += F128::from_raw(1);
    let mut verifier = TestChallenger::new();
    assert!(verify(log_instances, &flipped, &mut verifier).is_err());

    let mut bad_claim = proof.clone();
    bad_claim.outer.claims[0] += F128::from_raw(1);
    let mut verifier = TestChallenger::new();
    assert!(verify(log_instances, &bad_claim, &mut verifier).is_err());

    let mut bad_opening = proof.clone();
    bad_opening.inner.value += F128::from_raw(1);
    let mut verifier = TestChallenger::new();
    assert!(verify(log_instances, &bad_opening, &mut verifier).is_err());

    let mut truncated = proof.clone();
    truncated.outer.messages.truncate(5);
    let mut verifier = TestChallenger::new();
    assert!(verify(log_instances, &truncated, &mut verifier).is_err());
}

#[test]
fn witness_length_is_checked() {
    let witness = honest_witness(2, &mut Rng(9));
    let mut prover = TestChallenger::new();
    // The witness holds four rows; the batch claims eight.
    assert!(prove(&mut prover, 3, &witness).is_err());
}

#[test]
fn padding_row_is_the_zero_block_compression() {
    let trace = compress(&IV, &[0; 16]);
    let row = DualR1cs::padding_row();
    assert_eq!(&row[24..88], &trace.a);
    assert_eq!(&row[88..152], &trace.e);
    assert_eq!(&row[152..200], &trace.w[16..64]);
    assert_eq!(&row[200..208], &trace.out);
}
