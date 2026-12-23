// keep: (c) The negacyclic NTT's ring homomorphism against the direct
// keep: convolution.
// keep: (c) The generated statements verify in the clear, and a tampered
// keep: one does not.
// keep: (c) The honest row's sections against the trace.
// keep: (e) Tampered advice rejected by the netlist's checks.
// keep: (a) Prover and verifier round trip on the full reduction.
// keep: (e) Tampered proofs rejected by the verifier.

#![expect(clippy::unwrap_used, reason = "a test fails by panicking")]

use binary_jolt_falcon_gkr::falcon::{negacyclic_convolution, ntt, trace, Layout};
use binary_jolt_falcon_gkr::{
    generate_honest, netlist_for, prove_for, verify_for, FalconStatement, Generator, F128, Q,
};
use binary_jolt_sha256_gkr::{Challenger, TestChallenger};

/// The row's bits, least significant first.
fn row_bits(row: &[u32]) -> Vec<bool> {
    let mut bits = Vec::new();
    for word in row {
        for bit in 0..32 {
            bits.push((word >> bit) & 1 == 1);
        }
    }
    bits
}

/// The multilinear extension of a table at a point whose first `skip`
/// coordinates fold last.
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

/// A tiny deterministic generator for the tests.
struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self
            .0
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        self.0 ^ self.0 >> 31
    }

    fn poly(&mut self, n: usize) -> Vec<u32> {
        (0..n).map(|_| (self.next() % Q as u64) as u32).collect()
    }
}

#[test]
fn ntt_is_a_ring_homomorphism() {
    let mut rng = Rng(0xfa1c00);
    let log_ring = 4;
    let n = 1 << log_ring;
    let a = rng.poly(n);
    let b = rng.poly(n);
    // The additive homomorphism.
    let sum: Vec<u32> = a.iter().zip(b.iter()).map(|(x, y)| (x + y) % Q).collect();
    let nt_a = ntt(&a, log_ring);
    let nt_b = ntt(&b, log_ring);
    let nt_sum = ntt(&sum, log_ring);
    for i in 0..n {
        assert_eq!((nt_a[i] + nt_b[i]) % Q, nt_sum[i]);
    }
    // The multiplicative homomorphism against the direct convolution.
    let conv = negacyclic_convolution(&a, &b);
    let nt_conv = ntt(&conv, log_ring);
    for i in 0..n {
        assert_eq!(
            (nt_a[i] as u64 * nt_b[i] as u64 % Q as u64) as u32,
            nt_conv[i],
            "pointwise product at {i}"
        );
    }
}

#[test]
fn generated_statements_verify() {
    let mut generator = Generator::new(0x5eed);
    for log_ring in [4usize, 5, 6] {
        let statement = generator.statement(log_ring);
        assert!(
            binary_jolt_falcon_gkr::verify_statement(&statement),
            "an honest statement of 2^{log_ring} coefficients verifies"
        );
        // A tampered half breaks the identity or the norm.
        let mut tampered = statement.clone();
        tampered.s2[0] = (tampered.s2[0] + 1) % Q;
        assert!(
            !binary_jolt_falcon_gkr::verify_statement(&tampered),
            "the tampered statement of 2^{log_ring} coefficients fails"
        );
    }
}

#[test]
fn honest_row_sections_match_the_trace() {
    let mut generator = Generator::new(0x51a9e);
    let log_ring = 4;
    let statement = generator.statement(log_ring);
    let witness = generate_honest(log_ring, 0, &[statement.clone()]).unwrap();
    let row = &witness.boundary.words[0];
    let layout = Layout::new(log_ring);
    let n = layout.n;
    assert_eq!(row.len(), layout.boundary_words());
    let tr = trace(&statement);
    assert_eq!(&row[layout.h()..layout.h() + n], &statement.h);
    assert_eq!(&row[layout.t()..layout.t() + n], &statement.t);
    assert_eq!(&row[layout.s1()..layout.s1() + n], &statement.s1);
    assert_eq!(&row[layout.s2()..layout.s2() + n], &statement.s2);
    assert_eq!(&row[layout.twist(0)..layout.twist(0) + n], &tr.twists[0]);
    assert_eq!(&row[layout.products()..layout.products() + n], &tr.products);
    assert_eq!(row[layout.difference()], tr.difference);
    assert_eq!(
        &row[layout.norm_chain()..layout.norm_chain() + 2 * n],
        &tr.norm_chain
    );
}

#[test]
fn tampered_advice_is_rejected() {
    let mut generator = Generator::new(0xdead);
    let log_ring = 4;
    let statement = generator.statement(log_ring);
    let witness = generate_honest(log_ring, 0, &[statement.clone()]).unwrap();
    let mut row = witness.boundary.words[0].clone();
    let net = netlist_for(log_ring);
    // Flip one bit of a committed NTT layer word.
    row[layout_flip_word(log_ring)] ^= 1;
    let (_, checks) = net.evaluate(&row_bits(&row));
    let failures: usize = checks
        .iter()
        .map(|c| c.iter().filter(|v| **v).count())
        .sum();
    assert!(failures > 0, "one flipped layer bit breaks a check gate");
}

/// A layer word of the default test ring, picked inside the transform.
fn layout_flip_word(log_ring: usize) -> usize {
    let layout = Layout::new(log_ring);
    layout.layer(2, 0) + 3
}

#[test]
fn honest_row_passes_the_netlist_checks() {
    let mut generator = Generator::new(0x9001);
    let log_ring = 4;
    let statement = generator.statement(log_ring);
    let witness = generate_honest(log_ring, 0, &[statement]).unwrap();
    let row = &witness.boundary.words[0];
    let net = netlist_for(log_ring);
    let (buses, checks) = net.evaluate(&row_bits(row));
    let failures: Vec<(usize, usize)> = checks
        .iter()
        .enumerate()
        .flat_map(|(layer, c)| {
            c.iter()
                .enumerate()
                .filter(|(_, v)| **v)
                .map(move |(gate, _)| (layer, gate))
                .collect::<Vec<_>>()
        })
        .collect();
    eprintln!(
        "failures: {} of {}",
        failures.len(),
        checks.iter().map(|c| c.len()).sum::<usize>()
    );
    assert!(failures.is_empty(), "the honest row passes every check");
}

#[test]
fn prover_and_verifier_round_trip() {
    let mut generator = Generator::new(0xc0de);
    let log_ring = 4;
    let log_instances = 2;
    let statements: Vec<FalconStatement> = (0..1 << log_instances)
        .map(|_| generator.statement(log_ring))
        .collect();
    let witness = generate_honest(log_ring, log_instances, &statements).unwrap();
    assert_eq!(witness.boundary.words.len(), 1 << log_instances);

    let mut prover = TestChallenger::new();
    prover.observe_bytes(b"commitment-digest");
    let proof = prove_for(log_ring, &mut prover, log_instances, &witness).unwrap();

    let mut verifier = TestChallenger::new();
    verifier.observe_bytes(b"commitment-digest");
    let opening = verify_for(log_ring, log_instances, &proof, &mut verifier).unwrap();

    // The caller's authentication: the boundary table's extension at the
    // opening point equals the claimed value.
    let net = netlist_for(log_ring);
    let table = witness
        .boundary
        .bit_table(log_instances, net.boundary_pad());
    assert_eq!(opening.point.len(), log_instances + net.boundary_log());
    let evaluated = evaluate_extension(&table, &opening.point, log_instances);
    assert_eq!(evaluated, opening.value, "the opening is authentic");
}

#[test]
fn tampered_proofs_are_rejected() {
    let mut generator = Generator::new(0xfeed);
    let log_ring = 4;
    let log_instances = 1;
    let statements: Vec<FalconStatement> = (0..1 << log_instances)
        .map(|_| generator.statement(log_ring))
        .collect();
    let witness = generate_honest(log_ring, log_instances, &statements).unwrap();
    let mut prover = TestChallenger::new();
    let proof = prove_for(log_ring, &mut prover, log_instances, &witness).unwrap();

    let mut flipped = proof.clone();
    flipped.layers[0].messages[0][0] += F128::from_raw(1);
    let mut verifier = TestChallenger::new();
    assert!(verify_for(log_ring, log_instances, &flipped, &mut verifier).is_err());
}

#[test]
fn netlist_counts() {
    for log_ring in [4usize, 5] {
        let net = netlist_for(log_ring);
        assert_eq!(net.boundary_words, Layout::new(log_ring).boundary_words());
        assert!(net.and_count() > 0);
        eprintln!(
            "log_ring {log_ring}: {} words, {} ANDs, depth {}",
            net.boundary_words,
            net.and_count(),
            net.depth()
        );
    }
}
