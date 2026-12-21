// keep: (a) Prover and verifier round trip on the full reduction.
// keep: (e) Tampered proofs rejected by the verifier.
// keep: (c) Honest boundaries accepted, tampered rows rejected by the netlist.
#![expect(clippy::unwrap_used, reason = "a test fails by panicking")]

use binary_jolt_word_gkr::netlist::{Form, Gate, Layer, Netlist};
use binary_jolt_word_gkr::sumcheck::{prove, verify};
use binary_jolt_word_gkr::{Boundary, Challenger};
use binary_jolt_word_gkr::{TestChallenger, MAX_LOG_INSTANCES};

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
}

/// The adder netlist used by the round trips: a family of one word pair
/// `(x, y)` whose sum `s = x + y mod 2^w` is checked by the carry relations,
/// over words of `word_bits` bits.
///
/// Boundary words: `0 = x`, `1 = y`, `2 = s`. For every bit below the top,
/// the carry vector `c_i = s_i ⊕ x_i ⊕ y_i` obeys
/// `(s_i ⊕ y_i)(s_i ⊕ x_i) = c_i ⊕ c_{i+1}`, one AND per bit, and the linear
/// check `c_0 = 0`; the netlist never computes the sum, it checks it.
fn adder_netlist(word_bits: usize) -> Netlist {
    let bit_form = |word: usize, bit: usize| Form::bit(word, bit);
    let mut gates = Vec::new();
    for bit in 0..word_bits - 1 {
        let s_here = bit_form(2, bit);
        let x_here = bit_form(0, bit);
        let y_here = bit_form(1, bit);
        let s_next = bit_form(2, bit + 1);
        let x_next = bit_form(0, bit + 1);
        let y_next = bit_form(1, bit + 1);
        let c_here = s_here.xor(&x_here).xor(&y_here);
        let c_next = s_next.xor(&x_next).xor(&y_next);
        let a = s_here.xor(&y_here);
        let b = s_here.xor(&x_here);
        let c = c_here.xor(&c_next);
        gates.push(Gate {
            layer: 1,
            a,
            b,
            c,
            out: None,
        });
    }
    let c0 = bit_form(2, 0).xor(&bit_form(0, 0)).xor(&bit_form(1, 0));
    gates.push(Gate {
        layer: 1,
        a: c0,
        b: Form::constant(true),
        c: Form::constant(false),
        out: None,
    });
    Netlist {
        word_bits,
        boundary_words: 3,
        layers: vec![Layer { gates, wires: 0 }],
    }
}

/// One honest row: `x`, `y` and their wrapping sum.
fn honest_row(word_bits: u32, rng: &mut Rng) -> Vec<u64> {
    let mask = if word_bits == 64 {
        u64::MAX
    } else {
        u64::MAX >> (64 - word_bits)
    };
    let x = rng.next() & mask;
    let y = rng.next() & mask;
    vec![x, y, x.wrapping_add(y)]
}

#[test]
fn roundtrip_adder_32_bit() {
    let net = adder_netlist(32);
    roundtrip(&net, 4, 32);
}

#[test]
fn roundtrip_adder_64_bit() {
    let net = adder_netlist(64);
    roundtrip(&net, 3, 64);
}

fn roundtrip(net: &Netlist, log_instances: usize, word_bits: u32) {
    let mut rng = Rng(0xdead_beef_cafe_f00d);
    let rows: Vec<Vec<u64>> = (0..1usize << log_instances)
        .map(|_| honest_row(word_bits, &mut rng))
        .collect();
    let witness = Boundary {
        words: rows.clone(),
    };

    // The netlist accepts the honest boundary: every check gate is zero.
    for row in &rows {
        let bits: Vec<bool> = row
            .iter()
            .flat_map(|word| (0..net.word_bits).map(move |b| (word >> b) & 1 == 1))
            .collect();
        let (_buses, checks) = net.evaluate(&bits);
        assert!(
            checks.iter().flatten().all(|&v| !v),
            "honest row failed a check"
        );
    }

    let mut prover_challenger = TestChallenger::new();
    prover_challenger.observe_bytes(b"word-gkr-test-digest");
    let proof = prove(
        &mut prover_challenger,
        b"binary-jolt-word-gkr-test-v1",
        log_instances,
        net,
        &witness,
    )
    .unwrap();

    let mut verifier_challenger = TestChallenger::new();
    verifier_challenger.observe_bytes(b"word-gkr-test-digest");
    let opening = verify(
        b"binary-jolt-word-gkr-test-v1",
        log_instances,
        net,
        &proof,
        &mut verifier_challenger,
    )
    .unwrap();

    // The opening's value is the bit table's multilinear evaluation at the
    // returned point: the word/bit coordinates are the low bits of the table's
    // index space, so they fold first.
    let table = witness.bit_table(net.word_bits);
    let total = (1usize << log_instances) * net.boundary_pad_bits();
    let value = evaluate_mle(&table, &opening.point, log_instances, total);
    assert_eq!(value, opening.value);
}

/// Evaluate the multilinear extension of a table of `total` entries at a point
/// whose first `skip` coordinates cover the high bits of the index.
fn evaluate_mle(
    table: &[binary_jolt_word_gkr::F128],
    point: &[binary_jolt_word_gkr::F128],
    skip: usize,
    total: usize,
) -> binary_jolt_word_gkr::F128 {
    let mut folded = table[..total].to_vec();
    for r in &point[skip..] {
        folded = fold(&folded, *r);
    }
    for r in &point[..skip] {
        folded = fold(&folded, *r);
    }
    assert_eq!(folded.len(), 1);
    folded[0]
}

fn fold(
    table: &[binary_jolt_word_gkr::F128],
    r: binary_jolt_word_gkr::F128,
) -> Vec<binary_jolt_word_gkr::F128> {
    table
        .chunks(2)
        .map(|pair| pair[0] + r * (pair[0] + pair[1]))
        .collect()
}

#[test]
fn tampered_sum_rejected_by_checks() {
    let net = adder_netlist(32);
    let mut rng = Rng(0x1234_5678_9abc_def0);
    let mut row = honest_row(32, &mut rng);
    row[2] ^= 0x1;
    let bits: Vec<bool> = row
        .iter()
        .flat_map(|word| (0..32).map(move |b| (word >> b) & 1 == 1))
        .collect();
    let (_buses, checks) = net.evaluate(&bits);
    assert!(
        checks.iter().flatten().any(|&v| v),
        "tampered sum passed every check"
    );
}

#[test]
fn tampered_proof_rejected_by_verifier() {
    let net = adder_netlist(32);
    let log_instances = 4;
    let mut rng = Rng(0x0fed_cba9_8765_4321);
    let rows: Vec<Vec<u64>> = (0..1usize << log_instances)
        .map(|_| honest_row(32, &mut rng))
        .collect();
    let witness = Boundary { words: rows };

    let mut prover_challenger = TestChallenger::new();
    prover_challenger.observe_bytes(b"word-gkr-test-digest");
    let mut proof = prove(
        &mut prover_challenger,
        b"binary-jolt-word-gkr-test-v1",
        log_instances,
        &net,
        &witness,
    )
    .unwrap();

    // Flip one coefficient of the first layer's first message.
    proof.layers[0].messages[0][0] += binary_jolt_word_gkr::F128::from_raw(1);
    let mut verifier_challenger = TestChallenger::new();
    verifier_challenger.observe_bytes(b"word-gkr-test-digest");
    let rejected = verify(
        b"binary-jolt-word-gkr-test-v1",
        log_instances,
        &net,
        &proof,
        &mut verifier_challenger,
    );
    assert!(rejected.is_err(), "tampered message accepted");

    // A wrong batch dimension changes the transcript and fails too.
    let mut challenger = TestChallenger::new();
    challenger.observe_bytes(b"word-gkr-test-digest");
    let bad_shape = verify(
        b"binary-jolt-word-gkr-test-v1",
        MAX_LOG_INSTANCES + 1,
        &net,
        &proof,
        &mut challenger,
    );
    assert!(bad_shape.is_err(), "oversized batch accepted");
}
