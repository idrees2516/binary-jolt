// keep: (c) The fixed netlist's counts against the book's design.
// keep: (c) Honest compression values accepted, against the RFC 7693 reference.
// keep: (c) The digest against the `blake2` reference implementation.
// keep: (e) Tampered advice rejected by the netlist's checks.
// keep: (a) Prover and verifier round trip on the full reduction.
// keep: (e) Tampered proofs rejected by the verifier.
// keep: (c) The honest padding compression.
// keep: (e) Witness length checked.
// keep: (c) The carry-hint netlist's counts: depth 1, the same AND count.
// keep: (a) The carry-hint reduction round trip.
// keep: (c) The BLAKE3 chunk family's counts, digest and reductions, against
// keep: (c) the `blake3` reference implementation.
// keep: (c) The chained multi-block ABI's link and digest, against the
// keep: (c) `blake2` reference implementation.
#![expect(clippy::unwrap_used, reason = "a test fails by panicking")]

use ::blake3 as blake3_reference;
use binary_jolt_blake2s_gkr::blake2s::{
    compress, digest, netlist, netlist_carry_hint, Family, G_CALLS, IV,
};
use binary_jolt_blake2s_gkr::blake3;
use binary_jolt_blake2s_gkr::chain::{chained_compress, message_chain};
use binary_jolt_blake2s_gkr::witness::{
    generate_honest_blake3_chunk, generate_honest_blake3_chunk_carry_hint,
    generate_honest_carry_hint, generate_honest_chain,
};
use binary_jolt_blake2s_gkr::{
    generate_honest, prove_blake3, prove_carry_hint, verify_blake3, verify_carry_hint,
    CompressInput, ADVICE_BITS, ADVICE_WORDS, F128,
};
use binary_jolt_blake2s_gkr::{prove, verify, BOUNDARY_WORDS};
use binary_jolt_sha256_gkr::{Challenger, TestChallenger};
use blake2::digest::consts::U32;
use blake2::{Blake2b, Blake2s, Digest};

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

    fn compress_input(&mut self, last: bool) -> CompressInput {
        CompressInput {
            cv: self.words(8).try_into().unwrap(),
            block: self.words(16).try_into().unwrap(),
            t: self.next(),
            last,
        }
    }
}

/// The honest row of one compression, as boundary words.
fn honest_row(input: &CompressInput) -> Vec<u32> {
    let trace = compress(&input.cv, &input.block, input.t, input.last);
    let mut row = vec![0u32; BOUNDARY_WORDS];
    row[..8].copy_from_slice(&input.cv);
    row[8..24].copy_from_slice(&input.block);
    row[24] = u32::try_from(input.t & u64::from(u32::MAX)).unwrap_or(0);
    row[25] = u32::try_from(input.t >> 32).unwrap_or(0);
    row[26] = if input.last { u32::MAX } else { 0 };
    for (call, sums) in trace.sums.iter().enumerate() {
        for (j, sum) in sums.iter().enumerate() {
            row[27 + call * 4 + j] = *sum;
        }
    }
    row[347..355].copy_from_slice(&trace.out);
    row
}

/// The bit expansion of a row, least significant bit of each word first.
fn row_bits(row: &[u32]) -> Vec<bool> {
    let mut bits = Vec::new();
    for word in row {
        for bit in 0..32 {
            bits.push((word >> bit) & 1 == 1);
        }
    }
    bits
}

/// The multilinear extension of a table at a point whose first `skip` coordinates
/// cover the high bits of the index.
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

#[test]
fn netlist_counts_match_the_design() {
    let net = netlist();
    assert_eq!(net.boundary_words, BOUNDARY_WORDS);
    assert_eq!(net.depth(), 2, "the sums all read boundary-linear forms");
    assert_eq!(net.and_count(), 14_880, "186 per G call, the trimmed count");
    assert_eq!(ADVICE_WORDS, 320, "four sums per G call");
    assert_eq!(ADVICE_BITS, 10_240, "the book's own figure");
    assert_eq!(G_CALLS, 80);
    // The 355-word boundary pads to the 512-word table: fourteen coordinates.
    assert_eq!(net.boundary_pad(), 512);
    assert_eq!(net.boundary_log(), 14);
    for layer in &net.layers {
        let wires = layer.gates.iter().filter(|g| g.out.is_some()).count();
        assert_eq!(wires, layer.wires);
        let first_check = layer.gates.iter().position(|g| g.out.is_none());
        let last_wire = layer.gates.iter().rposition(|g| g.out.is_some());
        if let (Some(check), Some(wire)) = (first_check, last_wire) {
            assert!(check > wire, "wire gates precede check gates");
        }
    }
    let total_gates: usize = net.layers.iter().map(|l| l.gates.len()).sum();
    assert_eq!(total_gates, 15_456);
    // Every G call leaves two carry-save words on the first layer's bus.
    assert_eq!(net.layers[0].wires, 80 * 2 * 31);
}

#[test]
fn honest_compression_is_accepted() {
    let mut rng = Rng(7);
    let net = netlist();
    for _ in 0..4 {
        let input = rng.compress_input(true);
        let bits = row_bits(&honest_row(&input));
        let (_, checks) = net.evaluate(&bits);
        let failures: usize = checks
            .iter()
            .map(|c| c.iter().filter(|v| **v).count())
            .sum();
        assert_eq!(failures, 0, "every check gate accepts the honest values");
    }
}

#[test]
fn digest_matches_the_reference_implementation() {
    let messages: [&[u8]; 5] = [
        b"",
        b"abc",
        b"The quick brown fox jumps over the lazy dog",
        &[0u8; 55],
        &[0u8; 64],
    ];
    for message in messages {
        let mine = digest(message);
        let mut hasher = Blake2s::<U32>::new();
        hasher.update(message);
        let theirs: [u8; 32] = hasher.finalize().into();
        for (j, word) in mine.iter().enumerate() {
            let expected = u32::from_le_bytes([
                theirs[4 * j],
                theirs[4 * j + 1],
                theirs[4 * j + 2],
                theirs[4 * j + 3],
            ]);
            assert_eq!(*word, expected, "word {j} of the digest");
        }
    }
}

#[test]
fn honest_padding_compression_is_valid() {
    // The padding instances compress the initial chaining value under a zero
    // block, a zero counter and the final flag set; generate_honest writes that
    // compression's sequences into the padded rows.
    let trace = compress(&IV, &[0; 16], 0, true);
    let witness = generate_honest(0, &[]).unwrap();
    let row = &witness.boundary.words[0];
    assert_eq!(
        &row[27..347],
        &trace.sums.iter().flatten().copied().collect::<Vec<_>>()
    );
    assert_eq!(&row[347..355], &trace.out);
    // The digest of the empty message is one compression of the zero block under
    // the parameterized initialization, RFC 7693's final (only) block.
    let mut h = IV;
    h[0] ^= 0x0101_0000 ^ 32;
    assert_eq!(digest(b""), compress(&h, &[0; 16], 0, true).out);
}

#[test]
fn tampered_advice_is_rejected() {
    let mut rng = Rng(11);
    let input = rng.compress_input(true);
    let mut row = honest_row(&input);
    let net = netlist();
    row[30] ^= 1;
    let (_, checks) = net.evaluate(&row_bits(&row));
    let failures: usize = checks
        .iter()
        .map(|c| c.iter().filter(|v| **v).count())
        .sum();
    assert!(failures > 0, "one flipped advice bit breaks a check gate");
}

#[test]
fn prover_and_verifier_round_trip() {
    let mut rng = Rng(3);
    let log_instances = 2;
    let inputs: Vec<CompressInput> = (0..(1 << log_instances))
        .map(|i| rng.compress_input(i == 0))
        .collect();
    let witness = generate_honest(log_instances, &inputs).unwrap();
    assert_eq!(witness.boundary.words.len(), 1 << log_instances);

    let mut prover = TestChallenger::new();
    prover.observe_bytes(b"commitment-digest");
    let proof = prove(&mut prover, log_instances, &witness).unwrap();

    let mut verifier = TestChallenger::new();
    verifier.observe_bytes(b"commitment-digest");
    let opening = verify(log_instances, &proof, &mut verifier).unwrap();

    // The caller's authentication: the boundary table's extension at the opening
    // point equals the claimed value, the padded `Q` of the 512-word table.
    let net = netlist();
    let table = witness
        .boundary
        .bit_table(log_instances, net.boundary_pad());
    assert_eq!(opening.point.len(), log_instances + net.boundary_log());
    let evaluated = evaluate_extension(&table, &opening.point, log_instances);
    assert_eq!(evaluated, opening.value, "the opening is authentic");
}

#[test]
fn tampered_proofs_are_rejected() {
    let mut rng = Rng(5);
    let log_instances = 1;
    let inputs: Vec<CompressInput> = (0..(1 << log_instances))
        .map(|_| rng.compress_input(true))
        .collect();
    let witness = generate_honest(log_instances, &inputs).unwrap();
    let mut prover = TestChallenger::new();
    let proof = prove(&mut prover, log_instances, &witness).unwrap();

    let mut flipped = proof.clone();
    flipped.layers[0].messages[0][0] += F128::from_raw(1);
    let mut verifier = TestChallenger::new();
    assert!(verify(log_instances, &flipped, &mut verifier).is_err());

    let mut bad_claim = proof.clone();
    let last = bad_claim.layers.len() - 1;
    bad_claim.layers[last].claims[0] += F128::from_raw(1);
    let mut verifier = TestChallenger::new();
    assert!(verify(log_instances, &bad_claim, &mut verifier).is_err());

    let mut bad_opening = proof.clone();
    bad_opening.boundary.value += F128::from_raw(1);
    let mut verifier = TestChallenger::new();
    assert!(verify(log_instances, &bad_opening, &mut verifier).is_err());
}

#[test]
fn witness_length_is_checked() {
    let inputs = vec![CompressInput {
        cv: IV,
        block: [0; 16],
        t: 0,
        last: true,
    }];
    assert!(generate_honest(0, &inputs).is_ok());
    let too_many = (0..3)
        .map(|i| CompressInput {
            cv: IV,
            block: [0; 16],
            t: i as u64,
            last: true,
        })
        .collect::<Vec<_>>();
    assert!(generate_honest(1, &too_many).is_err());
}

// The carry-hint variant: the depth-1 netlist the carry-hint zerocheck spec
// (`specs/carry-hint-zerocheck.md`) records.

/// The count of check-gate failures a row suffers under a netlist.
fn check_failures(net: &binary_jolt_sha256_gkr::netlist::Netlist, bits: &[bool]) -> usize {
    let (_, checks) = net.evaluate(bits);
    checks
        .iter()
        .map(|c| c.iter().filter(|v| **v).count())
        .sum()
}

#[test]
fn family_refactor_matches_the_fixed_netlist() {
    // The family parameterization reproduces the BLAKE2S constants it
    // subsumes: the boundary layout the pinned tests check.
    let fam = Family::BLAKE2S;
    assert_eq!(fam.rounds, 10);
    assert_eq!(fam.g_calls(), G_CALLS);
    assert_eq!(fam.advice(), 27);
    assert_eq!(fam.out(), 347);
    assert_eq!(fam.boundary_words(), BOUNDARY_WORDS);
    let generic = binary_jolt_blake2s_gkr::blake2s::netlist_family(&fam);
    assert_eq!(generic.and_count(), netlist().and_count());
    assert_eq!(generic.depth(), netlist().depth());
    assert_eq!(generic.boundary_words, netlist().boundary_words);
}

#[test]
fn carry_hint_netlist_counts_match_the_design() {
    let net = netlist_carry_hint();
    assert_eq!(net.boundary_words, 515, "355 + 160 hint words");
    assert_eq!(
        net.boundary_pad(),
        1024,
        "the 515-word boundary pads to 1,024"
    );
    assert_eq!(net.boundary_log(), 15);
    assert_eq!(
        net.depth(),
        1,
        "every check reads boundary-linear forms: no wire anywhere"
    );
    assert_eq!(
        net.and_count(),
        14_880,
        "the same AND count as the depth-2 netlist, split into two-addend checks"
    );
    assert_eq!(net.layers[0].wires, 0, "the depth-1 netlist has no wires");
    let total_gates: usize = net.layers.iter().map(|l| l.gates.len()).sum();
    assert_eq!(total_gates, 15_616, "14,880 ANDs plus 736 linear gates");
    assert_eq!(net.layers.len(), 1);
}

#[test]
fn carry_hint_honest_compression_is_accepted() {
    let mut rng = Rng(13);
    let net = netlist_carry_hint();
    for last in [true, false] {
        let input = rng.compress_input(last);
        let witness = generate_honest_carry_hint(0, &[input]).unwrap();
        let row = &witness.boundary.words[0];
        assert_eq!(row.len(), 515);
        assert_eq!(check_failures(&net, &row_bits(row)), 0);
    }
}

#[test]
fn carry_hint_tampered_advice_is_rejected() {
    let mut rng = Rng(21);
    let input = rng.compress_input(true);
    let witness = generate_honest_carry_hint(0, &[input]).unwrap();
    let mut row = witness.boundary.words[0].clone();
    let net = netlist_carry_hint();
    // A flipped hint bit breaks the partial sum's own two-addend check.
    row[356] ^= 1;
    assert!(check_failures(&net, &row_bits(&row)) > 0);
    // A flipped sum bit breaks the G call's checks.
    let mut flipped_sum = witness.boundary.words[0].clone();
    flipped_sum[30] ^= 1;
    assert!(check_failures(&net, &row_bits(&flipped_sum)) > 0);
}

#[test]
fn carry_hint_prover_and_verifier_round_trip() {
    let mut rng = Rng(25);
    let log_instances = 2;
    let inputs: Vec<CompressInput> = (0..(1 << log_instances))
        .map(|i| rng.compress_input(i == 0))
        .collect();
    let witness = generate_honest_carry_hint(log_instances, &inputs).unwrap();
    assert_eq!(witness.boundary.words.len(), 1 << log_instances);

    let mut prover = TestChallenger::new();
    prover.observe_bytes(b"commitment-digest");
    let proof = prove_carry_hint(&mut prover, log_instances, &witness).unwrap();

    let mut verifier = TestChallenger::new();
    verifier.observe_bytes(b"commitment-digest");
    let opening = verify_carry_hint(log_instances, &proof, &mut verifier).unwrap();

    let net = netlist_carry_hint();
    let table = witness
        .boundary
        .bit_table(log_instances, net.boundary_pad());
    assert_eq!(opening.point.len(), log_instances + net.boundary_log());
    let evaluated = evaluate_extension(&table, &opening.point, log_instances);
    assert_eq!(evaluated, opening.value, "the opening is authentic");
}

#[test]
fn carry_hint_tampered_proofs_are_rejected() {
    let mut rng = Rng(27);
    let log_instances = 1;
    let inputs: Vec<CompressInput> = (0..(1 << log_instances))
        .map(|_| rng.compress_input(true))
        .collect();
    let witness = generate_honest_carry_hint(log_instances, &inputs).unwrap();
    let mut prover = TestChallenger::new();
    let proof = prove_carry_hint(&mut prover, log_instances, &witness).unwrap();

    let mut flipped = proof.clone();
    flipped.layers[0].messages[0][0] += F128::from_raw(1);
    let mut verifier = TestChallenger::new();
    assert!(verify_carry_hint(log_instances, &flipped, &mut verifier).is_err());

    let mut bad_claim = proof.clone();
    bad_claim.layers[0].claims[0] += F128::from_raw(1);
    let mut verifier = TestChallenger::new();
    assert!(verify_carry_hint(log_instances, &bad_claim, &mut verifier).is_err());

    let mut bad_opening = proof.clone();
    bad_opening.boundary.value += F128::from_raw(1);
    let mut verifier = TestChallenger::new();
    assert!(verify_carry_hint(log_instances, &bad_opening, &mut verifier).is_err());
}

// The BLAKE3 chunk family on the same template.

#[test]
fn blake3_netlist_counts_match_the_design() {
    let net = blake3::netlist();
    assert_eq!(net.boundary_words, 260, "8 + 16 + 4 folds + 224 advice + 8");
    assert_eq!(net.boundary_pad(), 512, "the 260-word boundary pads to 512");
    assert_eq!(net.boundary_log(), 14);
    assert_eq!(net.depth(), 2, "the same G shape as BLAKE2s'");
    assert_eq!(
        net.and_count(),
        10_416,
        "186 per G call, 56 calls — the book's own row is about 10,800 untrimmed"
    );
    assert_eq!(blake3::ADVICE_WORDS, 224, "four sums per G call, 56 calls");
    assert_eq!(blake3::ADVICE_BITS, 7_168, "the book's own figure");
    let hinted = blake3::netlist_carry_hint();
    assert_eq!(hinted.boundary_words, 372, "260 + 112 hint words");
    assert_eq!(
        hinted.boundary_pad(),
        512,
        "still inside the 512-word table"
    );
    assert_eq!(hinted.depth(), 1);
    assert_eq!(hinted.and_count(), 10_416, "the same AND count at depth 1");
}

#[test]
fn blake3_digest_matches_the_reference_implementation() {
    let messages: [&[u8]; 9] = [
        b"",
        b"abc",
        b"The quick brown fox jumps over the lazy dog",
        &[0u8; 55],
        &[0u8; 64],
        &[7u8; 65],
        &[0xa5u8; 200],
        &[0x3cu8; 1023],
        &[0xffu8; 1024],
    ];
    for message in messages {
        let mine = blake3::digest(message);
        let theirs = *blake3_reference::hash(message).as_bytes();
        for (j, word) in mine.iter().enumerate() {
            let expected = u32::from_le_bytes([
                theirs[4 * j],
                theirs[4 * j + 1],
                theirs[4 * j + 2],
                theirs[4 * j + 3],
            ]);
            assert_eq!(*word, expected, "word {j} of the digest");
        }
    }
}

#[test]
fn blake3_honest_compressions_are_accepted() {
    let mut rng = Rng(33);
    let net = blake3::netlist();
    for _ in 0..4 {
        let input = blake3::CompressInput {
            cv: rng.words(8).try_into().unwrap(),
            block: rng.words(16).try_into().unwrap(),
            t: rng.next(),
            len: 64,
            flags: 0,
        };
        let witness = generate_honest_blake3_chunk(0, &[input]).unwrap();
        let row = &witness.boundary.words[0];
        assert_eq!(row.len(), 260);
        assert_eq!(check_failures(&net, &row_bits(row)), 0);
    }
    // The carry-hint variant accepts the same compressions with hints.
    let hinted_net = blake3::netlist_carry_hint();
    let input = blake3::CompressInput {
        cv: rng.words(8).try_into().unwrap(),
        block: rng.words(16).try_into().unwrap(),
        t: 0,
        len: 64,
        flags: 0,
    };
    let witness = generate_honest_blake3_chunk_carry_hint(0, &[input]).unwrap();
    let row = &witness.boundary.words[0];
    assert_eq!(row.len(), 372);
    assert_eq!(check_failures(&hinted_net, &row_bits(row)), 0);
}

#[test]
fn blake3_prover_and_verifier_round_trip() {
    let mut rng = Rng(35);
    let log_instances = 2;
    let inputs: Vec<blake3::CompressInput> = (0..(1 << log_instances))
        .map(|_| blake3::CompressInput {
            cv: rng.words(8).try_into().unwrap(),
            block: rng.words(16).try_into().unwrap(),
            t: rng.next(),
            len: 64,
            flags: 0,
        })
        .collect();
    let witness = generate_honest_blake3_chunk(log_instances, &inputs).unwrap();

    let mut prover = TestChallenger::new();
    prover.observe_bytes(b"commitment-digest");
    let proof = prove_blake3(&mut prover, log_instances, &witness).unwrap();

    let mut verifier = TestChallenger::new();
    verifier.observe_bytes(b"commitment-digest");
    let opening = verify_blake3(log_instances, &proof, &mut verifier).unwrap();

    let net = blake3::netlist();
    let table = witness
        .boundary
        .bit_table(log_instances, net.boundary_pad());
    assert_eq!(opening.point.len(), log_instances + net.boundary_log());
    let evaluated = evaluate_extension(&table, &opening.point, log_instances);
    assert_eq!(evaluated, opening.value, "the opening is authentic");
}

// The chained multi-block ABI.

#[test]
fn chained_witness_links_consecutive_rows() {
    let chain = message_chain(
        {
            let mut h = IV;
            h[0] ^= 0x0101_0000 ^ 32;
            h
        },
        &[0xa7u8; 200],
    );
    assert_eq!(chain.blocks(), 4, "200 bytes: three full blocks and a tail");
    let witness = generate_honest_chain(3, &[chain]).unwrap();
    let rows = &witness.boundary.words;
    assert_eq!(rows.len(), 8, "four chain rows and four padding rows");
    for j in 0..3 {
        assert_eq!(
            &rows[j + 1][0..8],
            &rows[j][347..355],
            "the next row's chaining value is the previous row's outputs, the ABI's link"
        );
    }
    // The chain's final chaining value is the message's digest.
    let mut h = IV;
    h[0] ^= 0x0101_0000 ^ 32;
    assert_eq!(
        chained_compress(&message_chain(h, &[0xa7u8; 200])),
        digest(&[0xa7u8; 200])
    );
}

#[test]
fn chained_digest_matches_the_reference_implementation() {
    let messages: [&[u8]; 4] = [&[0u8; 128], &[0x11u8; 200], &[0x22u8; 513], &[0x33u8; 1024]];
    for message in messages {
        let mut h = IV;
        h[0] ^= 0x0101_0000 ^ 32;
        let mine = chained_compress(&message_chain(h, message));
        let mut hasher = Blake2s::<U32>::new();
        hasher.update(message);
        let theirs: [u8; 32] = hasher.finalize().into();
        for (j, word) in mine.iter().enumerate() {
            let expected = u32::from_le_bytes([
                theirs[4 * j],
                theirs[4 * j + 1],
                theirs[4 * j + 2],
                theirs[4 * j + 3],
            ]);
            assert_eq!(*word, expected, "word {j} of the digest");
        }
    }
}

#[test]
fn chained_rows_prove_and_verify() {
    let mut rng = Rng(41);
    let blocks: Vec<[u32; 16]> = (0..4).map(|_| rng.words(16).try_into().unwrap()).collect();
    let chain = binary_jolt_blake2s_gkr::chain::ChainInput {
        cv: rng.words(8).try_into().unwrap(),
        blocks,
        first_t: 64,
        last_t: 256,
        last: true,
    };
    // Four chain rows fill the batch of sixteen; the padding follows.
    let witness = generate_honest_chain(4, std::slice::from_ref(&chain)).unwrap();
    assert_eq!(witness.boundary.words.len(), 16);
    for j in 0..3 {
        assert_eq!(
            &witness.boundary.words[j + 1][0..8],
            &witness.boundary.words[j][347..355],
            "the link holds row to row"
        );
    }

    let mut prover = TestChallenger::new();
    prover.observe_bytes(b"commitment-digest");
    let proof = prove(&mut prover, 4, &witness).unwrap();
    let mut verifier = TestChallenger::new();
    verifier.observe_bytes(b"commitment-digest");
    let opening = verify(4, &proof, &mut verifier).unwrap();

    let net = netlist();
    let table = witness.boundary.bit_table(4, net.boundary_pad());
    let evaluated = evaluate_extension(&table, &opening.point, 4);
    assert_eq!(evaluated, opening.value, "the opening is authentic");
}

// The u64 arm: BLAKE2b and EIP-152's BLAKE2F (`wide`, `wide_layout`).

use binary_jolt_blake2s_gkr::wide::{self, blake2f, blake2f_calldata, Blake2fError};
use binary_jolt_blake2s_gkr::wide_layout::WideGpuLayout;
use binary_jolt_blake2s_gkr::{
    chained_compress_wide, generate_honest_wide, generate_honest_wide_carry_hint,
    generate_honest_wide_family, message_chain_wide, prove_wide, prove_wide_carry_hint,
    verify_wide, verify_wide_carry_hint, WideCompressInput, WideFamily, WIDE_G_CALLS,
};

/// The EIP-152 vector 5's state, from the EIP's `Test Cases` section — the
/// BLAKE2b-512 parameterized initialization, `IV[0] ^= 0x0101_0000 ^ 64`.
const EIP_H: [u64; 8] = [
    0x6a09_e667_f2bd_c948, 0xbb67_ae85_84ca_a73b, 0x3c6e_f372_fe94_f82b, 0xa54f_f53a_5f1d_36f1,
    0x510e_527f_ade6_82d1, 0x9b05_688c_2b3e_6c1f, 0x1f83_d9ab_fb41_bd6b, 0x5be0_cd19_137e_2179,
];

/// The EIP-152 vector 5's message block: `abc` then zero bytes, as the
/// little-endian u64 words the EIP's bytes carry.
#[rustfmt::skip]
const EIP_M: [u64; 16] = [
    0x0000_0000_0063_6261, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
];

/// The EIP-152 vector 5's counters: `t_0 = 3`, `t_1 = 0`.
const EIP_T: [u64; 2] = [3, 0];

/// Decode a hex string into bytes.
fn hex_bytes(hex: &str) -> Vec<u8> {
    let clean: String = hex.chars().filter(|c| !c.is_whitespace()).collect();
    (0..clean.len() / 2)
        .map(|i| u8::from_str_radix(&clean[2 * i..2 * i + 2], 16).unwrap())
        .collect()
}

/// The words of an EIP-152 output hex string, little-endian u64.
fn eip_output_words(hex: &str) -> [u64; 8] {
    let bytes = hex_bytes(hex);
    std::array::from_fn(|i| {
        let mut word = [0u8; 8];
        word.copy_from_slice(&bytes[8 * i..8 * i + 8]);
        u64::from_le_bytes(word)
    })
}

#[test]
fn blake2b_netlist_counts_match_the_design() {
    let net = wide::netlist();
    assert_eq!(net.boundary_words, 838, "419 u64 words, paired into table words");
    assert_eq!(net.boundary_pad(), 1024, "the 838-word boundary pads to 1,024");
    assert_eq!(net.boundary_log(), 15);
    assert_eq!(net.depth(), 2, "the sums all read boundary-linear forms");
    assert_eq!(net.and_count(), 36_288, "378 per G call, the trimmed count");
    assert_eq!(wide::ADVICE_WORDS, 384, "four sums per G call");
    assert_eq!(wide::ADVICE_BITS, 24_576);
    assert_eq!(WIDE_G_CALLS, 96);
    for layer in &net.layers {
        let wires = layer.gates.iter().filter(|g| g.out.is_some()).count();
        assert_eq!(wires, layer.wires);
        let first_check = layer.gates.iter().position(|g| g.out.is_none());
        let last_wire = layer.gates.iter().rposition(|g| g.out.is_some());
        if let (Some(check), Some(wire)) = (first_check, last_wire) {
            assert!(check > wire, "wire gates precede check gates");
        }
    }
    let total_gates: usize = net.layers.iter().map(|l| l.gates.len()).sum();
    assert_eq!(total_gates, 37_184, "36,288 ANDs plus 896 linear gates");
    // Every G call leaves two u64 carry-save words on the first layer's bus.
    assert_eq!(net.layers[0].wires, 96 * 2 * 63);
}

#[test]
fn blake2b_carry_hint_netlist_counts_match_the_design() {
    let net = wide::netlist_carry_hint();
    assert_eq!(net.boundary_words, 1_222, "611 u64 words, paired into table words");
    assert_eq!(net.boundary_pad(), 2048, "the 1,222-word boundary pads to 2,048");
    assert_eq!(net.boundary_log(), 16);
    assert_eq!(
        net.depth(),
        1,
        "every check reads boundary-linear forms: no wire anywhere"
    );
    assert_eq!(
        net.and_count(),
        36_288,
        "the same AND count as the depth-2 netlist, split into two-addend checks"
    );
    assert_eq!(net.layers[0].wires, 0, "the depth-1 netlist has no wires");
    let total_gates: usize = net.layers.iter().map(|l| l.gates.len()).sum();
    assert_eq!(total_gates, 37_376, "36,288 ANDs plus 1,088 linear gates");
    assert_eq!(net.layers.len(), 1);
}

#[test]
fn blake2b_digest_matches_the_reference_implementation() {
    let messages: [&[u8]; 9] = [
        b"",
        b"abc",
        b"The quick brown fox jumps over the lazy dog",
        &[0u8; 55],
        &[0u8; 127],
        &[0u8; 128],
        &[7u8; 129],
        &[0xa5u8; 300],
        &[0xffu8; 511],
    ];
    for message in messages {
        let mine = wide::digest(message);
        let theirs: [u8; 64] = Blake2b::default().chain_update(message).finalize().into();
        for (j, word) in mine.iter().enumerate() {
            let mut expected = [0u8; 8];
            expected.copy_from_slice(&theirs[8 * j..8 * j + 8]);
            assert_eq!(*word, u64::from_le_bytes(expected), "word {j} of the digest");
        }
    }
}

/// The EIP-152 vectors, against the EIP's own hex (`Test Cases` section):
/// the decode, the compression at each rounds count, and the malformed-input
/// errors.
#[test]
fn blake2f_vectors_match_eip_152() {
    // The shared body of vectors 4 through 7: rounds placeholder, h, m, t,
    // and the flag.
    let body = || {
        let mut input = vec![0u8; 4];
        for word in &EIP_H {
            input.extend_from_slice(&word.to_le_bytes());
        }
        for word in &EIP_M {
            input.extend_from_slice(&word.to_le_bytes());
        }
        input.extend_from_slice(&EIP_T[0].to_le_bytes());
        input.extend_from_slice(&EIP_T[1].to_le_bytes());
        input.push(1); // f = 1
        input
    };
    // Vector 5: rounds 12, f = 1 — also the Solidity example's numbers.
    let mut v5 = body();
    v5[0..4].copy_from_slice(&12u32.to_be_bytes());
    let expected5 = eip_output_words(
        "ba80a53f981c4d0d6a2797b69f12f6e94c212f14685ac4b74b12bb6fdbffa2d1\
         7d87c5392aab792dc252d5de4533cc9518d38aa8dbf1925ab92386edd4009923",
    );
    let call = blake2f_calldata(&v5).unwrap();
    assert_eq!(call.rounds, 12);
    assert_eq!(call.h, EIP_H);
    assert_eq!(call.m, EIP_M);
    assert_eq!(call.t, EIP_T);
    assert!(call.f);
    assert_eq!(blake2f(12, &call.h, &call.m, call.t, call.f), expected5);

    // Vector 4: rounds 0, f = 1 — the state through the feedforward.
    let mut v4 = body();
    v4[0..4].copy_from_slice(&0u32.to_be_bytes());
    let call4 = blake2f_calldata(&v4).unwrap();
    let expected4 = eip_output_words(
        "08c9bcf367e6096a3ba7ca8485ae67bb2bf894fe72f36e3cf1361d5f3af54fa5\
         d282e6ad7f520e511f6c3e2b8c68059b9442be0454267ce079217e1319cde05b",
    );
    assert_eq!(blake2f(0, &call4.h, &call4.m, call4.t, call4.f), expected4);

    // Vector 6: rounds 12, f = 0.
    let mut v6 = body();
    v6[0..4].copy_from_slice(&12u32.to_be_bytes());
    v6[212] = 0;
    let call6 = blake2f_calldata(&v6).unwrap();
    assert!(!call6.f);
    let expected6 = eip_output_words(
        "75ab69d3190a562c51aef8d88f1c2775876944407270c42c9844252c26d28752\
         98743e7f6d5ea2f2d3e8d226039cd31b4e426ac4f2d3d666a610c2116fde4735",
    );
    assert_eq!(blake2f(12, &call6.h, &call6.m, call6.t, call6.f), expected6);

    // Vector 7: rounds 1, f = 1.
    let mut v7 = body();
    v7[0..4].copy_from_slice(&1u32.to_be_bytes());
    let call7 = blake2f_calldata(&v7).unwrap();
    let expected7 = eip_output_words(
        "b63a380cb2897d521994a85234ee2c181b5f844d2c624c002677e9703449d2fb\
         a551b3a8333bcdf5f2f7e08993d53923de3d64fcc68c034e717b9293fed7a421",
    );
    assert_eq!(blake2f(1, &call7.h, &call7.m, call7.t, call7.f), expected7);

    // Vector 0: the empty input, and vector 1: one byte too long.
    assert_eq!(blake2f_calldata(&[]), Err(Blake2fError::Length));
    let mut long = v5.clone();
    long.push(0);
    assert_eq!(blake2f_calldata(&long), Err(Blake2fError::Length));

    // Vector 3: the flag byte 2 is neither 0 nor 1.
    let mut v3 = body();
    v3[0..4].copy_from_slice(&12u32.to_be_bytes());
    v3[212] = 2;
    assert_eq!(blake2f_calldata(&v3), Err(Blake2fError::Flag));
}

#[test]
fn blake2b_honest_compressions_are_accepted() {
    let mut rng = Rng(51);
    let net = wide::netlist();
    for _ in 0..2 {
        let input = WideCompressInput {
            cv: (0..8).map(|_| rng.next()).collect::<Vec<_>>().try_into().unwrap(),
            block: (0..16).map(|_| rng.next()).collect::<Vec<_>>().try_into().unwrap(),
            t: rng.next() as u128,
            last: true,
        };
        let witness = generate_honest_wide(0, &[input]).unwrap();
        let row = &witness.boundary.words[0];
        assert_eq!(row.len(), 838, "the paired table words of 419 u64 words");
        assert_eq!(check_failures(&net, &row_bits(row)), 0);
    }
    // The EIP-152 vector 5's compression is one honest call: the record's
    // boundary accepts it.
    let witness = generate_honest_wide(
        0,
        &[WideCompressInput {
            cv: EIP_H,
            block: EIP_M,
            t: 3,
            last: true,
        }],
    )
    .unwrap();
    assert_eq!(check_failures(&net, &row_bits(&witness.boundary.words[0])), 0);
    // The carry-hint variant accepts the same compressions with hints.
    let hinted_net = wide::netlist_carry_hint();
    let witness = generate_honest_wide_carry_hint(
        0,
        &[WideCompressInput {
            cv: EIP_H,
            block: EIP_M,
            t: 3,
            last: true,
        }],
    )
    .unwrap();
    let row = &witness.boundary.words[0];
    assert_eq!(row.len(), 1_222);
    assert_eq!(check_failures(&hinted_net, &row_bits(row)), 0);
}

#[test]
fn blake2b_tampered_advice_is_rejected() {
    let mut rng = Rng(53);
    let input = WideCompressInput {
        cv: (0..8).map(|_| rng.next()).collect::<Vec<_>>().try_into().unwrap(),
        block: (0..16).map(|_| rng.next()).collect::<Vec<_>>().try_into().unwrap(),
        t: rng.next() as u128,
        last: true,
    };
    // A flipped sum bit breaks the G call's checks: advice u64 word 30 is
    // table words 60 and 61.
    let witness = generate_honest_wide(0, std::slice::from_ref(&input)).unwrap();
    let mut row = witness.boundary.words[0].clone();
    row[61] ^= 1;
    assert!(check_failures(&wide::netlist(), &row_bits(&row)) > 0);
    // A flipped hint bit breaks the partial sum's own two-addend check:
    // hint u64 word 419 is table words 838 and 839.
    let hinted = generate_honest_wide_carry_hint(0, &[input]).unwrap();
    let mut hint_row = hinted.boundary.words[0].clone();
    hint_row[839] ^= 1;
    assert!(check_failures(&wide::netlist_carry_hint(), &row_bits(&hint_row)) > 0);
}

#[test]
fn blake2b_prover_and_verifier_round_trip() {
    let mut rng = Rng(55);
    let log_instances = 2;
    let inputs: Vec<WideCompressInput> = (0..(1 << log_instances))
        .map(|i| {
            WideCompressInput {
                cv: (0..8).map(|_| rng.next()).collect::<Vec<_>>().try_into().unwrap(),
                block: (0..16)
                    .map(|w| rng.next().wrapping_add(u64::try_from(w).unwrap_or(0) << 8))
                    .collect::<Vec<_>>()
                    .try_into()
                    .unwrap(),
                t: 128 * u128::try_from(i + 1).unwrap_or(0),
                last: i + 1 == (1 << log_instances),
            }
        })
        .collect();
    let witness = generate_honest_wide(log_instances, &inputs).unwrap();
    assert_eq!(witness.boundary.words.len(), 1 << log_instances);

    let mut prover = TestChallenger::new();
    prover.observe_bytes(b"commitment-digest");
    let proof = prove_wide(&mut prover, log_instances, &witness).unwrap();

    let mut verifier = TestChallenger::new();
    verifier.observe_bytes(b"commitment-digest");
    let opening = verify_wide(log_instances, &proof, &mut verifier).unwrap();

    // The caller's authentication: the paired boundary table's extension at
    // the opening point equals the claimed value, the padded `Q` of the
    // 1,024-word table.
    let net = wide::netlist();
    let table = witness.boundary.bit_table(log_instances, net.boundary_pad());
    assert_eq!(opening.point.len(), log_instances + net.boundary_log());
    let evaluated = evaluate_extension(&table, &opening.point, log_instances);
    assert_eq!(evaluated, opening.value, "the opening is authentic");
}

#[test]
fn blake2b_carry_hint_prover_and_verifier_round_trip() {
    let mut rng = Rng(57);
    let log_instances = 2;
    let inputs: Vec<WideCompressInput> = (0..(1 << log_instances))
        .map(|i| {
            WideCompressInput {
                cv: (0..8).map(|_| rng.next()).collect::<Vec<_>>().try_into().unwrap(),
                block: (0..16).map(|_| rng.next()).collect::<Vec<_>>().try_into().unwrap(),
                t: 128 * u128::try_from(i + 1).unwrap_or(0),
                last: i + 1 == (1 << log_instances),
            }
        })
        .collect();
    let witness = generate_honest_wide_carry_hint(log_instances, &inputs).unwrap();

    let mut prover = TestChallenger::new();
    prover.observe_bytes(b"commitment-digest");
    let proof = prove_wide_carry_hint(&mut prover, log_instances, &witness).unwrap();

    let mut verifier = TestChallenger::new();
    verifier.observe_bytes(b"commitment-digest");
    let opening = verify_wide_carry_hint(log_instances, &proof, &mut verifier).unwrap();

    let net = wide::netlist_carry_hint();
    let table = witness.boundary.bit_table(log_instances, net.boundary_pad());
    assert_eq!(opening.point.len(), log_instances + net.boundary_log());
    let evaluated = evaluate_extension(&table, &opening.point, log_instances);
    assert_eq!(evaluated, opening.value, "the opening is authentic");

    // Tampered proofs are rejected: a flipped message, a flipped claim and
    // a flipped opening value each fail verification.
    let mut flipped = proof.clone();
    flipped.layers[0].messages[0][0] += F128::from_raw(1);
    let mut bad_verifier = TestChallenger::new();
    assert!(verify_wide_carry_hint(log_instances, &flipped, &mut bad_verifier).is_err());

    let mut bad_claim = proof.clone();
    bad_claim.layers[0].claims[0] += F128::from_raw(1);
    let mut bad_verifier = TestChallenger::new();
    assert!(verify_wide_carry_hint(log_instances, &bad_claim, &mut bad_verifier).is_err());

    let mut bad_opening = proof.clone();
    bad_opening.boundary.value += F128::from_raw(1);
    let mut bad_verifier = TestChallenger::new();
    assert!(verify_wide_carry_hint(log_instances, &bad_opening, &mut bad_verifier).is_err());
}

#[test]
fn blake2b_tampered_proofs_are_rejected() {
    let mut rng = Rng(59);
    let log_instances = 1;
    let inputs: Vec<WideCompressInput> = (0..(1 << log_instances))
        .map(|_| {
            WideCompressInput {
                cv: (0..8).map(|_| rng.next()).collect::<Vec<_>>().try_into().unwrap(),
                block: (0..16).map(|_| rng.next()).collect::<Vec<_>>().try_into().unwrap(),
                t: rng.next() as u128,
                last: true,
            }
        })
        .collect();
    let witness = generate_honest_wide(log_instances, &inputs).unwrap();
    let mut prover = TestChallenger::new();
    let proof = prove_wide(&mut prover, log_instances, &witness).unwrap();

    let mut flipped = proof.clone();
    flipped.layers[0].messages[0][0] += F128::from_raw(1);
    let mut verifier = TestChallenger::new();
    assert!(verify_wide(log_instances, &flipped, &mut verifier).is_err());

    let mut bad_claim = proof.clone();
    let last = bad_claim.layers.len() - 1;
    bad_claim.layers[last].claims[0] += F128::from_raw(1);
    let mut verifier = TestChallenger::new();
    assert!(verify_wide(log_instances, &bad_claim, &mut verifier).is_err());

    let mut bad_opening = proof.clone();
    bad_opening.boundary.value += F128::from_raw(1);
    let mut verifier = TestChallenger::new();
    assert!(verify_wide(log_instances, &bad_opening, &mut verifier).is_err());
}

#[test]
fn blake2b_witness_length_is_checked() {
    let inputs = vec![WideCompressInput {
        cv: wide::IV,
        block: [0; 16],
        t: 0,
        last: true,
    }];
    assert!(generate_honest_wide(0, &inputs).is_ok());
    let too_many: Vec<WideCompressInput> = (0..3)
        .map(|i| WideCompressInput {
            cv: wide::IV,
            block: [0; 16],
            t: u128::try_from(i).unwrap_or(0),
            last: true,
        })
        .collect();
    assert!(generate_honest_wide(1, &too_many).is_err());
    assert!(generate_honest_wide_carry_hint(1, &too_many).is_err());
}

#[test]
fn blake2b_padding_compression_is_valid() {
    // The padding instances compress the initial chaining value under a
    // zero block, a zero counter and the final flag set; the record's rows
    // carry that compression's sequences.
    let witness = generate_honest_wide(0, &[]).unwrap();
    let row = &witness.rows[0];
    let trace = wide::compress(&wide::IV, &[0; 16], 0, true);
    assert_eq!(
        &row[27..411],
        &trace.sums.iter().flatten().copied().collect::<Vec<_>>()
    );
    assert_eq!(&row[411..419], &trace.out);
    // The digest of the empty message is one compression of the zero block
    // under the parameterized initialization, RFC 7693's final (only)
    // block.
    let mut h = wide::IV;
    h[0] ^= 0x0101_0000 ^ 64;
    assert_eq!(wide::digest(b""), wide::compress(&h, &[0; 16], 0, true).out);
}

/// The 24-round BLAKE2F family: EIP-152's higher-round variant on the same
/// parameterization, its own fixed netlist proving end to end.
#[test]
fn blake2f_24_round_family_netlist_and_round_trip() {
    let fam = WideFamily::blake2f(24);
    assert_eq!(fam.g_calls(), 192);
    let net = wide::netlist_wide_family(&fam);
    assert_eq!(net.boundary_words, 1_606, "803 u64 words, paired");
    assert_eq!(net.boundary_pad(), 2048);
    assert_eq!(net.boundary_log(), 16);
    assert_eq!(net.depth(), 2);
    assert_eq!(net.and_count(), 72_576, "378 per G call, 192 calls");

    // The 24-round rows through the family-generic witness reduce and
    // verify under the netlist's own domain.
    let mut rng = Rng(61);
    let log_instances = 1;
    let inputs: Vec<WideCompressInput> = (0..(1 << log_instances))
        .map(|_| {
            WideCompressInput {
                cv: (0..8).map(|_| rng.next()).collect::<Vec<_>>().try_into().unwrap(),
                block: (0..16).map(|_| rng.next()).collect::<Vec<_>>().try_into().unwrap(),
                t: rng.next() as u128,
                last: true,
            }
        })
        .collect();
    let witness = generate_honest_wide_family(&fam, log_instances, &inputs, false).unwrap();

    let mut prover = TestChallenger::new();
    prover.observe_bytes(b"commitment-digest");
    let proof = binary_jolt_sha256_gkr::sumcheck::prove_netlist(
        &mut prover,
        log_instances,
        &net,
        b"binary-jolt-blake2f-24-gkr-v1",
        &witness.boundary.words,
    )
    .unwrap();
    let mut verifier = TestChallenger::new();
    verifier.observe_bytes(b"commitment-digest");
    let opening = binary_jolt_sha256_gkr::sumcheck::verify_netlist(
        log_instances,
        &net,
        b"binary-jolt-blake2f-24-gkr-v1",
        &proof,
        &mut verifier,
    )
    .unwrap();
    let table = witness.boundary.bit_table(log_instances, net.boundary_pad());
    let evaluated = evaluate_extension(&table, &opening.point, log_instances);
    assert_eq!(evaluated, opening.value, "the opening is authentic");
}

/// The chained multi-block ABI over BLAKE2b's 128-byte blocks: the chain's
/// digest against the `blake2` reference and the counter contract.
#[test]
fn blake2b_chained_digest_and_links() {
    let mut h0 = wide::IV;
    h0[0] ^= 0x0101_0000 ^ 64;
    let messages: [&[u8]; 3] = [&[0xa7u8; 300], &[3u8; 128], &[0x5au8; 129]];
    for message in messages {
        let chain = message_chain_wide(h0, message);
        let mine = chained_compress_wide(&chain);
        let theirs: [u8; 64] = Blake2b::default().chain_update(message).finalize().into();
        for (j, word) in mine.iter().enumerate() {
            let mut expected = [0u8; 8];
            expected.copy_from_slice(&theirs[8 * j..8 * j + 8]);
            assert_eq!(*word, u64::from_le_bytes(expected), "word {j} of the digest");
        }
    }
    // The chain's block counters follow the lazy-buffering contract.
    let chain = message_chain_wide(h0, &[0xa7u8; 300]);
    assert_eq!(chain.blocks(), 3);
    assert_eq!(chain.t(0), 128);
    assert_eq!(chain.t(1), 256);
    assert_eq!(chain.t(2), 300);
    assert!(chain.is_last(2));
    assert!(!chain.is_last(1));
}

/// The wide family's device layout over the same planes: the invariants and
/// the exactness, at the witness's own rows.
#[test]
fn blake2b_witness_lays_out_for_the_device() {
    let mut rng = Rng(63);
    let inputs: Vec<WideCompressInput> = (0..4)
        .map(|i| {
            WideCompressInput {
                cv: (0..8).map(|_| rng.next()).collect::<Vec<_>>().try_into().unwrap(),
                block: (0..16)
                    .map(|w| {
                        rng.next().wrapping_add(u64::try_from(w * 0x100 + i).unwrap_or(0))
                    })
                    .collect::<Vec<_>>()
                    .try_into()
                    .unwrap(),
                t: 128 * u128::try_from(i + 1).unwrap_or(0),
                last: i == 3,
            }
        })
        .collect();
    let witness = generate_honest_wide(2, &inputs).unwrap();
    let layout = WideGpuLayout::new(&WideFamily::BLAKE2B, &witness.rows, 512);
    assert!(layout.invariants_hold());
    assert_eq!(layout.rows(), witness.rows);
    // The paired boundary and the u64 rows are the same witness: packing
    // the laid-out rows reproduces the boundary the reduction commits.
    let packed: Vec<Vec<u32>> = layout.rows().iter().map(|row| wide::pack_row(row)).collect();
    assert_eq!(packed, witness.boundary.words);
}
