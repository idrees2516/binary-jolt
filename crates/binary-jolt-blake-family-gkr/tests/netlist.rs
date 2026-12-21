// keep: (c) The family's counts against the book's design, all three members.
// keep: (c) Honest compressions accepted, against the blake2/blake3 references.
// keep: (c) EIP-152's own vectors, including the flag and length errors.
// keep: (e) Tampered advice rejected by the netlist's checks.
// keep: (a) Prover and verifier round trip on the full reduction.
// keep: (e) Tampered proofs rejected by the verifier.
#![expect(clippy::unwrap_used, reason = "a test fails by panicking")]

use binary_jolt_blake_family_gkr::blake2b::{
    digest as blake2b_digest, f, f_from_bytes, init_state, round_traced, RoundInput,
    EIP152_INPUT_LEN,
};
use binary_jolt_blake_family_gkr::blake2s::{digest, CompressInput};
use binary_jolt_blake_family_gkr::blake3::hash as blake3_hash;
use binary_jolt_blake_family_gkr::build::{blake2f_round_netlist, blake2s_netlist, blake3_netlist};
use binary_jolt_blake_family_gkr::domains;
use binary_jolt_blake_family_gkr::params::IV32;
use binary_jolt_blake_family_gkr::witness::{
    advice_words, blake2f_round_boundary, blake2s_boundary, blake3_boundary, BLAKE2F_ROW_WORDS,
    BLAKE2S_WORDS, BLAKE3_WORDS,
};
use binary_jolt_word_gkr::sumcheck::{prove, verify, Challenger};
use binary_jolt_word_gkr::{Boundary, TestChallenger, F128};
use blake2::digest::consts::{U32, U64};
use blake2::{Blake2b, Blake2s, Digest as _};
use blake3::Hasher as Blake3Hasher;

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

    fn words32(&mut self, count: usize) -> Vec<u32> {
        (0..count).map(|_| self.next() as u32).collect()
    }

    fn words64(&mut self, count: usize) -> Vec<u64> {
        (0..count).map(|_| self.next()).collect()
    }

    fn bytes(&mut self, count: usize) -> Vec<u8> {
        (0..count)
            .map(|i| (self.next() ^ (i as u64)) as u8)
            .collect()
    }
}

/// The multilinear extension of a table at a point whose first `skip`
/// coordinates cover the instance indices.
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

/// One instance's boundary row as bits, least significant first.
fn row_bits(row: &[u64], word_bits: usize) -> Vec<bool> {
    let mut bits = Vec::with_capacity(row.len() * word_bits);
    for word in row {
        for bit in 0..word_bits {
            bits.push((word >> bit) & 1 == 1);
        }
    }
    bits
}

/// The check failures of one boundary row under its netlist.
fn failures(net: &binary_jolt_word_gkr::netlist::Netlist, row: &[u64]) -> usize {
    let (_, checks) = net.evaluate(&row_bits(row, net.word_bits));
    checks
        .iter()
        .flat_map(|layer| layer.iter().filter(|v| **v))
        .count()
}

#[test]
fn netlist_counts_match_the_design() {
    // The book's `More precompiles` chapter's counts, pinned per member before
    // integration: depth two everywhere, the carry-hint ANDs of the four sums
    // per G call and the wire gates of the two carry-save adders.
    let (net, layout) = blake2s_netlist();
    assert_eq!(layout.boundary_words, BLAKE2S_WORDS);
    assert_eq!(layout.boundary_words, 356);
    assert_eq!(net.depth(), 2, "the carry-hint checks are depth two");
    assert_eq!(
        net.and_count(),
        14_880,
        "320 advice words, 186 ANDs per G call"
    );
    assert_eq!(layout.out - layout.advice, 320, "the committed G sums");
    assert_eq!(advice_words(&layout), 328, "the sums and the outputs");
    assert_eq!(net.layers[0].wires, 4_960);
    assert_eq!(net.layers[1].wires, 0);
    let total: usize = net.layers.iter().map(|l| l.gates.len()).sum();
    assert_eq!(total, 15_456);

    let (net, layout) = blake3_netlist();
    assert_eq!(layout.boundary_words, BLAKE3_WORDS);
    assert_eq!(layout.boundary_words, 260);
    assert_eq!(net.depth(), 2);
    assert_eq!(net.and_count(), 10_416, "224 advice words, 56 G calls");
    assert_eq!(layout.out - layout.advice, 224, "the committed G sums");
    let total: usize = net.layers.iter().map(|l| l.gates.len()).sum();
    assert_eq!(total, 10_896);

    // Every one of the twelve BLAKE2F round variants carries the same shape.
    for round in 0..12 {
        let (net, layout) = blake2f_round_netlist(round);
        assert_eq!(layout.boundary_words, BLAKE2F_ROW_WORDS);
        assert_eq!(layout.boundary_words, 80, "round variant {round}");
        assert_eq!(net.depth(), 2);
        assert_eq!(net.and_count(), 3_024, "32 advice words, 8 G calls");
        assert_eq!(layout.out - layout.advice, 32, "the committed G sums");
        let total: usize = net.layers.iter().map(|l| l.gates.len()).sum();
        assert_eq!(total, 4_080);
        for layer in &net.layers {
            let wires = layer.gates.iter().filter(|g| g.out.is_some()).count();
            assert_eq!(wires, layer.wires);
            // Wire gates precede check gates, so a wire slot is its gate index.
            let first_check = layer.gates.iter().position(|g| g.out.is_none());
            let last_wire = layer.gates.iter().rposition(|g| g.out.is_some());
            if let (Some(check), Some(wire)) = (first_check, last_wire) {
                assert!(check > wire, "wire gates precede check gates");
            }
        }
    }
}

#[test]
fn honest_compressions_are_accepted() {
    let mut rng = Rng(7);
    let (net, _) = blake2s_netlist();
    for _ in 0..4 {
        let cv: [u32; 8] = rng.words32(8).try_into().unwrap();
        let block: [u32; 16] = rng.words32(16).try_into().unwrap();
        let input = CompressInput {
            cv,
            block,
            t: rng.next(),
            last: rng.next() & 1 == 1,
        };
        let row = blake2s_boundary(0, &[input]).unwrap();
        assert_eq!(failures(&net, &row.words[0]), 0, "the honest row passes");
    }
    let (net, _) = blake3_netlist();
    for _ in 0..4 {
        let cv: [u32; 8] = rng.words32(8).try_into().unwrap();
        let block: [u32; 16] = rng.words32(16).try_into().unwrap();
        let input = binary_jolt_blake_family_gkr::blake3::CompressInput {
            cv,
            block,
            block_len: rng.next() as u32 % 65,
            counter: rng.next(),
            flags: (rng.next() as u32) & 0b1111,
        };
        let row = blake3_boundary(0, &[input]).unwrap();
        assert_eq!(failures(&net, &row.words[0]), 0, "the honest row passes");
    }
}

/// The BLAKE2F round rows of one full EIP-152 call chain through the
/// port-call ABI: each round's output is the next round's input, and each row
/// passes its round variant's netlist.
#[test]
fn blake2f_round_rows_chain_and_pass() {
    // EIP-152's test vector 5: the RFC 7693 `abc` compression, decoded from
    // its 213-byte wire form as little-endian words.
    let input = eip152_vector5_input();
    let (h, m) = decode_eip152_body(&input);
    let rounds = 12;
    let mut v = init_state(&h, 3, 0, true);
    for r in 0..rounds {
        let row = blake2f_round_boundary(
            0,
            &[RoundInput {
                v_in: v,
                block: m,
                round: r,
            }],
        )
        .unwrap();
        let (net, _) = blake2f_round_netlist(r);
        assert_eq!(failures(&net, &row.words[0]), 0, "round {r} passes");
        // The chain: the leaving state feeds the next round.
        v = round_traced(&v, &m, r).v_out;
        assert_eq!(&row.words[0][64..80], &v, "the row's output words");
    }
    let mut out = [0u64; 8];
    for i in 0..8 {
        out[i] = h[i] ^ v[i] ^ v[i + 8];
    }
    let expected = words_of("ba80a53f981c4d0d6a2797b69f12f6e94c212f14685ac4b74b12bb6fdbffa2d17d87c5392aab792dc252d5de4533cc9518d38aa8dbf1925ab92386edd4009923");
    assert_eq!(out, expected, "the chained rows end at EIP-152's vector 5");
    assert_eq!(
        f(&h, &m, 3, 0, true, 12),
        expected,
        "the direct call agrees"
    );
}

#[test]
fn digest_matches_the_blake2_reference() {
    let messages: [Vec<u8>; 5] = [
        vec![],
        b"abc".to_vec(),
        b"The quick brown fox jumps over the lazy dog".to_vec(),
        rng_bytes(55),
        rng_bytes(200),
    ];
    for message in &messages {
        let mine = digest(message);
        let mut hasher = Blake2s::<U32>::default();
        hasher.update(message);
        let theirs: [u8; 32] = hasher.finalize().into();
        assert_eq!(mine.to_vec(), theirs.to_vec(), "the BLAKE2s digest");
    }
}

fn rng_bytes(len: usize) -> Vec<u8> {
    let mut rng = Rng(0x5eed_u64.wrapping_mul(len as u64));
    rng.bytes(len)
}

#[test]
fn blake3_hash_matches_the_reference_implementation() {
    // The lengths cross the block, chunk and subtree boundaries: one block,
    // two blocks, one chunk, a parent merge, three chunks.
    let lengths = [0usize, 3, 55, 64, 65, 1024, 1025, 2048, 3000];
    for len in lengths {
        let message = rng_bytes(len);
        let mine = blake3_hash(&message);
        let mut hasher = Blake3Hasher::new();
        #[expect(unused_results, reason = "the digest is read from finalize")]
        hasher.update(&message);
        let theirs: [u8; 32] = hasher.finalize().into();
        assert_eq!(mine, theirs, "the BLAKE3-256 hash of {len} bytes");
    }
}

/// EIP-152's own test vectors: the length errors (0, 1, 2), the flag error
/// (3) and the compression outputs of zero, twelve, twelve-unflagged and one
/// round (4, 5, 6, 7).
///
/// Vector 8 (`rounds = 0xffffffff`) is not executed: its four billion rounds
/// are linear rows through the port-call ABI, the same loop as vector 7's.
#[test]
fn eip152_vectors() {
    // Test vectors 0, 1, 2: the input length must be exactly 213 bytes.
    assert_eq!(f_from_bytes(&[]).unwrap_err(), FamilyError::Eip152Length);
    let short = vec![0u8; 212];
    assert_eq!(f_from_bytes(&short).unwrap_err(), FamilyError::Eip152Length);
    let long = vec![0u8; 214];
    assert_eq!(f_from_bytes(&long).unwrap_err(), FamilyError::Eip152Length);

    // The compression inputs of vectors 3..8 share vector 5's 213-byte body.
    let body = eip152_vector5_input();

    // Test vector 3: the final-block indicator byte 2 is invalid.
    let mut vector3 = body.clone();
    vector3[212] = 2;
    assert_eq!(f_from_bytes(&vector3).unwrap_err(), FamilyError::Eip152Flag);

    // Vector 4: zero rounds, the flag set — the initialization only.
    let mut vector4 = body.clone();
    vector4[0..4].copy_from_slice(&[0, 0, 0, 0]);
    assert_eq!(
        f_from_bytes(&vector4).unwrap(),
        words_of("08c9bcf367e6096a3ba7ca8485ae67bb2bf894fe72f36e3cf1361d5f3af54fa5d282e6ad7f520e511f6c3e2b8c68059b9442be0454267ce079217e1319cde05b")
    );

    // Vector 5: twelve rounds, the final flag — the RFC 7693 `abc` vector.
    assert_eq!(
        f_from_bytes(&body).unwrap(),
        words_of("ba80a53f981c4d0d6a2797b69f12f6e94c212f14685ac4b74b12bb6fdbffa2d17d87c5392aab792dc252d5de4533cc9518d38aa8dbf1925ab92386edd4009923")
    );

    // Vector 6: twelve rounds without the final flag.
    let mut vector6 = body.clone();
    vector6[212] = 0;
    assert_eq!(
        f_from_bytes(&vector6).unwrap(),
        words_of("75ab69d3190a562c51aef8d88f1c2775876944407270c42c9844252c26d2875298743e7f6d5ea2f2d3e8d226039cd31b4e426ac4f2d3d666a610c2116fde4735")
    );

    // Vector 7: one round.
    let mut vector7 = body.clone();
    vector7[0..4].copy_from_slice(&[0, 0, 0, 1]);
    assert_eq!(
        f_from_bytes(&vector7).unwrap(),
        words_of("b63a380cb2897d521994a85234ee2c181b5f844d2c624c002677e9703449d2fba551b3a8333bcdf5f2f7e08993d53923de3d64fcc68c034e717b9293fed7a421")
    );
}

/// EIP-152's error type, for the vector tests.
use binary_jolt_blake_family_gkr::FamilyError;

/// EIP-152 test vector 5's 213-byte wire form, verbatim: `rounds = 12`, the
/// RFC 7693 `abc` state, the `abc` block, `t_0 = 3` and the final flag.
fn eip152_vector5_input() -> Vec<u8> {
    let h = hex_bytes(
        "48c9bdf267e6096a3ba7ca8485ae67bb2bf894fe72f36e3cf1361d5f3af54fa5\
         d182e6ad7f520e511f6c3e2b8c68059b6bbd41fbabd9831f79217e1319cde05b",
    );
    let mut m = vec![0u8; 128];
    m[..3].copy_from_slice(b"abc");
    let mut input = Vec::with_capacity(EIP152_INPUT_LEN);
    input.extend_from_slice(&[0, 0, 0, 0x0c]);
    input.extend_from_slice(&h);
    input.extend_from_slice(&m);
    input.extend_from_slice(&3u64.to_le_bytes());
    input.extend_from_slice(&0u64.to_le_bytes());
    input.push(1);
    assert_eq!(input.len(), EIP152_INPUT_LEN);
    input
}

/// The `h` and `m` words of EIP-152 vector 5's wire form, little-endian.
#[expect(clippy::indexing_slicing, reason = "the wire form has fixed slices")]
fn decode_eip152_body(input: &[u8]) -> ([u64; 8], [u64; 16]) {
    let mut h = [0u64; 8];
    for (i, word) in h.iter_mut().enumerate() {
        let bytes: [u8; 8] = input[4 + 8 * i..4 + 8 * i + 8].try_into().unwrap();
        *word = u64::from_le_bytes(bytes);
    }
    let mut m = [0u64; 16];
    for (i, word) in m.iter_mut().enumerate() {
        let bytes: [u8; 8] = input[68 + 8 * i..68 + 8 * i + 8].try_into().unwrap();
        *word = u64::from_le_bytes(bytes);
    }
    (h, m)
}

/// The bytes of a hex string.
fn hex_bytes(hex: &str) -> Vec<u8> {
    let clean: String = hex.chars().filter(|c| !c.is_whitespace()).collect();
    (0..clean.len() / 2)
        .map(|i| u8::from_str_radix(&clean[2 * i..2 * i + 2], 16).unwrap())
        .collect()
}

/// The eight little-endian words of a 64-byte hex output.
fn words_of(hex: &str) -> [u64; 8] {
    let mut words = [0u64; 8];
    let bytes = hex_bytes(hex);
    for (i, word) in words.iter_mut().enumerate() {
        let mut eight = [0u8; 8];
        eight.copy_from_slice(&bytes[8 * i..8 * i + 8]);
        *word = u64::from_le_bytes(eight);
    }
    words
}

/// The BLAKE2b-64 digest built from [`f`] against the `blake2` crate's
/// reference: the host composition of the EIP-152 compression.
#[test]
fn blake2b_digest_matches_the_reference() {
    for len in [0usize, 3, 127, 128, 129, 300] {
        let message = rng_bytes(len);
        let mine = blake2b_digest(&message);
        let mut hasher = Blake2b::<U64>::default();
        hasher.update(&message);
        let theirs: [u8; 64] = hasher.finalize().into();
        assert_eq!(mine, theirs, "the BLAKE2b-64 digest of {len} bytes");
    }
}

/// The variable round count costs rows linear in the count: a 1,200-round
/// call — EIP-152's own benchmark count — chains 1,200 rows and ends at the
/// same state as the direct loop.
#[test]
fn blake2f_variable_rounds_chain() {
    let mut rng = Rng(19);
    let h: [u64; 8] = rng.words64(8).try_into().unwrap();
    let m: [u64; 16] = rng.words64(16).try_into().unwrap();
    let rounds = 1_200u32;
    let mut v = init_state(&h, 0, 0, false);
    let direct = f(&h, &m, 0, 0, false, rounds);
    for r in 0..rounds as usize {
        let row = blake2f_round_boundary(
            0,
            &[RoundInput {
                v_in: v,
                block: m,
                round: r,
            }],
        )
        .unwrap();
        let (net, _) = blake2f_round_netlist(r % 12);
        assert_eq!(failures(&net, &row.words[0]), 0, "round {r} passes");
        v = row.words[0][64..80].try_into().unwrap();
    }
    let mut out = [0u64; 8];
    for i in 0..8 {
        out[i] = h[i] ^ v[i] ^ v[i + 8];
    }
    assert_eq!(out, direct, "the chained rows match the direct call");
}

#[test]
fn tampered_advice_is_rejected() {
    let mut rng = Rng(11);
    let cv: [u32; 8] = rng.words32(8).try_into().unwrap();
    let block: [u32; 16] = rng.words32(16).try_into().unwrap();
    let input = CompressInput {
        cv,
        block,
        t: 1,
        last: true,
    };
    let (net, _) = blake2s_netlist();
    let row = blake2s_boundary(0, &[input]).unwrap();
    let mut tampered = row.words[0].clone();
    tampered[50] ^= 1;
    assert!(
        failures(&net, &tampered) > 0,
        "one flipped bit breaks a check"
    );

    let input = binary_jolt_blake_family_gkr::blake3::CompressInput {
        cv,
        block,
        block_len: 64,
        counter: 0,
        flags: 0,
    };
    let (net, _) = blake3_netlist();
    let row = blake3_boundary(0, &[input]).unwrap();
    let mut tampered = row.words[0].clone();
    tampered[40] ^= 1;
    assert!(
        failures(&net, &tampered) > 0,
        "one flipped bit breaks a check"
    );

    let v_in: [u64; 16] = rng.words64(16).try_into().unwrap();
    let block: [u64; 16] = rng.words64(16).try_into().unwrap();
    let (net, _) = blake2f_round_netlist(7);
    let row = blake2f_round_boundary(
        0,
        &[RoundInput {
            v_in,
            block,
            round: 7,
        }],
    )
    .unwrap();
    let mut tampered = row.words[0].clone();
    tampered[33] ^= 1;
    assert!(
        failures(&net, &tampered) > 0,
        "one flipped bit breaks a check"
    );
}

#[test]
fn prover_and_verifier_round_trip() {
    let mut rng = Rng(3);
    for log_instances in [1usize, 2] {
        // BLAKE2s.
        let inputs: Vec<CompressInput> = (0..(1 << log_instances))
            .map(|i| CompressInput {
                cv: rng.words32(8).try_into().unwrap(),
                block: rng.words32(16).try_into().unwrap(),
                t: i as u64,
                last: i % 2 == 1,
            })
            .collect();
        let (net, _) = blake2s_netlist();
        let witness = blake2s_boundary(log_instances, &inputs).unwrap();
        round_trip(log_instances, &net, domains::BLAKE2S, &witness);

        // BLAKE3.
        let inputs: Vec<binary_jolt_blake_family_gkr::blake3::CompressInput> = (0..(1
            << log_instances))
            .map(|i| binary_jolt_blake_family_gkr::blake3::CompressInput {
                cv: rng.words32(8).try_into().unwrap(),
                block: rng.words32(16).try_into().unwrap(),
                block_len: 64,
                counter: i as u64,
                flags: u32::try_from(i % 16).unwrap(),
            })
            .collect();
        let (net, _) = blake3_netlist();
        let witness = blake3_boundary(log_instances, &inputs).unwrap();
        round_trip(log_instances, &net, domains::BLAKE3, &witness);

        // One BLAKE2F round variant's batch.
        let round = 5;
        let inputs: Vec<RoundInput> = (0..(1 << log_instances))
            .map(|_| RoundInput {
                v_in: rng.words64(16).try_into().unwrap(),
                block: rng.words64(16).try_into().unwrap(),
                round,
            })
            .collect();
        let (net, _) = blake2f_round_netlist(round);
        let witness = blake2f_round_boundary(log_instances, &inputs).unwrap();
        round_trip(log_instances, &net, domains::BLAKE2F_ROUND, &witness);
    }
}

fn round_trip(
    log_instances: usize,
    net: &binary_jolt_word_gkr::netlist::Netlist,
    domain: &[u8],
    witness: &Boundary,
) {
    let mut prover = TestChallenger::new();
    prover.observe_bytes(b"commitment-digest");
    let proof = prove(&mut prover, domain, log_instances, net, witness).unwrap();

    let mut verifier = TestChallenger::new();
    verifier.observe_bytes(b"commitment-digest");
    let opening = verify(domain, log_instances, net, &proof, &mut verifier).unwrap();

    // The caller's authentication: the boundary table's extension at the
    // opening point equals the claimed value.
    let table = witness.bit_table(net.word_bits);
    assert_eq!(opening.point.len(), log_instances + net.word_bit_vars());
    let evaluated = evaluate_extension(&table, &opening.point, log_instances);
    assert_eq!(evaluated, opening.value, "the opening is authentic");
}

#[test]
fn tampered_proofs_are_rejected() {
    let mut rng = Rng(5);
    let inputs: Vec<CompressInput> = (0..2)
        .map(|_| CompressInput {
            cv: rng.words32(8).try_into().unwrap(),
            block: rng.words32(16).try_into().unwrap(),
            t: 1,
            last: true,
        })
        .collect();
    let (net, _) = blake2s_netlist();
    let witness = blake2s_boundary(1, &inputs).unwrap();
    let mut prover = TestChallenger::new();
    let proof = prove(&mut prover, domains::BLAKE2S, 1, &net, &witness).unwrap();

    let mut flipped = proof.clone();
    flipped.layers[0].messages[0][0] += F128::from_raw(1);
    let mut verifier = TestChallenger::new();
    assert!(verify(domains::BLAKE2S, 1, &net, &flipped, &mut verifier).is_err());

    let mut bad_claim = proof.clone();
    let last = bad_claim.layers.len() - 1;
    bad_claim.layers[last].claims[0] += F128::from_raw(1);
    let mut verifier = TestChallenger::new();
    assert!(verify(domains::BLAKE2S, 1, &net, &bad_claim, &mut verifier).is_err());

    let mut bad_opening = proof.clone();
    bad_opening.boundary.value += F128::from_raw(1);
    let mut verifier = TestChallenger::new();
    assert!(verify(domains::BLAKE2S, 1, &net, &bad_opening, &mut verifier).is_err());
}

#[test]
fn witness_length_is_checked() {
    let input = CompressInput {
        cv: IV32,
        block: [0; 16],
        t: 0,
        last: true,
    };
    assert!(blake2s_boundary(0, std::slice::from_ref(&input)).is_ok());
    let too_many = (0..3).map(|_| input.clone()).collect::<Vec<_>>();
    assert!(blake2s_boundary(1, &too_many).is_err());

    let round_input = RoundInput {
        v_in: [0u64; 16],
        block: [0u64; 16],
        round: 0,
    };
    assert!(blake2f_round_boundary(0, std::slice::from_ref(&round_input)).is_ok());
    let too_many = (0..3).map(|_| round_input.clone()).collect::<Vec<_>>();
    assert!(blake2f_round_boundary(1, &too_many).is_err());
}

/// The padding instances are honest compressions the protocol treats like any
/// other call: the IV under a zero block.
#[test]
fn honest_padding_rows_are_valid() {
    let (net, _) = blake2s_netlist();
    let row = blake2s_boundary(2, &[]).unwrap();
    for words in &row.words {
        assert_eq!(failures(&net, words), 0, "the padding row passes");
    }
    let iv_row = blake2s_boundary(
        0,
        &[CompressInput {
            cv: IV32,
            block: [0; 16],
            t: 0,
            last: true,
        }],
    )
    .unwrap();
    assert_eq!(row.words[0], iv_row.words[0]);

    let (net, _) = blake3_netlist();
    let row = blake3_boundary(2, &[]).unwrap();
    for words in &row.words {
        assert_eq!(failures(&net, words), 0, "the padding row passes");
    }
}
