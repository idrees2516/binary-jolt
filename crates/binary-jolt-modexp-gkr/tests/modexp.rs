// keep: (c) The honest EIP-198 semantics against num-bigint on the official shapes.
// keep: (c) The step netlist's counts and the honest step's acceptance.
// keep: (e) A tampered product rejected by the netlist's checks.
// keep: (a) The prover and verifier round trip on the full reduction.
#![expect(clippy::unwrap_used, reason = "a test fails by panicking")]

use binary_jolt_modexp_gkr::modexp::{modexp, mod_mul_step, step_netlist, step_records, BOUNDARY_WORDS, STEP_LAYOUT};
use binary_jolt_modexp_gkr::sumcheck::{prove, verify};
use binary_jolt_modexp_gkr::{generate_honest, Challenger, TestChallenger};
use binary_jolt_modexp_gkr::F128;
use binary_jolt_precompile_gkr::BOUNDARY_COORDS;
use num_bigint::BigUint;

/// The EIP-198 input of the given sizes and operands, big-endian.
fn eip_input(base: &[u8], exp: &[u8], modu: &[u8]) -> Vec<u8> {
    let mut out = Vec::new();
    for size in [
        u256_bytes(base.len()),
        u256_bytes(exp.len()),
        u256_bytes(modu.len()),
    ] {
        out.extend_from_slice(&size);
    }
    out.extend_from_slice(base);
    out.extend_from_slice(exp);
    out.extend_from_slice(modu);
    out
}

/// A byte length as the 32-byte big-endian size word of the EIP input.
fn u256_bytes(value: usize) -> [u8; 32] {
    let mut out = [0u8; 32];
    out[24..].copy_from_slice(&u64::try_from(value).unwrap_or(u64::MAX).to_be_bytes());
    out
}

/// The expected `B^E mod M` over big-endian bytes, through num-bigint.
fn expected(base: &[u8], exp: &[u8], modu: &[u8]) -> Vec<u8> {
    let b = BigUint::from_bytes_be(base);
    let e = BigUint::from_bytes_be(exp);
    let m = BigUint::from_bytes_be(modu);
    let out = if m == BigUint::default() {
        BigUint::default()
    } else {
        b.modpow(&e, &m)
    };
    let bytes = out.to_bytes_be();
    // Left-pad to the modulus size.
    let width = modu.len().max(1);
    let mut padded = vec![0u8; width];
    let take = bytes.len().min(width);
    padded[width - take..].copy_from_slice(&bytes[bytes.len() - take..]);
    padded
}

fn limbs(bytes: &[u8]) -> Vec<u32> {
    let mut out = vec![0u32; (bytes.len() + 3) / 4];
    for (k, byte) in bytes.iter().rev().enumerate() {
        out[k / 4] |= u32::from(*byte) << (8 * (k % 4));
    }
    out
}

#[test]
fn modexp_matches_num_bigint() {
    let cases: [(&[u8], &[u8], &[u8]); 7] = [
        (
            b"\x03", b"\x05", b"\x07",
        ), // 3^5 mod 7 = 5
        (b"\x02", b"\x20", b"\x63"), // 2^32 mod 99
        (
            b"\xff\xff\xff\xff\xff\xff\xff\xff",
            b"\x00\x00\x00\x00\x00\x00\x00\x02",
            b"\x00\x00\x00\x00\x00\x00\x01\x2f",
        ),
        (b"\x00", b"\x00", b"\x07"),   // 0^0 mod 7 = 0
        (b"\x05", b"\x00", b"\x07"),   // 5^0 mod 7 = 1
        (b"\x05", b"\x03", b"\x01"),   // 5^3 mod 1 = 0
        (b"\x09", b"\x0d", b"\x00"),   // M = 0: zero
    ];
    for (base, exp, modu) in cases {
        let input = eip_input(base, exp, modu);
        let mine = modexp(&input);
        let theirs = expected(base, exp, modu);
        assert_eq!(mine, theirs, "modexp of {base:?}^{exp:?} mod {modu:?}");
    }
}

#[test]
fn modexp_eip_reference_case() {
    // The EIP-198's own worked example: 3^2^100 mod 0x5.
    let exp: [u8; 13] = [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
    // 2^100: 1 followed by 12 zero bytes, 101 bits; build it directly.
    let mut e = Vec::new();
    e.push(1u8);
    e.extend_from_slice(&[0u8; 12]); // 1 << 96? no: 2^100 needs bit 100
    let _ = e;
    // 2^100 as big-endian: 0x10 followed by 12 zero bytes (bit 100 = 1).
    let exp = {
        let mut v = vec![0u8; 13];
        v[0] = 0x10;
        v
    };
    let _ = exp;
    let e = {
        let x = BigUint::from(2u32).pow(100u32);
        x.to_bytes_be()
    };
    let input = eip_input(b"\x03", &e, b"\x05");
    let mine = modexp(&input);
    let theirs = expected(b"\x03", &e, b"\x05");
    assert_eq!(mine, theirs);
}

#[test]
fn mod_mul_step_matches_num_bigint() {
    let a = limbs(b"\x12\x34\x56\x78\x9a\xbc\xde\xf0\x11\x22\x33\x44\x55\x66\x77\x88\x99\xaa\xbb\xcc\xdd\xee\xff\x01\x02\x03\x04\x05\x06\x07\x08");
    let b = limbs(b"\xfe\xdc\xba\x98\x76\x54\x32\x10\x0f\x0e\x0d\x0c\x0b\x0a\x09\x08\x07\x06\x05\x04\x03\x02\x01\x00\xff\xee\xdd\xcc\xbb\xaa\x99\x88");
    let m = limbs(b"\x7f\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xed");
    let (p, q, r) = mod_mul_step(&a, &b, &m);
    let big = |x: &[u32]| -> BigUint {
        let mut bytes = Vec::new();
        for limb in x {
            bytes.extend_from_slice(&limb.to_le_bytes());
        }
        while bytes.last() == Some(&0) {
            bytes.pop();
        }
        BigUint::from_bytes_le(&bytes)
    };
    let ba = big(&a);
    let bb = big(&b);
    let bm = big(&m);
    assert_eq!(big(&p), &ba * &bb, "the product");
    assert_eq!(big(&r), (&ba * &bb) % &bm, "the remainder");
    assert_eq!(big(&q), (&ba * &bb) / &bm, "the quotient");
}

#[test]
fn step_netlist_accepts_the_honest_step() {
    let a = limbs(b"\x12\x34\x56\x78");
    let b = limbs(b"\x9a\xbc\xde\xf0");
    let m = limbs(b"\x77\x77\x77\x77");
    let records = step_records(&a, &b, &m).unwrap();
    assert!(!records.is_empty());
    let net = step_netlist();
    assert_eq!(net.boundary_words, BOUNDARY_WORDS);
    let witness = generate_honest(&records).unwrap();
    for row in &witness.boundary.words {
        let mut bits = Vec::new();
        for word in row {
            for bit in 0..32 {
                bits.push((word >> bit) & 1 == 1);
            }
        }
        let (_, checks) = net.evaluate(&bits);
        let failures: usize = checks
            .iter()
            .map(|c| c.iter().filter(|v| **v).count())
            .sum();
        assert_eq!(failures, 0, "every check gate accepts the honest step");
    }
}

#[test]
fn tampered_product_is_rejected() {
    let a = limbs(b"\x12\x34\x56\x78");
    let b = limbs(b"\x9a\xbc\xde\xf0");
    let m = limbs(b"\x77\x77\x77\x77");
    let records = step_records(&a, &b, &m).unwrap();
    let net = step_netlist();
    let mut witness = generate_honest(&records).unwrap();
    witness.boundary.words[0][STEP_LAYOUT.p] ^= 1;
    let row = &witness.boundary.words[0];
    let mut bits = Vec::new();
    for word in row {
        for bit in 0..32 {
            bits.push((word >> bit) & 1 == 1);
        }
    }
    let (_, checks) = net.evaluate(&bits);
    let failures: usize = checks
        .iter()
        .map(|c| c.iter().filter(|v| **v).count())
        .sum();
    assert!(failures > 0, "one flipped product bit breaks a check gate");
}

#[test]
fn prover_and_verifier_round_trip() {
    let a = limbs(b"\x12\x34\x56\x78");
    let b = limbs(b"\x9a\xbc\xde\xf0");
    let m = limbs(b"\x77\x77\x77\x77");
    let records = step_records(&a, &b, &m).unwrap();
    // Pad the batch to a power of two by repeating the first step.
    let mut batch: Vec<_> = records.iter().take(2).cloned().collect();
    while batch.len() < 2 {
        batch.push(records[0].clone());
    }
    let witness = generate_honest(&batch).unwrap();
    let log_instances = 1usize;
    let mut prover = TestChallenger::new();
    prover.observe_bytes(b"commitment-digest");
    let proof = prove(&mut prover, log_instances, &witness).unwrap();
    let mut verifier = TestChallenger::new();
    verifier.observe_bytes(b"commitment-digest");
    let opening = verify(log_instances, &proof, &mut verifier).unwrap();
    // Authenticate: the table's extension at the opening point.
    let table = witness.boundary.bit_table(log_instances);
    let mut folded = table.to_vec();
    for r in &opening.point[log_instances..] {
        folded = fold(&folded, *r);
    }
    for r in &opening.point[..log_instances] {
        folded = fold(&folded, *r);
    }
    assert_eq!(folded.len(), 1);
    assert_eq!(folded[0], opening.value, "the opening is authentic");
    assert_eq!(opening.point.len(), log_instances + BOUNDARY_COORDS);
}

fn fold(table: &[F128], r: F128) -> Vec<F128> {
    table
        .chunks(2)
        .map(|pair| pair[0] + r * (pair[0] + pair[1]))
        .collect()
}

#[test]
fn tampered_proofs_are_rejected() {
    let a = limbs(b"\x12\x34\x56\x78");
    let b = limbs(b"\x9a\xbc\xde\xf0");
    let m = limbs(b"\x77\x77\x77\x77");
    let records = step_records(&a, &b, &m).unwrap();
    let batch: Vec<_> = records.iter().take(2).cloned().collect();
    let witness = generate_honest(&batch).unwrap();
    let log_instances = 1usize;
    let mut prover = TestChallenger::new();
    let proof = prove(&mut prover, log_instances, &witness).unwrap();
    let mut flipped = proof.clone();
    flipped.layers[0].messages[0][0] += F128::from_raw(1);
    let mut verifier = TestChallenger::new();
    assert!(verify(log_instances, &flipped, &mut verifier).is_err());
    let mut bad_opening = proof.clone();
    bad_opening.boundary.value += F128::from_raw(1);
    let mut verifier = TestChallenger::new();
    assert!(verify(log_instances, &bad_opening, &mut verifier).is_err());
}
