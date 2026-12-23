// keep: (c) The Horner evaluation against num-bigint over the BLS12-381 field.
// keep: (c) The quotient relation of the KZG witness.
// keep: (c) The step netlist accepts the honest field step.
// keep: (e) A tampered product rejected.
// keep: (a) The prover and verifier round trip.
#![expect(clippy::unwrap_used, reason = "a test fails by panicking")]

use binary_jolt_kzg_gkr::kzg::{
    evaluate, field_step, quotient, step_netlist, BLS12_381_P, BOUNDARY_WORDS, FIELD_LIMBS,
    Field,
};
use binary_jolt_kzg_gkr::sumcheck::{prove, verify};
use binary_jolt_kzg_gkr::{generate_honest, Challenger, TestChallenger};
use binary_jolt_kzg_gkr::F128;
use num_bigint::BigUint;

/// A field element from a small integer.
fn small(value: u64) -> Field {
    let mut out = [0u32; FIELD_LIMBS];
    out[0] = value as u32;
    out[1] = (value >> 32) as u32;
    out
}

/// A field element's big-endian bytes (381-bit padded).
fn to_bytes(x: &Field) -> Vec<u8> {
    let mut out = vec![0u8; 48];
    for (k, limb) in x.iter().enumerate() {
        out[48 - 4 * (k + 1)..48 - 4 * k].copy_from_slice(&limb.to_be_bytes());
    }
    out
}

/// A field element from big-endian bytes.
fn from_bytes(bytes: &[u8]) -> Field {
    let mut out = [0u32; FIELD_LIMBS];
    for k in 0..FIELD_LIMBS {
        let mut buf = [0u8; 4];
        for j in 0..4 {
            let pos = bytes.len().saturating_sub(4 * (FIELD_LIMBS - k) + 3 - j);
            buf[3 - j] = bytes.get(pos).copied().unwrap_or(0);
        }
        out[k] = u32::from_be_bytes(buf);
    }
    out
}

fn modulus() -> BigUint {
    BigUint::from_bytes_be(&to_bytes(&BLS12_381_P))
}

#[test]
fn evaluation_matches_num_bigint() {
    // f(X) = 3 + 5X + 7X^2 + 11X^3 over the BLS12-381 field, at ζ = 42.
    let coefficients = [small(3), small(5), small(7), small(11)];
    let z = small(42);
    let (value, records) = evaluate(&coefficients, &z);
    let expected = {
        let p = modulus();
        let mut acc = BigUint::from(0u32);
        for c in coefficients.iter().rev() {
            acc = (acc * BigUint::from(42u32) + BigUint::from_bytes_be(&to_bytes(c))) % &p;
        }
        acc
    };
    let mine = BigUint::from_bytes_be(&to_bytes(&value));
    assert_eq!(mine, expected, "the Horner evaluation");
    assert!(!records.is_empty());
}

#[test]
fn quotient_relation_holds() {
    // f(X) - f(ζ) = (X - ζ)·q(X): the descending recursion's quotient satisfies
    // the coefficient identity at every position.
    let coefficients = [small(3), small(5), small(7), small(11)];
    let z = small(42);
    let (q, _records) = quotient(&coefficients, &z);
    assert_eq!(q.len(), coefficients.len() - 1);
    // The identity's coefficient check: q_{i-1} = c_i + ζ·q_i for every i in
    // 1..n-1, and q_{n-2} = c_{n-1} by the zero tail.
    let p = modulus();
    let zb = BigUint::from(42u32);
    let q_top = BigUint::from_bytes_be(&to_bytes(&q[q.len() - 1]));
    let c_top = BigUint::from_bytes_be(&to_bytes(&coefficients[coefficients.len() - 1]));
    assert_eq!(q_top, c_top, "the top quotient coefficient");
    for i in 1..coefficients.len() - 1 {
        // q_{i-1} = c_i + ζ·q_i
        let expected = (BigUint::from_bytes_be(&to_bytes(&coefficients[i]))
            + zb.clone() * BigUint::from_bytes_be(&to_bytes(&q[i])))
            % &p;
        let actual = BigUint::from_bytes_be(&to_bytes(&q[i - 1]));
        assert_eq!(actual, expected, "the quotient coefficient at {i}");
    }
}

#[test]
fn field_step_matches_num_bigint() {
    let a = small(0xffff_ffff_1234_5678);
    let b = small(0x9abc_def0_7777_7777);
    let step = field_step(&a, &b, &BLS12_381_P);
    let p = modulus();
    let ab = BigUint::from_bytes_be(&to_bytes(&a)) * BigUint::from_bytes_be(&to_bytes(&b));
    // The product's limbs: the low and high field halves, big-endian.
    let mut product_bytes = vec![0u8; 96];
    for (k, limb) in step.p.iter().enumerate() {
        product_bytes[96 - 4 * (k + 1)..96 - 4 * k].copy_from_slice(&limb.to_be_bytes());
    }
    let mine = BigUint::from_bytes_be(&product_bytes);
    assert_eq!(mine, ab, "the field product");
    let r = BigUint::from_bytes_be(&to_bytes(&step.r));
    assert_eq!(r, &ab % &p, "the field remainder");
}

#[test]
fn step_netlist_accepts_the_honest_step() {
    let a = small(0x1234_5678_9abc_def0);
    let b = small(0x0fed_cba9_8765_4321);
    let step = field_step(&a, &b, &BLS12_381_P);
    let net = step_netlist();
    assert_eq!(net.boundary_words, BOUNDARY_WORDS);
    let witness = generate_honest(&[step]).unwrap();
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
    assert_eq!(failures, 0, "every check gate accepts the honest step");
}

#[test]
fn tampered_step_is_rejected() {
    let a = small(0x1234_5678_9abc_def0);
    let b = small(0x0fed_cba9_8765_4321);
    let step = field_step(&a, &b, &BLS12_381_P);
    let net = step_netlist();
    let mut witness = generate_honest(&[step]).unwrap();
    witness.boundary.words[0][36] ^= 1;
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
    let a = small(0x1234_5678_9abc_def0);
    let b = small(0x0fed_cba9_8765_4321);
    let step = field_step(&a, &b, &BLS12_381_P);
    let batch = vec![step.clone(), step];
    let witness = generate_honest(&batch).unwrap();
    let log_instances = 1usize;
    let mut prover = TestChallenger::new();
    prover.observe_bytes(b"commitment-digest");
    let proof = prove(&mut prover, log_instances, &witness).unwrap();
    let mut verifier = TestChallenger::new();
    verifier.observe_bytes(b"commitment-digest");
    let opening = verify(log_instances, &proof, &mut verifier).unwrap();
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
}

fn fold(table: &[F128], r: F128) -> Vec<F128> {
    table
        .chunks(2)
        .map(|pair| pair[0] + r * (pair[0] + pair[1]))
        .collect()
}
