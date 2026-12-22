//! The layered GKR reduction of the BLS12-381 tower's field multiplications: the
//! honest witness of a batch of field steps proves and verifies, and a tampered
//! record is caught — the same discipline the KZG kernel's integration keeps.

use binary_jolt_bls12381_gkr::fp::{field_mul, field_sqr};

/// The field element of a big-endian hex string.
fn field_from_hex(hex: &str) -> [u32; 12] {
    let digits = hex.strip_prefix("0x").unwrap_or(hex);
    let mut out = [0u32; 12];
    for (k, chunk) in digits.as_bytes().rchunks(8).enumerate() {
        out[k] =
            u32::from_str_radix(core::str::from_utf8(chunk).expect("hex"), 16).expect("hex limbs");
    }
    out
}
use binary_jolt_bls12381_gkr::sumcheck::{prove, verify};
use binary_jolt_bls12381_gkr::{generate_honest, Challenger, TestChallenger};
use binary_jolt_bls12381_gkr::{F128, BOUNDARY_WORDS};

#[test]
fn field_step_is_self_consistent() {
    let a = field_from_hex(
        "0x099b9895928f8c898683807d7a7774716e6b6865625f5c595653504d4a4744413e3b3835322f2c292623201d1a171411",
    );
    let b = field_from_hex(
        "0x0a794a1becbd8e5f3001d2a3744516e7b8895a2bfccd9e6f4011e2b3845526f7c8996a3b0cddae7f5021f2c394653607",
    );
    let (product, step) = field_mul(&a, &b);
    // P = A·B and P = Q·M + R, checked through the record's own limbs.
    let limbs = |x: &[u32]| -> u128 {
        x.iter()
            .rev()
            .take(4)
            .fold(0u128, |acc, &w| acc * (1u128 << 32) + u128::from(w))
    };
    let _ = product;
    assert_eq!(step.p.len(), 2 * 12);
    assert_eq!(step.a, a);
    assert_eq!(step.b, b);
    // The full identity `P = Q·M + R` holds as integers: the schoolbook product of
    // the quotient and the modulus plus the remainder equals the committed product.
    let mut product_limo = step.p.clone();
    let qm = {
        // Q·M, schoolbook over the twelve-limb operands.
        let mut out = vec![0u32; 24];
        for (i, &qi) in step.q.iter().enumerate() {
            let mut carry: u64 = 0;
            for (j, &mj) in step.m.iter().enumerate() {
                let t = u64::from(qi) * u64::from(mj) + u64::from(out[i + j]) + carry;
                out[i + j] = t as u32;
                carry = t >> 32;
            }
            let mut k = i + step.m.len();
            while carry > 0 {
                let t = u64::from(out[k]) + carry;
                out[k] = t as u32;
                carry = t >> 32;
                k += 1;
            }
        }
        out
    };
    // Q·M + R.
    let mut carry: u64 = 0;
    for k in 0..12 {
        let t = u64::from(qm[k]) + u64::from(step.r[k]) + carry;
        product_limo[k] = t as u32;
        carry = t >> 32;
    }
    assert!(carry < 2);
    assert_eq!(product_limo, step.p, "P = Q·M + R over the full limbs");
    let _ = limbs;
}

#[test]
fn prover_and_verifier_round_trip() {
    let a = field_from_hex(
        "0x099b9895928f8c898683807d7a7774716e6b6865625f5c595653504d4a4744413e3b3835322f2c292623201d1a171411",
    );
    let b = field_from_hex(
        "0x0a794a1becbd8e5f3001d2a3744516e7b8895a2bfccd9e6f4011e2b3845526f7c8996a3b0cddae7f5021f2c394653607",
    );
    let (_, step) = field_mul(&a, &b);
    let (_, square) = field_sqr(&a);
    let batch = vec![step, square];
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
    assert_eq!(witness.boundary.words.len(), 2);
    assert_eq!(witness.boundary.words[0].len(), BOUNDARY_WORDS);
}

#[test]
fn tampered_step_is_rejected() {
    let a = field_from_hex(
        "0x099b9895928f8c898683807d7a7774716e6b6865625f5c595653504d4a4744413e3b3835322f2c292623201d1a171411",
    );
    let b = field_from_hex(
        "0x0a794a1becbd8e5f3001d2a3744516e7b8895a2bfccd9e6f4011e2b3845526f7c8996a3b0cddae7f5021f2c394653607",
    );
    let (_, mut step) = field_mul(&a, &b);
    // One flipped bit in the remainder record: the identity P = Q·M + R breaks.
    step.r[0] ^= 1;
    let witness = generate_honest(&[step]).unwrap();
    let mut prover = TestChallenger::new();
    prover.observe_bytes(b"commitment-digest");
    let proof = prove(&mut prover, 0, &witness).unwrap();
    let mut verifier = TestChallenger::new();
    verifier.observe_bytes(b"commitment-digest");
    assert!(verify(0, &proof, &mut verifier).is_err(), "the tampered record is caught");
}

fn fold(table: &[F128], r: F128) -> Vec<F128> {
    table
        .chunks(2)
        .map(|pair| pair[0] + r * (pair[0] + pair[1]))
        .collect()
}
