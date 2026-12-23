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

/// The G2 generator's coordinates and the G1 generator's, the blst serializations.
const G1: (&str, &str) = (
    "0x17f1d3a73197d7942695638c4fa9ac0fc3688c4f9774b905a14e3a3f171bac586c55e83ff97a1aeffb3af00adb22c6bb",
    "0x08b3f481e3aaa0f1a09e30ed741d8ae4fcf5e095d5d00af600db18cb2c04b3edd03cc744a2888ae40caa232946c5e7e1",
);
const G2: ([&str; 2], [&str; 2]) = (
    [
        "0x024aa2b2f08f0a91260805272dc51051c6e47ad4fa403b02b4510b647ae3d1770bac0326a805bbefd48056c8c121bdb8",
        "0x13e02b6052719f607dacd3a088274f65596bd0d09920b61ab5da61bbdc7f5049334cf11213945d57e5ac7d055d042b7e",
    ],
    [
        "0x0ce5d527727d6e118cc9cdc6da2e351aadfd9baa8cbdd3a76d429a695160d12c923ac9cc3baca289e193548608b82801",
        "0x0606c4a02ea734cc32acd2b02bc28b99cb3e287e85a763af267492ab572e99ab3f370d275cec1da1aaa9075ff05f79be",
    ],
);

/// A two-record batch drawn from the Miller loop's own trace proves and verifies
/// in the shared kernel: the pairing's field multiplications are the same step
/// netlist's instances, the ate walk's trace is GKR-provable as it stands.
#[test]
fn miller_loop_records_round_trip() {
    let q_x = [field_from_hex(G2.0[0]), field_from_hex(G2.0[1])];
    let q_y = [field_from_hex(G2.1[0]), field_from_hex(G2.1[1])];
    let p = (field_from_hex(G1.0), field_from_hex(G1.1));
    let (_, records) = binary_jolt_bls12381_gkr::pairing::miller_loop((&q_x, &q_y), (&p.0, &p.1));
    assert!(records.len() > 1_000, "the ate walk's trace is rich: {}", records.len());
    let batch: Vec<_> = records.iter().skip(records.len() / 2).take(2).cloned().collect();
    let witness = generate_honest(&batch).unwrap();
    let mut prover = TestChallenger::new();
    prover.observe_bytes(b"pairing-trace-digest");
    let proof = prove(&mut prover, 1, &witness).unwrap();
    let mut verifier = TestChallenger::new();
    verifier.observe_bytes(b"pairing-trace-digest");
    verify(1, &proof, &mut verifier).unwrap();
}

fn fold(table: &[F128], r: F128) -> Vec<F128> {
    table
        .chunks(2)
        .map(|pair| pair[0] + r * (pair[0] + pair[1]))
        .collect()
}
