//! The field tower of the EIP-2537 BLS12-381 precompile family — the quadratic, sextic
//! and duodecic extensions of the base field — and the ate pairing walk over it, as
//! layered GKR reductions over GF(2^128) through the precompile family's shared kernel.
//!
//! This crate is the interim finality wrapper, held at parity with the same cutover
//! zisk v1.5.0-alpha made — not the destination: the signature route this system
//! carries is fully hash-based (see `docs/reports/pq-hash-signatures.md`), the BLS
//! tower stays exactly as long as the ecosystem's transition state does.
//!
//! The EVM's Prague `0x0f` pairing check consumes the pairing
//! `∏ e(Pi, Qi) = 1` over the BLS12-381 curve, the same cutover the zisk final SNARK
//! made from BN254; this crate proves the arithmetic the check's own statement runs:
//! every field multiplication of the tower — the base field's Karatsuba limbs, the
//! quadratic extension's three-record multiplication, the sextic's six, the duodecic's
//! four sextic ones, the inversions' exponentiation walks and the Miller loop's and
//! the final exponentiation's — is one boundary row of the family's checked
//! big-multiplication netlist at twelve 32-bit limbs, `7·limbs` words: the operands,
//! the product, the quotient and the remainder, and the netlist checks the two integer
//! identities at the bit level.
//!
//! # Security
//!
//! The reduction is a completeness- and soundness-critical protocol without a
//! Fiat-Shamir analysis: the [`sumcheck::Challenger`] contract is the caller's, as in
//! the Keccak GKR. The returned [`sumcheck::Opening`] is an ordinary multilinear
//! evaluation of `Q`; authenticate it before accepting. No PCS is supplied.

#![deny(missing_docs)]
#![warn(clippy::match_same_arms, clippy::unnecessary_wraps)]

pub mod fp;
pub mod fp2;
pub mod fp6;
pub mod pairing;
pub mod sumcheck;
pub mod witness;

pub use binary_jolt_precompile_gkr::{ProveError, ShapeError, VerifierError};
pub use jolt_field::F128;
#[cfg(feature = "test-utils")]
pub use sumcheck::test_challenger::TestChallenger;
pub use sumcheck::{prove, prove_timed, verify, Challenger, Opening, Proof};
pub use witness::generate_honest;

/// The transcript domain label.
pub const BLS12381_GKR_DOMAIN: &[u8] = b"binary-jolt-bls12381-gkr-v1";

/// The field-kernel circuit's word count, one instance's row of the boundary table.
pub use fp::BOUNDARY_WORDS;

/// The exponent `(p^12 - 1) / r` of the final exponentiation, little-endian 32-bit
/// limbs, the Python cross-checked value: 4314 bits, 135 limbs.
#[rustfmt::skip]
pub const FINAL_EXPONENT: [u32; 135] = [
    0x5df5_7510, 0xc0bc_b9b5, 0xe68b_fb24, 0x25f9_8630, 0xfbd5_f489, 0x4406_fbc8,
    0xd121_91a0, 0x8e2f_8491, 0x0a6f_8069, 0x3e9d_7165, 0x1d4c_ab80, 0x226c_2f01,
    0x1748_9119, 0x67f6_7c47, 0xd885_92d7, 0xaf3f_881b, 0xeed2_161d, 0x1a67_e49e,
    0x69ae_b218, 0xe5b7_8c78, 0x043f_7bbc, 0xf653_9314, 0xf270_1aae, 0x73f6_2537,
    0xe962_2d2a, 0xaff1_c910, 0x92ca_a9d4, 0x6283_3134, 0xbea8_3d19, 0x2e2f_3ec2,
    0xb02f_aa73, 0xa4c7_e79f, 0xd796_1be1, 0x6c49_637f, 0xe881_7745, 0x08e8_8adc,
    0x3639_9917, 0x35de_3f7a, 0x3175_9c36, 0x9c1d_9f7c, 0x4ea8_20b0, 0xfa9e_13c2,
    0xa403_577d, 0x3fc5_6947, 0xfc5c_ceb7, 0xa4c1_b6dc, 0x7066_bca6, 0x1bbd_8136,
    0x0bc6_2775, 0x0418_a3ef, 0xa9f9_e010, 0x49bf_9b71, 0x7db6_0b17, 0x5112_9109,
    0xe530_8f1c, 0x4983_45c6, 0x9dad_d7c2, 0x6d88_23b1, 0xd556_952c, 0x9200_4ced,
    0xc03e_f195, 0x4c6b_ec3e, 0x044c_e6ad, 0x0a1f_ad20, 0xcd15_948d, 0xc55d_3109,
    0x2c3f_0bd0, 0x334f_46c0, 0x34c0_5739, 0x3b5a_62eb, 0x1d16_76a5, 0x7245_3841,
    0xd046_3434, 0x127a_1b5a, 0xc85b_0129, 0x61a4_74c5, 0x86ef_965e, 0x8dfc_8e28,
    0x459f_1243, 0x9653_2fef, 0xcdc1_0412, 0x40ee_7169, 0xb74b_b22a, 0x9c40_a68e,
    0xf468_4d0b, 0x2511_8790, 0xc8d4_c01f, 0x596b_c293, 0x2761_1212, 0x1064_837f,
    0xbf24_dde4, 0x077f_fb10, 0xcd2b_01f3, 0xc49f_570b, 0x4c37_4693, 0x1a0c_5bf2,
    0x9bc7_3ab6, 0x350d_a535, 0xe4d7_acdd, 0xd267_0d93, 0x6e1a_b656, 0xd390_99b8,
    0x978e_2b0d, 0x1932_8148, 0x386b_0e88, 0xb113_f414, 0x630d_9aa4, 0x07a0_dce2,
    0x9375_3318, 0xa927_e7bb, 0xad49_466f, 0xe347_aa68, 0x106f_eaf4, 0x1c0a_d0d6,
    0xff3a_0f0f, 0xc872_ee83, 0xa660_835c, 0x074e_43b9, 0xe9cf_ee9a, 0xc0aa_dff5,
    0xc7de_ada9, 0x3069_8e8c, 0xab35_3f2c, 0xd107_3776, 0xbadc_3a43, 0x1784_8517,
    0x3f8d_14a9, 0x7363_baa1, 0x7d45_07d0, 0xd497_7b3f, 0x89ee_0193, 0x496a_1c0a,
    0xe1bd_a9c0, 0xdcc8_25b7, 0x02ee_1db5,
];
