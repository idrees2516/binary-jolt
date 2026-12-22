//! Prints the BLS12-381 reference values the wrapper crate's tests pin: the base-field
//! and quadratic-extension arithmetic samples, the generators, and one full ate pairing —
//! the Miller-loop output and the final exponentiation's — from `blst`'s own arithmetic,
//! the arbiter the from-scratch kernel checks against.
//!
//! `bls-vectors` writes one `key: value` line per stdout line; the wrapper crate's tests
//! carry the values as constants, so the reference never enters the main workspace's
//! lockfile.

/// One big-endian Fp word printed as hex, the bytes in their true order.
fn fp_hex(x: &[u8; 48]) -> String {
    x.iter().map(|b| format!("{b:02x}")).collect()
}

/// The big-endian serialization of one Fp, through the flat C binding.
fn fp_hex_of(x: &blst::blst_fp) -> String {
    let mut out = [0u8; 48];
    unsafe { blst::blst_bendian_from_fp(out.as_mut_ptr(), x) };
    fp_hex(&out)
}

/// The big-endian serialization of one Fp2's two coefficients.
fn fp2_hex_of(x: &blst::blst_fp2) -> String {
    format!("{} {}", fp_hex_of(&x.fp[0]), fp_hex_of(&x.fp[1]))
}

/// The 576-byte serialization as twelve 48-byte big-endian Fp words.
fn fp12_hex(x: &[u8; 576]) -> String {
    (0..12)
        .map(|k| fp_hex(x[k * 48..(k + 1) * 48].try_into().unwrap()))
        .collect::<Vec<_>>()
        .join(" ")
}

fn main() {
    unsafe {
        // The base field samples: two canonical Fp elements from byte patterns whose
        // top byte keeps the value below the modulus.
        let mut a = blst::blst_fp::default();
        let mut b = blst::blst_fp::default();
        let a_be: [u8; 48] = {
            let mut bytes = [0u8; 48];
            for (k, byte) in bytes.iter_mut().enumerate() {
                *byte = if k == 0 { 0x09 } else { 0x11 + 3 * k as u8 };
            }
            bytes
        };
        let b_be: [u8; 48] = {
            let mut bytes = [0u8; 48];
            for (k, byte) in bytes.iter_mut().enumerate() {
                *byte = if k == 0 {
                    0x0A
                } else {
                    0x2Fu8.wrapping_mul(k as u8).wrapping_add(7)
                };
            }
            bytes
        };
        blst::blst_fp_from_bendian(&mut a, a_be.as_ptr());
        blst::blst_fp_from_bendian(&mut b, b_be.as_ptr());

        let mut sum = blst::blst_fp::default();
        blst::blst_fp_add(&mut sum, &a, &a);
        let mut prod = blst::blst_fp::default();
        blst::blst_fp_mul(&mut prod, &a, &b);
        let mut sq = blst::blst_fp::default();
        blst::blst_fp_sqr(&mut sq, &a);
        println!("fp.a: 0x{}", fp_hex_of(&a));
        println!("fp.b: 0x{}", fp_hex_of(&b));
        println!("fp.add: 0x{}", fp_hex_of(&sum));
        println!("fp.mul: 0x{}", fp_hex_of(&prod));
        println!("fp.sqr: 0x{}", fp_hex_of(&sq));

        // The quadratic extension samples.
        let a2 = blst::blst_fp2 { fp: [a, b] };
        let b2 = blst::blst_fp2 { fp: [b, a] };
        let mut f2s = blst::blst_fp2::default();
        blst::blst_fp2_sqr(&mut f2s, &a2);
        let mut f2m = blst::blst_fp2::default();
        blst::blst_fp2_mul(&mut f2m, &a2, &b2);
        let mut f2a = blst::blst_fp2::default();
        blst::blst_fp2_add(&mut f2a, &a2, &b2);
        println!("fp2.sqr: [{}]", fp2_hex_of(&f2s));
        println!("fp2.mul: [{}]", fp2_hex_of(&f2m));
        println!("fp2.add: [{}]", fp2_hex_of(&f2a));

        // The G1 generator, affine.
        let g1a = *blst::blst_p1_affine_generator();
        println!("g1.x: 0x{}", fp_hex_of(&g1a.x));
        println!("g1.y: 0x{}", fp_hex_of(&g1a.y));

        // The G2 generator, affine.
        let g2a = *blst::blst_p2_affine_generator();
        println!("g2.x: [{}]", fp2_hex_of(&g2a.x));
        println!("g2.y: [{}]", fp2_hex_of(&g2a.y));

        // One full ate pairing of the generators: the Miller-loop output and the final
        // exponentiation's, both serialized as twelve big-endian Fp words.
        let miller = blst::blst_fp12::miller_loop(&g2a, &g1a);
        let paired = miller.final_exp();
        println!("miller.g1g2: [{}]", fp12_hex(&miller.to_bendian()));
        println!("pairing.g1g2: [{}]", fp12_hex(&paired.to_bendian()));
        println!("pairing.in_group: {}", paired.in_group() as u8);

        // The naive final exponentiation over blst's own multiplication with the true
        // `(p^12 - 1) / r`: the arbiter that says whether blst's final_exp is the naive
        // power of its own Miller output.
        let naive = {
            const LAMBDA: [u32; 135] = [
                0x5df57510, 0xc0bcb9b5, 0xe68bfb24, 0x25f98630, 0xfbd5f489, 0x4406fbc8,
                0xd12191a0, 0x8e2f8491, 0x0a6f8069, 0x3e9d7165, 0x1d4cab80, 0x226c2f01,
                0x17489119, 0x67f67c47, 0xd88592d7, 0xaf3f881b, 0xeed2161d, 0x1a67e49e,
                0x69aeb218, 0xe5b78c78, 0x043f7bbc, 0xf6539314, 0xf2701aae, 0x73f62537,
                0xe9622d2a, 0xaff1c910, 0x92caa9d4, 0x62833134, 0xbea83d19, 0x2e2f3ec2,
                0xb02faa73, 0xa4c7e79f, 0xd7961be1, 0x6c49637f, 0xe8817745, 0x08e88adc,
                0x36399917, 0x35de3f7a, 0x31759c36, 0x9c1d9f7c, 0x4ea820b0, 0xfa9e13c2,
                0xa403577d, 0x3fc56947, 0xfc5cceb7, 0xa4c1b6dc, 0x7066bca6, 0x1bbd8136,
                0x0bc62775, 0x0418a3ef, 0xa9f9e010, 0x49bf9b71, 0x7db60b17, 0x51129109,
                0xe5308f1c, 0x498345c6, 0x9dadd7c2, 0x6d8823b1, 0xd556952c, 0x92004ced,
                0xc03ef195, 0x4c6bec3e, 0x044ce6ad, 0x0a1fad20, 0xcd15948d, 0xc55d3109,
                0x2c3f0bd0, 0x334f46c0, 0x34c05739, 0x3b5a62eb, 0x1d1676a5, 0x72453841,
                0xd0463434, 0x127a1b5a, 0xc85b0129, 0x61a474c5, 0x86ef965e, 0x8dfc8e28,
                0x459f1243, 0x96532fef, 0xcdc10412, 0x40ee7169, 0xb74bb22a, 0x9c40a68e,
                0xf4684d0b, 0x25118790, 0xc8d4c01f, 0x596bc293, 0x27611212, 0x1064837f,
                0xbf24dde4, 0x077ffb10, 0xcd2b01f3, 0xc49f570b, 0x4c374693, 0x1a0c5bf2,
                0x9bc73ab6, 0x350da535, 0xe4d7acdd, 0xd2670d93, 0x6e1ab656, 0xd39099b8,
                0x978e2b0d, 0x19328148, 0x386b0e88, 0xb113f414, 0x630d9aa4, 0x07a0dce2,
                0x93753318, 0xa927e7bb, 0xad49466f, 0xe347aa68, 0x106feaf4, 0x1c0ad0d6,
                0xff3a0f0f, 0xc872ee83, 0xa660835c, 0x074e43b9, 0xe9cfee9a, 0xc0aadff5,
                0xc7deada9, 0x30698e8c, 0xab353f2c, 0xd1073776, 0xbadc3a43, 0x17848517,
                0x3f8d14a9, 0x7363baa1, 0x7d4507d0, 0xd4977b3f, 0x89ee0193, 0x496a1c0a,
                0xe1bda9c0, 0xdcc825b7, 0x02ee1db5,
            ];
            let top = LAMBDA
                .iter()
                .rposition(|&w| w != 0)
                .map(|k| 32 * k + 32 - LAMBDA[k].leading_zeros() as usize)
                .unwrap_or(0);
            let mut acc = blst::blst_fp12::default();
            for k in (0..top).rev() {
                acc = acc * acc;
                if (LAMBDA[k / 32] >> (k % 32)) & 1 == 1 {
                    acc = acc * miller;
                }
            }
            acc
        };
        println!("naive_matches_final_exp: {}", naive == paired);
        // The orders: paired^r and naive^r, both through the same naive loop.
        let r_limbs: [u32; 8] = [
            0x0000_0001, 0xffff_ffff, 0xfffe_5bfe, 0x53bd_a402, 0x09a1_d805, 0x3339_d808,
            0x299d_7d48, 0x73ed_a753,
        ];
        let pow = |base: &blst::blst_fp12, exp: &[u32]| {
            let top = exp.iter().rposition(|&w| w != 0)
                .map(|k| 32 * k + 32 - exp[k].leading_zeros() as usize).unwrap_or(0);
            let mut acc = blst::blst_fp12::default();
            for k in (0..top).rev() {
                acc = acc * acc;
                if (exp[k / 32] >> (k % 32)) & 1 == 1 {
                    acc = acc * *base;
                }
            }
            acc
        };
        let paired_r = pow(&paired, &r_limbs);
        let naive_r = pow(&naive, &r_limbs);
        println!("paired_order_r_is_one: {}", paired_r == blst::blst_fp12::default());
        println!("naive_order_r_is_one: {}", naive_r == blst::blst_fp12::default());
        let miller_r = pow(&miller, &r_limbs);
        println!("miller_order_r_is_one: {}", miller_r == blst::blst_fp12::default());
    }
}
