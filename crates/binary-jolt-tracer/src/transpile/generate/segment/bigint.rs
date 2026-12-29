use std::fmt::Write;

use binary_jolt_isa::BigintFlavour;
use num_bigint::BigUint;

use super::super::literal;

const MASK62: u64 = (1_u64 << 62) - 1;

fn modulus_signed62(modulus: [u64; BigintFlavour::WORDS]) -> [u64; 5] {
    [
        modulus[0] & MASK62,
        ((modulus[0] >> 62) | (modulus[1] << 2)) & MASK62,
        ((modulus[1] >> 60) | (modulus[2] << 4)) & MASK62,
        ((modulus[2] >> 58) | (modulus[3] << 6)) & MASK62,
        modulus[3] >> 56,
    ]
}

fn odd_inv_mod_2_62(low: u64) -> u64 {
    let mut inv = low;
    for _ in 0..5 {
        inv = inv.wrapping_mul(2_u64.wrapping_sub(low.wrapping_mul(inv)));
    }
    debug_assert_eq!(low.wrapping_mul(inv), 1);
    inv & MASK62
}

#[expect(clippy::unwrap_used, reason = "writing into a String cannot fail")]
pub(super) fn write_segment_bigint(output: &mut String) {
    output.push_str(
        "static const struct { uint64_t value[4], reciprocal[5]; int64_t mod62[5]; uint64_t modinv62; } segment_moduli[]={\n",
    );
    let radix_squared = BigUint::from(1_u8) << (2 * BigintFlavour::WORDS * u64::BITS as usize);
    for flavour in BigintFlavour::all().filter(|flavour| !flavour.is_inverse()) {
        let modulus = flavour.modulus();
        let bytes: Vec<_> = modulus.into_iter().flat_map(u64::to_le_bytes).collect();
        let mut reciprocal = (&radix_squared / BigUint::from_bytes_le(&bytes)).to_u64_digits();
        reciprocal.resize(BigintFlavour::WORDS + 1, 0);
        let mod62 = modulus_signed62(modulus);
        let modinv62 = odd_inv_mod_2_62(modulus[0]);
        let literal_words = |words: &[u64]| {
            words
                .iter()
                .copied()
                .map(literal)
                .collect::<Vec<_>>()
                .join(",")
        };
        let signed_words = mod62
            .iter()
            .map(|word| format!("INT64_C({word})"))
            .collect::<Vec<_>>()
            .join(",");
        writeln!(
            output,
            "[{}]={{{{{}}},{{{}}},{{{}}},{}}},",
            flavour.prime_slot(),
            literal_words(&modulus),
            literal_words(&reciprocal),
            signed_words,
            literal(modinv62),
        )
        .unwrap();
    }
    output.push_str("};\n");
    output.push_str(include_str!("bigint.h"));
}
