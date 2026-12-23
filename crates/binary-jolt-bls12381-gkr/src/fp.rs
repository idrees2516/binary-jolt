//! The base field `Fp` of BLS12-381 and the field-multiplication kernel's records:
//! the limb arithmetic every tower level and the pairing walk build on.

use binary_jolt_precompile_gkr::mul_netlist::{ModMulLayout, mod_mul_netlist};
use binary_jolt_precompile_gkr::netlist::Netlist;

/// The limb count of the field-kernel circuit: twelve 32-bit limbs cover the
/// field's 381 bits.
pub const FIELD_LIMBS: usize = 12;

/// The step circuit's boundary layout.
pub const FIELD_LAYOUT: ModMulLayout = ModMulLayout::new(FIELD_LIMBS);

/// The step circuit's boundary word count.
pub const BOUNDARY_WORDS: usize = FIELD_LAYOUT.words();

/// The BLS12-381 base field modulus, little-endian 32-bit limbs: the blst constant
/// `(z-1)^2·(z^4-z^2+1)/3 + z` with `z = -0xd201000000010000`.
#[rustfmt::skip]
pub const BLS12_381_P: [u32; FIELD_LIMBS] = [
    0xffff_aaab, 0xb9fe_ffff, 0xb153_ffff, 0x1eab_fffe, 0xf6b0_f624, 0x6730_d2a0,
    0xf385_12bf, 0x6477_4b84, 0x434b_acd7, 0x4b1b_a7b6, 0x397f_e69a, 0x1a01_11ea,
];

/// The subgroup order `r = z^4 - z^2 + 1`, little-endian 32-bit limbs.
#[rustfmt::skip]
pub const BLS12_381_R: [u32; 8] = [
    0x0000_0001, 0xffff_ffff, 0xfffe_5bfe, 0x53bd_a402, 0x09a1_d805, 0x3339_d808,
    0x299d_7d48, 0x73ed_a753,
];

/// One field element as limbs.
pub type Field = [u32; FIELD_LIMBS];

/// One modular-multiplication step's record over the field, the kernel's unit of work:
/// the record commits the operands, the product, the quotient and the remainder, and
/// the netlist checks `P = A·B` and `P = Q·M + R` at the bit level.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StepTrace {
    /// The left operand.
    pub a: Field,
    /// The right operand.
    pub b: Field,
    /// The field modulus.
    pub m: Field,
    /// The product `P = A·B`, twenty-four limbs.
    pub p: Vec<u32>,
    /// The quotient `Q = P div M`.
    pub q: Field,
    /// The remainder `R = A·B mod M`.
    pub r: Field,
}

/// One field multiplication: the record and the remainder, the value the tower uses.
pub fn field_mul(a: &Field, b: &Field) -> (Field, StepTrace) {
    let p = mul_limbs(a, b);
    let (q, r) = div_mod(&p, &BLS12_381_P);
    let pad = |mut v: Vec<u32>| {
        v.resize(FIELD_LIMBS, 0);
        let mut out = [0u32; FIELD_LIMBS];
        out.copy_from_slice(&v[..FIELD_LIMBS]);
        out
    };
    (
        pad(r.clone()),
        StepTrace {
            a: *a,
            b: *b,
            m: BLS12_381_P,
            p: p[..2 * FIELD_LIMBS].to_vec(),
            q: pad(q),
            r: pad(r),
        },
    )
}

/// One field squaring, the multiplication with both operands equal.
pub fn field_sqr(a: &Field) -> (Field, StepTrace) {
    field_mul(a, a)
}

/// The field addition `x + y mod p`.
pub fn field_add(x: &Field, y: &Field) -> Field {
    let mut out = [0u32; FIELD_LIMBS];
    let mut carry: u64 = 0;
    for k in 0..FIELD_LIMBS {
        let t = u64::from(x[k]) + u64::from(y[k]) + carry;
        out[k] = t as u32;
        carry = t >> 32;
    }
    if carry > 0 || ge(&out, &BLS12_381_P) {
        sub_limbs(&mut out, &BLS12_381_P);
    }
    out
}

/// The field negation `-x mod p`.
pub fn field_neg(x: &Field) -> Field {
    if is_zero(x) {
        [0; FIELD_LIMBS]
    } else {
        let mut out = BLS12_381_P;
        sub_limbs(&mut out, x);
        out
    }
}

/// The field subtraction `x - y mod p`, `x ≥ y` avoided by the modulus's own wrap.
pub fn field_sub(x: &Field, y: &Field) -> Field {
    let neg_y = field_neg(y);
    field_add(x, &neg_y)
}

/// The multiplicative inverse `x^(p-2) mod p`, binary exponentiation, every squaring and
/// every multiplication one record. Returns the inverse and the walk's records.
pub fn field_inv(x: &Field) -> (Field, Vec<StepTrace>) {
    // p - 2, little-endian limbs: the exponent's bit string walked high to low.
    let mut e = BLS12_381_P;
    let mut two = [0u32; FIELD_LIMBS];
    two[0] = 2;
    sub_limbs(&mut e, &two);
    let (out, records) = field_pow(x, &e);
    (out, records)
}

/// The binary exponentiation `x^e mod p`, skipping the exponent's leading zeros: every
/// squaring and every multiplication one record. Returns the power and the walk's records.
pub fn field_pow(x: &Field, e: &Field) -> (Field, Vec<StepTrace>) {
    let bits = 32 * FIELD_LIMBS - leading_zeros(e);
    let mut acc: Field = [0; FIELD_LIMBS];
    acc[0] = 1;
    let mut records = Vec::with_capacity(2 * bits);
    for k in (0..bits).rev() {
        let (squared, record) = field_sqr(&acc);
        acc = squared;
        records.push(record);
        if bit(e, k) {
            let (product, record) = field_mul(&acc, x);
            acc = product;
            records.push(record);
        }
    }
    (acc, records)
}

/// Whether the limb vector is zero.
pub fn is_zero(x: &[u32]) -> bool {
    x.iter().all(|&w| w == 0)
}

/// The product of two limb vectors, schoolbook.
pub fn mul_limbs(x: &[u32], y: &[u32]) -> Vec<u32> {
    let mut out = vec![0u32; x.len() + y.len()];
    for (i, &xi) in x.iter().enumerate() {
        let mut carry: u64 = 0;
        for (j, &yj) in y.iter().enumerate() {
            let t = u64::from(xi) * u64::from(yj) + u64::from(out[i + j]) + carry;
            out[i + j] = t as u32;
            carry = t >> 32;
        }
        let mut k = i + y.len();
        while carry > 0 {
            let t = u64::from(out[k]) + carry;
            out[k] = t as u32;
            carry = t >> 32;
            k += 1;
        }
    }
    out
}

/// The leading zeros of a limb vector, in bits.
fn leading_zeros(x: &[u32]) -> usize {
    for (k, &word) in x.iter().rev().enumerate() {
        if word != 0 {
            return 32 * k + word.leading_zeros() as usize;
        }
    }
    32 * x.len()
}

/// The bit length of a limb vector.
fn bit_len(x: &[u32]) -> usize {
    32 * x.len() - leading_zeros(x)
}

/// The bit `k` of a limb vector.
fn bit(x: &[u32], k: usize) -> bool {
    x.get(k / 32).map_or(false, |w| (w >> (k % 32)) & 1 == 1)
}

/// The subtraction `x - y`, `x ≥ y`, in place.
pub fn sub_limbs(x: &mut [u32], y: &[u32]) {
    let mut borrow: i64 = 0;
    for (k, cell) in x.iter_mut().enumerate() {
        let yk = y.get(k).copied().unwrap_or(0);
        let diff = i64::from(*cell) - i64::from(yk) - borrow;
        *cell = diff as u32;
        borrow = if diff < 0 { 1 } else { 0 };
    }
}

/// The comparison `x ≥ y`.
pub fn ge(x: &[u32], y: &[u32]) -> bool {
    let len = x.len().max(y.len());
    for k in (0..len).rev() {
        let a = x.get(k).copied().unwrap_or(0);
        let b = y.get(k).copied().unwrap_or(0);
        if a != b {
            return a > b;
        }
    }
    true
}

/// The floor division and remainder, restoring bit by bit.
pub fn div_mod(x: &[u32], y: &[u32]) -> (Vec<u32>, Vec<u32>) {
    let mut q = vec![0u32; x.len()];
    let mut r: Vec<u32> = vec![0];
    for k in (0..bit_len(x)).rev() {
        let mut carry_in = bit(x, k) as u32;
        for cell in r.iter_mut() {
            let carry_out = (*cell >> 31) & 1;
            *cell = (*cell << 1) | carry_in;
            carry_in = carry_out;
        }
        if carry_in == 1 {
            r.push(1);
        }
        if ge(&r, y) {
            sub_limbs(&mut r, y);
            q[k / 32] |= 1 << (k % 32);
        }
    }
    (q, r)
}

/// The field-kernel circuit's fixed netlist.
pub fn step_netlist() -> Netlist {
    mod_mul_netlist(FIELD_LIMBS)
}

#[cfg(test)]
#[allow(missing_docs)]
pub mod tests {
    use super::*;

    // keep: (a) the base field's arithmetic matches the Python cross-checked values
    #[test]
    fn base_field_matches_the_reference() {
        let a = field_from_hex(
            "0x099b9895928f8c898683807d7a7774716e6b6865625f5c595653504d4a4744413e3b3835322f2c292623201d1a171411",
        );
        let b = field_from_hex(
            "0x0a794a1becbd8e5f3001d2a3744516e7b8895a2bfccd9e6f4011e2b3845526f7c8996a3b0cddae7f5021f2c394653607",
        );
        assert_eq!(
            field_hex(&field_add(&a, &a)),
            "0x1337312b251f19130d0700faf4eee8e2dcd6d0cac4beb8b2aca6a09a948e88827c76706a645e58524c46403a342e2822"
        );
        let (product, _) = field_mul(&a, &b);
        assert_eq!(
            field_hex(&product),
            "0x16f1e8da93e43a13af49782c373843771b314278a48d0ca7cdbfa504630940828d2a724770d9e1c052fadcd63219c9a4"
        );
        let (square, _) = field_sqr(&a);
        assert_eq!(
            field_hex(&square),
            "0x0a00aa25ae4b5530036e4e53fbdcc7ab17ce4d87e174bdc30d250fef6898920381dd9957309a0bba6cd1ba886ea52441"
        );
    }

    // keep: (b) the inverse of one is one, and the inverse round trip closes
    #[test]
    fn inverse_round_trips() {
        let mut one = [0u32; FIELD_LIMBS];
        one[0] = 1;
        let (inv, _) = field_inv(&one);
        assert_eq!(inv, one);
        let a = field_from_hex(
            "0x099b9895928f8c898683807d7a7774716e6b6865625f5c595653504d4a4744413e3b3835322f2c292623201d1a171419",
        );
        let (inv, _) = field_inv(&a);
        let (back, _) = field_mul(&inv, &a);
        assert_eq!(back, one);
    }

    /// The field element of a big-endian hex string.
    pub fn field_from_hex(hex: &str) -> Field {
        let digits = hex.strip_prefix("0x").unwrap_or(hex);
        let mut out = [0u32; FIELD_LIMBS];
        for (k, chunk) in digits.as_bytes().rchunks(8).enumerate() {
            let text = core::str::from_utf8(chunk).expect("hex");
            out[k] = u32::from_str_radix(text, 16).expect("hex limbs");
        }
        out
    }

    /// The field element as a big-endian hex string, `0x`-prefixed.
    pub fn field_hex(x: &Field) -> String {
        let mut out = String::new();
        for &word in x.iter().rev() {
            out.push_str(&format!("{word:08x}"));
        }
        format!("0x{out}")
    }
}
