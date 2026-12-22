//! GF(2^255 - 19) on five `u64` limbs of 51 bits each, the field the commonware `curve25519`
//! crate's portable backend works over.
//!
//! Limbs stay weakly reduced between operations: limbs 1..4 stay below 2^51, limb 0 below
//! 2^51 + 19. [`Field::canonical`] gives limbs every equal field element shares.

/// The mask of one limb's 51 bits.
pub const MASK51: u64 = (1 << 51) - 1;

/// A field element of GF(2^255 - 19) in five 51-bit limbs, little-endian.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Field(pub [u64; 5]);

impl Field {
    /// The field's zero.
    pub const ZERO: Field = Field([0; 5]);
    /// The field's one.
    pub const ONE: Field = Field([1, 0, 0, 0, 0]);

    /// Builds a field element from a small integer.
    pub const fn from_u64(x: u64) -> Field {
        Field([x & MASK51, 0, 0, 0, 0])
    }

    /// The curve constant `d = -121665/121666`, computed limbs (hex from the exact value).
    pub const D: Field = Field([
        0x34dca135978a3,
        0x1a8283b156ebd,
        0x5e7a26001c029,
        0x739c663a03cbb,
        0x52036cee2b6ff,
    ]);

    /// `sqrt(-1) = 2^((p-1)/4)`, computed limbs.
    pub const SQRT_M1: Field = Field([
        0x61b274a0ea0b0,
        0xd5a5fc8f189d,
        0x7ef5e9cbd0c60,
        0x78595a6804c9e,
        0x2b8324804fc1d,
    ]);

    /// The additive inverse's helper: the limbs of `p`.
    const P: [u64; 5] = [(1 << 51) - 19, MASK51, MASK51, MASK51, MASK51];

    /// Adds `other` in place, leaving weakly reduced limbs.
    #[inline(always)]
    pub fn add(&mut self, other: &Field) {
        let mut carry: u64 = 0;
        for (a, b) in self.0.iter_mut().zip(other.0.iter()) {
            let sum = (*a as u128) + (*b as u128) + (carry as u128);
            *a = (sum as u64) & MASK51;
            carry = (sum >> 51) as u64;
        }
        // A carry out of limb 4 folds 2^255 = p + 19 back as +19.
        self.0[0] += 19 * carry;
    }

    /// Subtracts `other` in place: `self + (p - other)` mod p.
    #[inline(always)]
    pub fn sub(&mut self, other: &Field) {
        let complement = p_minus(&other.canonical());
        self.add(&Field(complement));
    }

    /// Negates in place: zero stays zero.
    #[inline(always)]
    pub fn negate(&mut self) {
        let c = self.canonical();
        if c == [0; 5] {
            *self = Field::ZERO;
        } else {
            *self = Field(p_minus(&c));
        }
    }

    /// Multiplies by `other`, leaving weakly reduced limbs.
    #[inline(always)]
    pub fn mul(&self, other: &Field) -> Field {
        // The 25 limb products, accumulated into lanes of 128 bits; limbs 5..8 fold with
        // 2^255 = 19.
        let mut t = [0u128; 9];
        for i in 0..5 {
            let a = self.0[i] as u128;
            if a == 0 {
                continue;
            }
            for j in 0..5 {
                t[i + j] += a * other.0[j] as u128;
            }
        }
        let mut f = [0u128; 5];
        for k in 0..9 {
            if k < 5 {
                f[k] += t[k];
            } else {
                f[k - 5] += 19 * t[k];
            }
        }
        fold(f)
    }

    /// Squares, leaving weakly reduced limbs.
    #[inline(always)]
    pub fn square(&self) -> Field {
        self.mul(self)
    }

    /// Raises to the power `exponent` (a 255-bit little-endian integer), bit by bit.
    pub fn pow(&self, exponent: &[u64; 5]) -> Field {
        let mut acc = Field::ONE;
        // Five 51-bit limbs hold bits 0..254: the scan starts below the top bit's place.
        let mut k = 254;
        while k >= 0 {
            if exponent_bit(exponent, k) {
                break;
            }
            k -= 1;
        }
        // The exponent is zero: the result is one.
        if k < 0 {
            return Field::ONE;
        }
        while k >= 0 {
            acc = acc.square();
            if exponent_bit(exponent, k) {
                acc = acc.mul(self);
            }
            k -= 1;
        }
        acc
    }

    /// The multiplicative inverse, `self^(p-2)`; zero for zero.
    pub fn invert(&self) -> Field {
        // p - 2 = 2^255 - 21.
        self.pow(&[(1 << 51) - 21, MASK51, MASK51, MASK51, MASK51])
    }

    /// The exponent `(p - 5) / 8 = 2^252 - 3` of the decompression square-root step.
    pub const EXP_P5_8: [u64; 5] = [(1 << 51) - 3, MASK51, MASK51, MASK51, (1 << 48) - 1];

    /// The exponent `(p - 1) / 4 = 2^253 - 5` of the sqrt(-1) computation.
    pub const EXP_P1_4: [u64; 5] = [(1 << 51) - 5, MASK51, MASK51, MASK51, (1 << 49) - 1];

    /// Propagates limb carries so limbs 1..4 stay below 2^51 and limb 0 below 2^51 + 19.
    #[inline(always)]
    pub fn reduce(&mut self) {
        let mut t = [
            self.0[0] as u128,
            self.0[1] as u128,
            self.0[2] as u128,
            self.0[3] as u128,
            self.0[4] as u128,
        ];
        *self = fold(t);
    }

    /// The canonical limbs: equal field elements give equal limbs, in [0, p).
    pub fn canonical(&self) -> [u64; 5] {
        let mut f = *self;
        f.reduce();
        // Subtract p when the weak value is p or more: a raw limbwise subtraction, valid
        // because the value is at least p.
        let v = &f.0;
        let ge = v[4] > Self::P[4]
            || (v[4] == Self::P[4] && v[3] > Self::P[3])
            || (v[4] == Self::P[4] && v[3] == Self::P[3] && v[2] > Self::P[2])
            || (v[4] == Self::P[4] && v[3] == Self::P[3] && v[2] == Self::P[2] && v[1] > Self::P[1])
            || (v[4] == Self::P[4]
                && v[3] == Self::P[3]
                && v[2] == Self::P[2]
                && v[1] == Self::P[1]
                && v[0] >= Self::P[0]);
        if ge {
            let mut r = [0i128; 5];
            let mut borrow: i128 = 0;
            for k in 0..5 {
                let d = (f.0[k] as i128) - (Self::P[k] as i128) - borrow;
                if d < 0 {
                    r[k] = d + (1 << 51);
                    borrow = 1;
                } else {
                    r[k] = d;
                    borrow = 0;
                }
            }
            // The value is at least p, so no final borrow remains.
            for k in 0..5 {
                f.0[k] = r[k] as u64;
            }
            f.reduce();
        }
        f.0
    }

    /// Whether two field elements are equal.
    #[inline]
    pub fn equals(&self, other: &Field) -> bool {
        self.canonical() == other.canonical()
    }

    /// Whether the element is zero.
    #[inline]
    pub fn is_zero(&self) -> bool {
        self.canonical() == [0; 5]
    }

    /// Loads 32 little-endian bytes: the top bit is ignored, the rest is taken mod p
    /// (non-canonical encodings accepted, ZIP215 semantics).
    pub fn from_bytes(bytes: &[u8; 32]) -> Field {
        let load8 = |b: &[u8]| -> u64 {
            let mut w = [0u8; 8];
            w.copy_from_slice(b);
            u64::from_le_bytes(w)
        };
        let limbs = [
            load8(&bytes[0..8]) & MASK51,
            (load8(&bytes[6..14]) >> 3) & MASK51,
            (load8(&bytes[12..20]) >> 6) & MASK51,
            (load8(&bytes[19..27]) >> 1) & MASK51,
            (load8(&bytes[24..32]) >> 12) & MASK51,
        ];
        let mut f = Field(limbs);
        f.reduce();
        f
    }
}

/// `p - c` for canonical limbs `c` below `p`; `p` itself for zero (still zero mod p).
/// The limb base is 2^51, so the borrow chain works on 128-bit lanes.
#[inline]
fn p_minus(c: &[u64; 5]) -> [u64; 5] {
    let mut r = [0i128; 5];
    let mut borrow: i128 = 0;
    for k in 0..5 {
        let d = (Field::P[k] as i128) - (c[k] as i128) - borrow;
        if d < 0 {
            r[k] = d + (1 << 51);
            borrow = 1;
        } else {
            r[k] = d;
            borrow = 0;
        }
    }
    // `c` below `p` leaves no final borrow.
    let mut out = [0u64; 5];
    for k in 0..5 {
        out[k] = r[k] as u64;
    }
    out
}

/// Folds the 128-bit accumulation lanes of one multiplication into weakly reduced limbs.
#[inline(always)]
fn fold(mut t: [u128; 5]) -> Field {
    // First carry chain: every lane under 2^51, the overflow leaves limb 4.
    let mut carry: u128 = 0;
    for lane in t.iter_mut() {
        *lane += carry;
        carry = *lane >> 51;
        *lane &= MASK51 as u128;
    }
    // The overflow beyond 2^255 comes back as 19 at limb 0.
    let top = 19 * carry;
    let t0 = t[0] + top;
    t[0] = t0 & MASK51 as u128;
    let mut c = t0 >> 51;
    // Second chain: c stays under 2^16, so each step carries at most 1.
    for k in 1..5 {
        let v = t[k] + c;
        t[k] = v & MASK51 as u128;
        c = v >> 51;
    }
    // The final carry beyond limb 4 is at most 1: +19 at limb 0 keeps the weak bound.
    let mut r = [0u64; 5];
    for k in 0..5 {
        r[k] = t[k] as u64;
    }
    r[0] += 19 * (c as u64);
    Field(r)
}

/// Bit `i` of a five-limb little-endian integer, each limb 51 bits wide.
#[inline(always)]
fn exponent_bit(e: &[u64; 5], i: i64) -> bool {
    (e[(i / 51) as usize] >> (i % 51)) & 1 == 1
}

impl core::ops::Add for Field {
    type Output = Field;
    #[inline(always)]
    fn add(self, rhs: Field) -> Field {
        let mut r = self;
        Field::add(&mut r, &rhs);
        r
    }
}

impl core::ops::Sub for Field {
    type Output = Field;
    #[inline(always)]
    fn sub(self, rhs: Field) -> Field {
        let mut r = self;
        Field::sub(&mut r, &rhs);
        r
    }
}

impl core::ops::Mul for Field {
    type Output = Field;
    #[inline(always)]
    fn mul(self, rhs: Field) -> Field {
        Field::mul(&self, &rhs)
    }
}

impl core::ops::Neg for Field {
    type Output = Field;
    #[inline(always)]
    fn neg(self) -> Field {
        let mut r = self;
        r.negate();
        r
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[cfg(not(target_os = "none"))]
    use alloc::format;
    #[cfg(not(target_os = "none"))]
    use alloc::string::ToString;

    fn fe(x: u64) -> Field {
        Field::from_u64(x)
    }

    #[test]
    fn field_identities() {
        let a = fe(0x1234_5678_9abc_def0 % 93);
        assert!(Field::mul(&a, &Field::ONE).equals(&a));
        assert!(Field::mul(&a, &Field::ZERO).is_zero());
        let inv = a.invert();
        assert!(Field::mul(&a, &inv).equals(&Field::ONE), "a * a^-1 == 1");
        assert!((a - a).is_zero());
        assert!((a + (-a)).is_zero(), "a + (-a) == 0");
        let mut z = Field::ZERO;
        z.negate();
        assert!(z.is_zero(), "-0 == 0");
    }

    #[test]
    fn field_two_inverse() {
        // 2 * inverse(2) == 1, the classic canary for reduction bugs.
        let two = fe(2);
        assert!(Field::mul(&two, &two.invert()).equals(&Field::ONE));
    }

    #[test]
    fn field_small_arithmetic() {
        for x in 1u64..60 {
            let a = fe(x);
            for y in 1u64..60 {
                let b = fe(y);
                let sum = a + b;
                assert!(sum.equals(&fe(x + y)), "{x}+{y}");
                let diff = a - b;
                // `x - y mod p`: small negatives come back as `p - (y - x)`.
                let mut expect = fe(x.abs_diff(y));
                if x < y {
                    expect.negate();
                }
                assert!(diff.equals(&expect), "{x}-{y}");
                assert!(Field::mul(&a, &b).equals(&fe(x * y)), "{x}*{y}");
            }
        }
    }

    #[test]
    fn field_curve_constant() {
        // 121666 * d + 121665 == 0 mod p defines d = -121665/121666.
        let lhs = Field::mul(&Field::from_u64(121666), &Field::D);
        let rhs = Field::from_u64(121665);
        assert!((lhs + rhs).is_zero(), "121666*d == -121665");
        // sqrt(-1)^2 + 1 == 0.
        let sq = Field::D.square();
        let _ = sq;
        let i2 = Field::SQRT_M1.square();
        assert!((i2 + Field::ONE).is_zero(), "sqrt(-1)^2 == -1");
    }

    #[test]
    fn field_from_bytes_ignores_top_bit() {
        let mut bytes = [0u8; 32];
        bytes[0] = 5;
        let a = Field::from_bytes(&bytes);
        let mut with_sign = bytes;
        with_sign[31] = 0x80;
        let b = Field::from_bytes(&with_sign);
        assert!(a.equals(&b), "the sign bit must not change y");
        assert!(a.equals(&fe(5)));
    }

    #[test]
    fn field_high_values_reduce() {
        // 2^255 - 20 is p - 1, one below zero: byte 0 is 0xec.
        let bytes = {
            let mut b = [0xffu8; 32];
            b[31] = 0x7f;
            b[0] = 0xec;
            b
        };
        let v = Field::from_bytes(&bytes);
        let mut one = v;
        one = one + Field::ONE;
        assert!(one.is_zero(), "p - 1 + 1 == 0");
        // 2^255 - 19 is p itself: zero, and adding five gives five.
        let bytes_p = {
            let mut b = [0xffu8; 32];
            b[31] = 0x7f;
            b[0] = 0xed;
            b
        };
        let mut five = Field::from_bytes(&bytes_p);
        assert!(five.is_zero(), "p == 0");
        five = five + fe(5);
        assert!(five.equals(&fe(5)), "p + 5 == 5");
    }
}
