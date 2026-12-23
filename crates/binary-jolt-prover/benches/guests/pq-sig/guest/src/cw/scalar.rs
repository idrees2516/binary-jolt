//! Scalars modulo the Ed25519 group order `L = 2^252 + 27742317777372353535851937790883648493`,
//! held as four little-endian `u64` limbs.

/// The group order `L`, four little-endian limbs.
pub const L: [u64; 4] = [
    0x5812_631a_5cf5_d3ed,
    0x14de_f9de_a2f7_9cd6,
    0,
    0x1000_0000_0000_0000,
];

/// A scalar below `L`, four little-endian limbs.
#[derive(Clone, Copy, Debug)]
pub struct Scalar(pub [u64; 4]);

impl Scalar {
    /// Whether the 32 little-endian bytes hold a canonical scalar, below `L`.
    /// Non-canonical `s` is rejected by commonware's verifier (ZIP215).
    pub fn canonical(bytes: &[u8; 32]) -> Option<Scalar> {
        let mut limbs = [0u64; 4];
        for (limb, chunk) in limbs.iter_mut().zip(bytes.as_chunks::<8>().0) {
            *limb = u64::from_le_bytes(*chunk);
        }
        if less_than(&limbs, &L) {
            Some(Scalar(limbs))
        } else {
            None
        }
    }

    /// Bit `i`, zero the most significant: scalars stay under 2^253.
    #[inline(always)]
    pub fn bit(&self, i: u32) -> bool {
        if i >= 256 {
            return false;
        }
        (self.0[(i / 64) as usize] >> (i % 64)) & 1 == 1
    }

    /// The scalar as four limbs.
    pub fn limbs(&self) -> [u64; 4] {
        self.0
    }
}

/// Reduces the 64-byte little-endian SHA-512 output modulo `L` by long division,
/// one bit at a time: the remainder doubles per bit and subtracts `L` when it reaches it.
pub fn reduce512(bytes: &[u8; 64]) -> Scalar {
    let mut limbs = [0u64; 8];
    for (limb, chunk) in limbs.iter_mut().zip(bytes.as_chunks::<8>().0) {
        *limb = u64::from_le_bytes(*chunk);
    }
    // Peel the whole 256-bit words above the remainder's width first: the remainder is
    // under L < 2^253, so only bits 252 and below can settle in it; the 64 input bytes
    // give 512 bits. Shift in one bit at a time from the top of the highest word.
    let mut r = [0u64; 4];
    for i in (0..512).rev() {
        // r = 2r + bit i, then subtract L once if r >= L.
        let bit = (limbs[i / 64] >> (i % 64)) & 1;
        let mut carry = bit;
        for limb in r.iter_mut() {
            let next = *limb >> 63;
            *limb = (*limb << 1) | carry;
            carry = next;
        }
        if !less_than(&r, &L) {
            let mut borrow: u64 = 0;
            for k in 0..4 {
                let (d, b1) = r[k].overflowing_sub(L[k]);
                let (d, b2) = d.overflowing_sub(borrow);
                r[k] = d;
                borrow = (b1 as u64) | (b2 as u64);
            }
        }
    }
    Scalar(r)
}

/// Whether the little-endian limb vector `a` is below `b`.
fn less_than(a: &[u64; 4], b: &[u64; 4]) -> bool {
    for k in (0..4).rev() {
        if a[k] != b[k] {
            return a[k] < b[k];
        }
    }
    false
}

#[cfg(test)]
mod tests {
    use super::*;

    fn scalar(x: u64) -> Scalar {
        Scalar([x, 0, 0, 0])
    }

    #[test]
    fn canonical_bounds() {
        // L - 1 is canonical, L is not, and 2^253 - 1 is not.
        let mut l_minus_1 = [0u8; 32];
        let limbs = [
            L[0] - 1,
            L[1],
            L[2],
            L[3],
        ];
        for (chunk, limb) in l_minus_1.as_chunks_mut::<8>().0.iter_mut().zip(limbs) {
            *chunk = limb.to_le_bytes();
        }
        assert!(Scalar::canonical(&l_minus_1).is_some());
        let mut l_bytes = [0u8; 32];
        for (chunk, limb) in l_bytes.as_chunks_mut::<8>().0.iter_mut().zip(L) {
            *chunk = limb.to_le_bytes();
        }
        assert!(Scalar::canonical(&l_bytes).is_none());
        let mut top = [0u8; 32];
        top[31] = 0x20;
        assert!(Scalar::canonical(&top).is_none(), "2^253 is over L");
    }

    #[test]
    fn reduce_small_values() {
        // Reducing zero stays zero, and a 512-bit value below L is itself.
        let mut bytes = [0u8; 64];
        assert!(reduce512(&bytes).limbs() == [0; 4]);
        bytes[0] = 42;
        assert!(reduce512(&bytes).limbs() == [42, 0, 0, 0]);
    }

    #[test]
    fn reduce_l_is_zero() {
        // L itself reduces to zero: L's limbs in the first 32 bytes.
        let mut bytes = [0u8; 64];
        for (chunk, limb) in bytes.as_chunks_mut::<8>().0.iter_mut().zip(L) {
            *chunk = limb.to_le_bytes();
        }
        assert!(reduce512(&bytes).limbs() == [0, 0, 0, 0]);
    }

    #[test]
    fn reduce_l_plus_one() {
        let mut bytes = [0u8; 64];
        for (chunk, limb) in bytes.as_chunks_mut::<8>().0.iter_mut().zip(L) {
            *chunk = limb.to_le_bytes();
        }
        bytes[0] += 1;
        assert!(reduce512(&bytes).limbs() == [1, 0, 0, 0]);
    }

    #[test]
    fn reduce_two_l() {
        // 2L reduces to zero: one addition of L to L.
        let mut l2 = [0u64; 4];
        let mut carry = 0u64;
        for k in 0..4 {
            let (s, c) = L[k].overflowing_add(L[k]);
            let (s, c2) = s.overflowing_add(carry);
            l2[k] = s;
            carry = (c as u64) | (c2 as u64);
        }
        // 2L is about 2^253 + small: the reduction must give zero when it fits under 2^256.
        let mut bytes = [0u8; 64];
        for (chunk, limb) in bytes.as_chunks_mut::<8>().0.iter_mut().zip(l2) {
            *chunk = limb.to_le_bytes();
        }
        let r = reduce512(&bytes);
        // 2L mod L is zero.
        assert!(r.limbs() == [0, 0, 0, 0], "2L mod L == 0, got {:?}", r.limbs());
        let _ = scalar(1);
    }
}
