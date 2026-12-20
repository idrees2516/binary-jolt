//! The reverse multiplication-friendly embedding the packed kernel uses.
//!
//! Adapted from `binary-jolt-keccak-gkr`'s `rmfe.rs`, which ports leanVM's
//! sixteen-instance embedding: `embed` sends sixteen bits to a binary polynomial of
//! degree at most 23, glued by the Chinese remainder theorem from seven small
//! fields, and `project` sends a product of two embeddings back to the bitwise AND
//! of what they embed:
//!
//! ```text
//!     project(embed(a) * embed(b)) = a & b
//! ```
//!
//! The product of two embeddings has degree at most 46, below the reduction
//! threshold of GF(2^128), so the field multiplication of two embedded elements is
//! the raw carry-less product and `project` applies to it unchanged.
//!
//! The protocol level rides the same embedding: [`Self::ones`] is the embedding of
//! the all-ones word, whose product with an embedding carries the pack's linear
//! values through [`Self::project`], and [`Self::coefficient_masks`] is the
//! transpose of the projection, mapping each product coefficient to the instances
//! it constrains — the masks the verifier's mu-projection of the product polynomial
//! reads.

/// Bits one embedding carries.
pub const PACK: usize = 16;

/// Coefficients of an embedding.
pub const EMBED_BITS: usize = 24;

/// Coefficients of a product of two embeddings.
pub const PROD_BITS: usize = 2 * EMBED_BITS - 1;

/// The moduli, with the number of bits each one holds.
const FACTORS: [(u64, usize); 7] = [
    (0b10, 1),
    (0b11, 1),
    (0b1011, 2),
    (0b1101, 2),
    (0b10_0101, 3),
    (0b10_1001, 3),
    (0b10_1111, 3),
];

/// The embedding of each unit vector, and the projection masks.
#[derive(Clone, Copy, Debug)]
pub struct Rmfe {
    /// `embed` of each unit vector.
    pub emb: [u32; PACK],
    /// Bit `i` of `project(p)` is the parity of `p & proj[i]`.
    proj: [u64; PACK],
}

/// The embedding, built once.
pub static RMFE: Rmfe = Rmfe::build();

const fn deg(a: u64) -> usize {
    63 - a.leading_zeros() as usize
}

/// A carry-less product that fits in a word.
const fn pmul(a: u64, b: u64) -> u64 {
    let mut p = 0;
    let mut i = 0;
    while i < 64 {
        if b >> i & 1 == 1 {
            p ^= a << i;
        }
        i += 1;
    }
    p
}

const fn pdivmod(mut a: u64, f: u64) -> (u64, u64) {
    let mut q = 0;
    while a != 0 && deg(a) >= deg(f) {
        let s = deg(a) - deg(f);
        q |= 1 << s;
        a ^= f << s;
    }
    (q, a)
}

const fn pmod(a: u64, f: u64) -> u64 {
    pdivmod(a, f).1
}

impl Rmfe {
    #[expect(
        clippy::many_single_char_names,
        reason = "Polynomial factors and CRT indices follow the defining equations."
    )]
    const fn build() -> Self {
        let mut modulus = 1;
        let mut held = 0;
        let mut f = 0;
        while f < FACTORS.len() {
            modulus = pmul(modulus, FACTORS[f].0);
            held += FACTORS[f].1;
            f += 1;
        }
        assert!(deg(modulus) == EMBED_BITS - 1);
        assert!(held == PACK - 1);

        let mut emb = [0u32; PACK];
        let mut proj = [0u64; PACK];
        let mut bit = 0;
        let mut i = 0;
        while i < FACTORS.len() {
            let (f, bits) = FACTORS[i];
            let (cofactor, rem) = pdivmod(modulus, f);
            assert!(rem == 0);
            let mut inv = 1;
            while pmod(pmul(pmod(cofactor, f), inv), f) != 1 {
                inv += 1;
                assert!(inv < 1 << deg(f), "coprime factors");
            }
            let lift = pmul(cofactor, inv);
            let residues: &[u64] = match bits {
                1 => &[1],
                2 => &[0b11, 0b10],
                _ => &[0b011, 0b010, 0b110],
            };
            let mut k = 0;
            while k < residues.len() {
                emb[bit + k] = pmod(pmul(pmod(lift, modulus), residues[k]), modulus) as u32;
                k += 1;
            }
            let mut c = 0;
            while c < 2 * EMBED_BITS - 1 {
                let g = pmod(1 << c, f);
                let at_one = g.count_ones() as u64 & 1;
                let values: [u64; 3] = match bits {
                    1 if f == 0b10 => [g & 1, 0, 0],
                    1 => [at_one, 0, 0],
                    2 => [g & 1, at_one, 0],
                    _ => [g & 1, at_one, g >> 4],
                };
                let mut k = 0;
                while k < bits {
                    proj[bit + k] |= values[k] << c;
                    k += 1;
                }
                c += 1;
            }
            bit += bits;
            i += 1;
        }
        emb[PACK - 1] = modulus as u32;
        proj[PACK - 1] = 1 << (2 * EMBED_BITS - 2);
        Self { emb, proj }
    }

    /// The embedding of sixteen bits.
    #[must_use]
    pub fn embed(&self, bits: u16) -> u32 {
        let mut acc = 0u32;
        for i in 0..PACK {
            if bits >> i & 1 == 1 {
                acc ^= self.emb[i];
            }
        }
        acc
    }

    /// The sixteen ANDs a product of two embeddings carries, as a bit field.
    #[must_use]
    pub fn project(&self, product: u64) -> u16 {
        let mut bits = 0u16;
        for i in 0..PACK {
            if (product & self.proj[i]).count_ones() & 1 == 1 {
                bits |= 1 << i;
            }
        }
        bits
    }

    /// The embedding of the all-ones word, the multiplier that carries a pack's
    /// linear values through a product: `project(ones * embed(c)) = c`.
    #[must_use]
    pub fn ones(&self) -> u32 {
        let mut acc = 0u32;
        for i in 0..PACK {
            acc ^= self.emb[i];
        }
        acc
    }

    /// The transpose of the projection: for each product coefficient, the instances
    /// whose projected bit reads it. The verifier's mu-projection of the product
    /// polynomial weighs coefficient `b` by the sum of `mu` over `masks()[b]`'s
    /// instances.
    #[must_use]
    pub fn coefficient_masks(&self) -> [u16; PROD_BITS] {
        let mut masks = [0u16; PROD_BITS];
        for (instance, mask) in self.proj.iter().enumerate() {
            let mut bits = *mask;
            while bits != 0 {
                masks[bits.trailing_zeros() as usize] |= 1 << instance;
                bits &= bits - 1;
            }
        }
        masks
    }
}
