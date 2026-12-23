//! GF(2^8), the field of the QUASI Reed–Solomon encodings.
//!
//! The modulus is `x^8 + x^4 + x^3 + x^2 + 1` (the QR-code polynomial `0x11D`); `2` (the residue `x`) is
//! primitive, so its powers `2^j` for `j < 255` are the nonzero elements and evaluation points. A [`Field`]
//! holds a 512-entry exponent table (the second half repeats the first, so a product's exponent needs no
//! reduction) and the 256-entry logarithm; multiplication is one lookup, and the table build is 511 `xtime`
//! steps, a shift and a conditional XOR.

/// The field's low seven modulus bits, `x^4 + x^3 + x^2 + 1`.
const LOW: u8 = 0x1D;

/// Doubles `x` in the field: a left shift that folds the dropped `x^8` back through the modulus.
#[inline(always)]
fn xtime(x: u8) -> u8 {
    let doubled = x << 1;
    doubled ^ (LOW & u8::from(x >> 7 == 1).wrapping_mul(0xFF))
}

/// The exponent and logarithm tables of the field.
pub struct Field {
    exp: [u8; 512],
    log: [u8; 256],
}

impl Field {
    /// The tables, built by repeated doubling: `exp[i] = 2^i`.
    pub fn new() -> Self {
        let mut exp = [1; 512];
        for i in 1..512 {
            exp[i] = xtime(exp[i - 1]);
        }
        let mut log = [0; 256];
        for (power, &value) in exp.iter().enumerate().take(256) {
            log[usize::from(value)] = power as u8;
        }
        Self { exp, log }
    }

    /// The `j`-th evaluation point, `2^j`, the codeword coordinate `j`'s point.
    #[inline(always)]
    pub fn point(&self, j: usize) -> u8 {
        self.exp[j]
    }

    /// The product of `a` and `b`. Addition is XOR, so `mul(a, a)` is squaring, and only zero has no logarithm.
    #[inline(always)]
    pub fn mul(&self, a: u8, b: u8) -> u8 {
        if a == 0 || b == 0 {
            return 0;
        }
        self.exp[usize::from(self.log[usize::from(a)]) + usize::from(self.log[usize::from(b)])]
    }

    /// The inverse of `a`, for the interpolation tests on the host.
    #[inline(always)]
    pub fn inv(&self, a: u8) -> u8 {
        debug_assert!(a != 0);
        self.exp[255 - usize::from(self.log[usize::from(a)])]
    }
}

impl Default for Field {
    fn default() -> Self {
        Self::new()
    }
}

#[test]
fn two_generates_the_field() {
    let field = Field::new();
    // `2` is primitive: the first 255 powers are distinct and nonzero, and the 256th returns to one.
    let mut seen = [false; 256];
    for j in 0..255 {
        let point = field.point(j);
        assert!(point != 0 && !seen[usize::from(point)], "2^{j}");
        seen[usize::from(point)] = true;
    }
    assert_eq!(field.point(255), 1);
}

#[test]
fn products_match_a_bitwise_multiplier() {
    let field = Field::new();
    let bitwise = |mut a: u8, mut b: u8| {
        let mut product = 0;
        while b != 0 {
            if b & 1 == 1 {
                product ^= a;
            }
            a = xtime(a);
            b >>= 1;
        }
        product
    };
    for a in 0..=u8::MAX {
        for b in [0, 1, 2, 3, 0x1D, a.wrapping_mul(3) ^ 0x5A, !a] {
            assert_eq!(field.mul(a, b), bitwise(a, b), "{a} * {b}");
        }
    }
}

#[test]
fn inverses_are_inverses() {
    let field = Field::new();
    for a in 1..=u8::MAX {
        assert_eq!(field.mul(a, field.inv(a)), 1, "{a}");
    }
}
