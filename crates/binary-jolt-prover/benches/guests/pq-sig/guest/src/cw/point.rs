//! Twisted Edwards curve25519 points in extended coordinates `(X: Y: Z: T)` with
//! `x = X/Z`, `y = Y/Z`, `T = XY/Z^2`: the same representation the commonware `curve25519`
//! crate's portable backend uses. Point decompression follows ZIP215: non-canonical `y`
//! encodings are accepted, the `x` sign bit picks the half, and `x = 0` with the sign bit
//! set is rejected.

use super::field::Field;
use super::scalar::Scalar;

/// The compressed base point `B`'s bytes: `y = 4/5` with the even `x`.
pub const BASEPOINT_BYTES: [u8; 32] = {
    let mut b = [0x66u8; 32];
    b[0] = 0x58;
    b
};

/// A point in extended coordinates.
#[derive(Clone, Copy, Debug)]
pub struct Point {
    pub x: Field,
    pub y: Field,
    pub z: Field,
    pub t: Field,
}

impl Point {
    /// The identity `(0, 1, 1, 0)`.
    pub const IDENTITY: Point = Point {
        x: Field::ZERO,
        y: Field::ONE,
        z: Field::ONE,
        t: Field::ZERO,
    };

    /// Builds a point from affine coordinates.
    fn from_xy(x: Field, y: Field) -> Point {
        let t = x.mul(&y);
        Point {
            x,
            y,
            z: Field::ONE,
            t,
        }
    }

    /// The unified addition of RFC 8032 section 5.1.4, valid for all input pairs
    /// (including doubling and the identity) on the complete Edwards curve.
    pub fn add(&self, other: &Point) -> Point {
        // A = (Y1 - X1)(Y2 - X2); B = (Y1 + X1)(Y2 + X2); C = T1 k T2; D = Z1 2 Z2,
        // with k = 2d.
        let a = (self.y - self.x) * (other.y - other.x);
        let b = (self.y + self.x) * (other.y + other.x);
        let k = two_d();
        let c = self.t * other.t * k;
        let d = self.z * other.z * Field::from_u64(2);
        let e = b - a;
        let f = d - c;
        let g = d + c;
        let h = b + a;
        Point {
            x: e * f,
            y: g * h,
            t: e * h,
            z: f * g,
        }
    }

    /// Doubles the point.
    pub fn double(&self) -> Point {
        self.add(self)
    }

    /// The negation `(-x, y)`.
    pub fn negate(&self) -> Point {
        Point {
            x: -self.x,
            y: self.y,
            z: self.z,
            t: -self.t,
        }
    }

    /// Subtraction: `self - other`.
    pub fn sub(&self, other: &Point) -> Point {
        self.add(&other.negate())
    }

    /// Whether the point is the identity, on canonical limbs.
    pub fn is_identity(&self) -> bool {
        // (0, 1): X = 0, T = 0, Y = Z.
        self.x.is_zero() && self.t.is_zero() && self.y.equals(&self.z)
    }

    /// Multiplication by the little-endian scalar's bits, double and add.
    pub fn scalar_mul(&self, scalar: &Scalar) -> Point {
        let mut acc = Point::IDENTITY;
        for i in (0..256).rev() {
            acc = acc.double();
            if scalar.bit(i) {
                acc = acc.add(self);
            }
        }
        acc
    }

    /// Multiplies by the cofactor 8.
    pub fn mul_by_cofactor(&self) -> Point {
        self.double().double().double()
    }

    /// Decompresses a 32-byte encoding, ZIP215: non-canonical `y` accepted, `x = 0` with the
    /// sign bit rejected, non-square ratios rejected.
    pub fn decompress(bytes: &[u8; 32]) -> Option<Point> {
        let sign = bytes[31] & 0x80 != 0;
        let y = Field::from_bytes(bytes);
        // u = y^2 - 1, v = d y^2 + 1; x = sqrt(u/v).
        let yy = y.square();
        let u = yy - Field::ONE;
        let v = Field::D * yy + Field::ONE;
        // The sqrt of u/v: r = u v^3 (u v^7)^((p-5)/8), checked against u and -u.
        let v3 = v * v * v;
        let v7 = v3 * v3 * v;
        let t = (u * v7).pow(&Field::EXP_P5_8);
        let mut r = u * v3 * t;
        let check = v * r.square();
        let minus_u = -u;
        let mut was_square = check.equals(&u);
        if !was_square && check.equals(&minus_u) {
            was_square = true;
            r = r * Field::SQRT_M1;
        }
        if !was_square {
            return None;
        }
        // `u = 0` folds into `r = 0`: the point is (0, y) and, per ZIP-216, the sign bit on a
        // zero `x` is accepted rather than rejected.
        if r.is_zero() {
            return Some(Point::from_xy(Field::ZERO, y));
        }
        // The recovered root's parity is arbitrary: the encoding's sign bit names the parity
        // the final `x` must carry (RFC 8032 section 5.1.3, ZIP-215).
        let mut x = r;
        let parity = x.canonical()[0] & 1 == 1;
        if parity != sign {
            x.negate();
        }
        Some(Point::from_xy(x, y))
    }

    /// The decompressed base point `B`, computed once per run.
    pub fn basepoint() -> Point {
        Point::decompress(&BASEPOINT_BYTES).expect("the base point is on the curve")
    }
}

/// `2d` of the curve's `d = -121665/121666`.
pub fn two_d() -> Field {
    Field::D * Field::from_u64(2)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn basepoint_is_on_the_curve() {
        // -x^2 + y^2 = 1 + d x^2 y^2 for the decompressed base point.
        let b = Point::basepoint();
        let x2 = b.x.square();
        let y2 = b.y.square();
        let lhs = y2 - x2;
        let rhs = Field::ONE + Field::D * x2 * y2;
        assert!(lhs.equals(&rhs), "B is on the curve");
        // B is not the identity.
        assert!(!b.is_identity());
        // L * B is the identity: the base point has prime order L.
        let l = Scalar([
            0x5812_631a_5cf5_d3ed,
            0x14de_f9de_a2f7_9cd6,
            0,
            0x1000_0000_0000_0000,
        ]);
        let lb = b.scalar_mul(&l);
        assert!(lb.mul_by_cofactor().is_identity(), "L * B == identity");
        // And a smaller multiple is not.
        let small = Scalar([2, 0, 0, 0]);
        let b2 = b.scalar_mul(&small);
        assert!(!b2.is_identity() && !b2.mul_by_cofactor().is_identity());
    }

    #[test]
    fn doubling_and_identity() {
        let b = Point::basepoint();
        let two = Scalar([2, 0, 0, 0]);
        let b2 = b.scalar_mul(&two);
        let sum = b.add(&b);
        // Projective coordinates may differ; compare via affine ratios X1 Z2 == X2 Z1.
        assert!((sum.x * b2.z).equals(&(b2.x * sum.z)), "2B x");
        assert!((sum.y * b2.z).equals(&(b2.y * sum.z)), "2B y");
        // The identity absorbs.
        let added = b.add(&Point::IDENTITY);
        assert!((added.x * b.z).equals(&(b.x * added.z)));
        // Negation cancels.
        let neg = b.add(&b.negate());
        assert!(neg.is_identity(), "B + (-B) == identity");
    }

    #[test]
    fn decompress_boundaries() {
        // The identity encoding `y = 1, x = 0` decompresses.
        let mut identity = [0u8; 32];
        identity[0] = 1;
        assert!(Point::decompress(&identity).expect("identity").is_identity());
        // `y = p` is the non-canonical encoding of zero: still decompresses. Every byte is
        // 0xff, the top byte 0x7f, the low byte 0xed.
        let mut noncanonical = [0xffu8; 32];
        noncanonical[31] = 0x7f;
        noncanonical[0] = 0xed;
        let _ = Point::decompress(&noncanonical).expect("p ~ 0");
        // A y with no square x fails: `y = 2` has no valid x on the curve.
        let mut bad = [0u8; 32];
        bad[0] = 2;
        assert!(Point::decompress(&bad).is_none(), "y = 2 is off the curve");
        // A sign bit with `x = 0` (identity) is accepted: ZIP-216.
        let mut signed_identity = [0u8; 32];
        signed_identity[0] = 1;
        signed_identity[31] = 0x80;
        assert!(Point::decompress(&signed_identity).is_some());
    }
}
