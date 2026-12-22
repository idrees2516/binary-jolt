//! The quadratic extension `Fp2 = Fp[u]/(u² + 1)`: the layer the G2 coordinates and the
//! Miller loop's line functions live in, the EIP-2537 precompile family's workhorse.
//!
//! Every multiplication and every squaring is Karatsuba over three base-field
//! multiplications, each one a [`StepTrace`] record; the additions, subtractions and
//! conjugations are wiring, the same discipline the KZG kernel keeps.

use super::fp::{StepTrace, field_add, field_mul, field_neg, field_sub};

/// One `Fp2` element: `c0 + c1·u` with `u² = -1`.
pub type Fp2 = [super::fp::Field; 2];

/// The addition, componentwise.
pub fn add(a: &Fp2, b: &Fp2) -> Fp2 {
    [field_add(&a[0], &b[0]), field_add(&a[1], &b[1])]
}

/// The negation, componentwise.
pub fn neg(a: &Fp2) -> Fp2 {
    [field_neg(&a[0]), field_neg(&a[1])]
}

/// The subtraction `a - b`, the addition of the negation.
pub fn sub(a: &Fp2, b: &Fp2) -> Fp2 {
    add(a, &neg(b))
}

/// The conjugate `c0 - c1·u`.
pub fn conjugate(a: &Fp2) -> Fp2 {
    [a[0], field_neg(&a[1])]
}

/// The multiplication `(a0 + a1 u)(b0 + b1 u) = (a0 b0 - a1 b1) + (a0 b1 + a1 b0) u`,
/// Karatsuba over three base-field multiplications, each one a record.
pub fn mul(a: &Fp2, b: &Fp2, records: &mut Vec<StepTrace>) -> Fp2 {
    // t0 = a0·b0; t1 = a1·b1; t2 = (a0 + a1)(b0 + b1).
    let (t0, record) = field_mul(&a[0], &b[0]);
    records.push(record);
    let (t1, record) = field_mul(&a[1], &b[1]);
    records.push(record);
    let (t2, record) = field_mul(&field_add(&a[0], &a[1]), &field_add(&b[0], &b[1]));
    records.push(record);
    // c0 = t0 - t1; c1 = t2 - t0 - t1.
    [
        field_sub(&t0, &t1),
        field_sub(&field_sub(&t2, &t0), &t1),
    ]
}

/// The squaring, the multiplication with both operands equal.
pub fn sqr(a: &Fp2, records: &mut Vec<StepTrace>) -> Fp2 {
    mul(a, a, records)
}

/// The scaling `(a0 + a1 u)·f`, one base-field multiplication per component.
pub fn mul_by_fp(a: &Fp2, f: &super::fp::Field, records: &mut Vec<StepTrace>) -> Fp2 {
    let (c0, record) = field_mul(&a[0], f);
    records.push(record);
    let (c1, record) = field_mul(&a[1], f);
    records.push(record);
    [c0, c1]
}

/// The tower constant `ξ = 1 + u` of the sextic extension's modulus `v³ - ξ`.
pub const XI: Fp2 = {
    let mut xi: Fp2 = [[0; 12], [0; 12]];
    xi[0][0] = 1;
    xi[1][0] = 1;
    xi
};

/// The scaling by the tower constant `(1 + u)(c0 + c1 u) = (c0 - c1) + (c0 + c1) u`,
/// additions only.
pub fn mul_by_xi(a: &Fp2) -> Fp2 {
    [field_sub(&a[0], &a[1]), field_add(&a[0], &a[1])]
}

#[cfg(test)]
mod tests {
    use super::super::fp::tests::{field_from_hex, field_hex};
    use super::*;

    // keep: (c) the quadratic extension's arithmetic matches the Python cross-checked values
    #[test]
    fn quadratic_extension_matches_the_reference() {
        let a = [
            field_from_hex(
                "0x099b9895928f8c898683807d7a7774716e6b6865625f5c595653504d4a4744413e3b3835322f2c292623201d1a171411",
            ),
            field_from_hex(
                "0x0a794a1becbd8e5f3001d2a3744516e7b8895a2bfccd9e6f4011e2b3845526f7c8996a3b0cddae7f5021f2c394653607",
            ),
        ];
        let b = [a[1], a[0]];
        let mut records = Vec::new();
        let square = sqr(&a, &mut records);
        assert_eq!(
            fp2_hex(&square),
            "0x17fbed52b9a553e9ea1787922f6309d6b2ba413cd5a5e8f80e238f5e7fd06eaa2a7eecce1286144a598041aaa8478835 0x13e2bfcaee488d8d137748a22b24da16d1eb396c55950690344e7767cf618ae0fba8e490305fc380ebf6b9ac6433e89d"
        );
        let product = mul(&a, &b, &mut records);
        assert_eq!(
            fp2_hex(&product),
            "0x000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x160678e2dc713d1067e0bccc0ba23256e159a557e0c8a54d735763214811ab80f7e845df0002032a3a22336635026af8"
        );
        let sum = add(&a, &b);
        assert_eq!(
            fp2_hex(&sum),
            "0x1414e2b17f4d1ae8b6855320eebc8b5926f4c2915f2cfac896653300ce9c6b3906d4a2703f0cdaa8764512e0ae7c4a18 0x1414e2b17f4d1ae8b6855320eebc8b5926f4c2915f2cfac896653300ce9c6b3906d4a2703f0cdaa8764512e0ae7c4a18"
        );
        assert_eq!(records.len(), 6);
    }

    // keep: (c) u² = -1: (1 + u)(1 - u) = 2, the tower modulus binding
    #[test]
    fn the_tower_modulus_binds() {
        let one: Fp2 = [[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0; 12]];
        let mut u: Fp2 = [[0; 12], [0; 12]];
        u[1][0] = 1;
        let mut records = Vec::new();
        // u² = -1 = p - 1.
        let square = sqr(&u, &mut records);
        assert_eq!(square, [field_neg(&one[0]), [0; 12]]);
        // (1 + u)(1 - u) = 1 - u² = 2.
        let minus_one = [one[0], field_neg(&one[0])];
        let two = mul(&add(&one, &u), &minus_one, &mut records);
        assert_eq!(two[0][0], 2);
        assert!(two[1].iter().all(|&w| w == 0));
    }

    /// The element as two big-endian hex words.
    fn fp2_hex(a: &Fp2) -> String {
        format!("{} {}", field_hex(&a[0]), field_hex(&a[1]))
    }
}
