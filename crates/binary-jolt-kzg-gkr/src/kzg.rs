//! The polynomial-side kernel of the KZG point-evaluation precompile (EIP-4844)
//! and its fixed multiplication netlist.
//!
//! The EVM's `0x0a` precompile verifies a KZG proof by a pairing; the pairing's
//! inputs are the commitment's polynomial side. This crate carries that side's
//! kernel — the evaluation of the committed polynomial at the challenge point
//! over the BLS12-381 base field, and the division relation the KZG witness
//! satisfies, `f(X) - f(ζ) = (X - ζ)·q(X)` — as limb arithmetic over the
//! precompile family's checked modular multiplication.
//!
//! The field kernel runs at twelve 32-bit limbs (384 bits, covering the field's
//! 381): one Horner step `acc = acc·ζ + c_i` is one modular multiplication
//! `R = A·B mod M` with the field modulus as the `M` operand, through the
//! kernel's big-multiplication netlist — the record commits the operands, the
//! product, the quotient and the remainder, `7·limbs` words, nothing else, and
//! the netlist checks `P = A·B` and `P = Q·M + R` at the bit level. The pairing
//! itself is the guest's; this crate proves the polynomial arithmetic the
//! proof's witness-side checks consume.
//!
//! The field modulus, the little-endian limbs of the BLS12-381 base prime.
//!
//! The division relation: for the polynomial `f` of degree `d`, the quotient
//! `q` of `(f(X) - f(ζ)) / (X - ζ)` satisfies the descending coefficient
//! recursion `q_i = (c_{i+1} + ζ·q_{i+1}) mod p` with `q_d = 0` — the reference
//! checks it and the evaluation together.

use binary_jolt_precompile_gkr::mul_netlist::{mod_mul_netlist, ModMulLayout};
use binary_jolt_precompile_gkr::netlist::Netlist;

/// The limb count of the field-kernel circuit: twelve 32-bit limbs cover the
/// field's 381 bits.
pub const FIELD_LIMBS: usize = 12;

/// The step circuit's boundary layout.
pub const FIELD_LAYOUT: ModMulLayout = ModMulLayout::new(FIELD_LIMBS);

/// The step circuit's boundary word count.
pub const BOUNDARY_WORDS: usize = FIELD_LAYOUT.words();

/// The BLS12-381 base field modulus, little-endian 32-bit limbs.
#[rustfmt::skip]
pub const BLS12_381_P: [u32; FIELD_LIMBS] = [
    0xffff_aaab, 0xb9fe_ffff, 0xb153_ffff, 0x1eab_fffe, 0xf6b0_f624, 0x6730_d2a0,
    0xf385_12bf, 0x6477_4b84, 0x434b_acd7, 0x4b1b_a7b6, 0x397f_e69a, 0x1a01_11ea,
];

/// One field element as limbs.
pub type Field = [u32; FIELD_LIMBS];

/// One modular-multiplication step's record over the field.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StepTrace {
    /// The left operand.
    pub a: Field,
    /// The right operand.
    pub b: Field,
    /// The field modulus.
    pub m: Field,
    /// The product `P = A·B`, sixteen limbs.
    pub p: Vec<u32>,
    /// The quotient `Q = P div M`.
    pub q: Field,
    /// The remainder `R = A·B mod M`.
    pub r: Field,
}

/// The product of two limb vectors, from the ModExp reference.
fn mul_limbs(x: &[u32], y: &[u32]) -> Vec<u32> {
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

/// The bit length of a limb vector.
fn bit_len(x: &[u32]) -> usize {
    x.last().map_or(0, |&top| {
        32 * (x.len() - 1) + (32 - top.leading_zeros() as usize)
    })
}

/// The bit `k` of a limb vector.
fn bit(x: &[u32], k: usize) -> bool {
    x.get(k / 32).map_or(false, |w| (w >> (k % 32)) & 1 == 1)
}

/// The subtraction `x - y`, `x ≥ y`, in place.
fn sub_limbs(x: &mut [u32], y: &[u32]) {
    let mut borrow: i64 = 0;
    for (k, cell) in x.iter_mut().enumerate() {
        let yk = y.get(k).copied().unwrap_or(0);
        let diff = i64::from(*cell) - i64::from(yk) - borrow;
        *cell = diff as u32;
        borrow = if diff < 0 { 1 } else { 0 };
    }
}

/// The comparison `x ≥ y`.
fn ge(x: &[u32], y: &[u32]) -> bool {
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
fn div_mod(x: &[u32], y: &[u32]) -> (Vec<u32>, Vec<u32>) {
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

/// One field multiplication's step record: the operands, the product, the
/// quotient and the remainder over the given modulus.
#[must_use]
pub fn field_step(a: &Field, b: &Field, m: &Field) -> StepTrace {
    let p = mul_limbs(a, b);
    let (q, r) = div_mod(&p, m);
    let pad = |mut v: Vec<u32>| -> Field {
        v.resize(FIELD_LIMBS, 0);
        let mut out = [0u32; FIELD_LIMBS];
        out.copy_from_slice(&v[..FIELD_LIMBS]);
        out
    };
    StepTrace {
        a: *a,
        b: *b,
        m: *m,
        p: p[..2 * FIELD_LIMBS].to_vec(),
        q: pad(q),
        r: pad(r),
    }
}

/// The Horner evaluation of a polynomial over the field: the coefficient list
/// (little-endian by degree) evaluated at `z`.
///
/// Returns the evaluation's limb value and the walk's multiplication records.
#[must_use]
pub fn evaluate(coefficients: &[Field], z: &Field) -> (Field, Vec<StepTrace>) {
    let mut acc: Field = [0; FIELD_LIMBS];
    let mut records = Vec::new();
    for c in coefficients.iter().rev() {
        // acc = acc·z + c
        let step = field_step(&acc, z, &BLS12_381_P);
        records.push(step.clone());
        let sum = add_limbs(&step.r, c);
        acc = sum;
    }
    (acc, records)
}

/// The field addition `x + y mod p`, limbs below the modulus.
fn add_limbs(x: &Field, y: &Field) -> Field {
    let mut out = [0u32; FIELD_LIMBS];
    let mut carry: u64 = 0;
    for k in 0..FIELD_LIMBS {
        let t = u64::from(x[k]) + u64::from(y[k]) + carry;
        out[k] = t as u32;
        carry = t >> 32;
    }
    // Reduce if the sum is at or above the modulus.
    if carry > 0 || ge(&out, &BLS12_381_P) {
        sub_limbs(&mut out, &BLS12_381_P);
    }
    out
}

/// The quotient relation of the KZG witness: the polynomial `f` of degree
/// `n - 1` divided by `X - ζ` leaves the remainder `f(ζ)`; the quotient's
/// coefficients follow the descending recursion `q_i = c_{i+1} + ζ·q_{i+1}`
/// with `q_{n-1} = 0`. Returns the quotient's coefficient list and the walk's
/// multiplication records.
#[must_use]
pub fn quotient(coefficients: &[Field], z: &Field) -> (Vec<Field>, Vec<StepTrace>) {
    let n = coefficients.len();
    let mut q: Vec<Field> = vec![[0; FIELD_LIMBS]; n.saturating_sub(1)];
    let mut records = Vec::new();
    for i in (0..n.saturating_sub(1)).rev() {
        let tail = q.get(i + 1).copied().unwrap_or([0; FIELD_LIMBS]);
        let step = field_step(z, &tail, &BLS12_381_P);
        records.push(step.clone());
        q[i] = add_limbs(&coefficients[i + 1], &step.r);
    }
    (q, records)
}

/// The field-kernel circuit's fixed netlist.
#[must_use]
pub fn step_netlist() -> Netlist {
    mod_mul_netlist(FIELD_LIMBS)
}
