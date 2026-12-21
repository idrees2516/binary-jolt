//! The honest EIP-198 reference and the modular-multiplication step record.
//!
//! The reference follows the EIP-198 precompile semantics of the EVM's `0x05`
//! contract: the input's three 32-byte big-endian sizes name the base, exponent
//! and modulus, the operands follow big-endian, and the output is the
//! big-endian `B^E mod M` padded to the modulus size — with the EIP's edge
//! rules: a zero modulus or exponent returns zero, a zero base with zero
//! exponent returns zero, and a modulus of one returns zero.
//!
//! The GKR circuit of this crate proves the precompile's core step, one
//! modular multiplication `R = A·B mod M` over 32-bit limbs, at the width of
//! eight limbs (256-bit operands): the record commits the operands, the product
//! `P = A·B`, the quotient `Q = P div M` and the remainder — `7·limbs` words,
//! nothing else — and the netlist checks the two integer identities
//! `P = A·B` and `P = Q·M + R` through the kernel's big-multiplication
//! netlist. The exponentiation chains the steps: each square and each multiply
//! of the square-and-multiply walk is one step whose record the trace
//! collects, the shape the port-call ABI of the precompile family serves at
//! larger operand widths.

use binary_jolt_precompile_gkr::mul_netlist::{mod_mul_netlist, ModMulLayout};

/// The limb count of the step circuit the record commits.
pub const STEP_LIMBS: usize = 8;

/// The step circuit's boundary layout.
pub const STEP_LAYOUT: ModMulLayout = ModMulLayout::new(STEP_LIMBS);

/// The step circuit's boundary word count.
pub const BOUNDARY_WORDS: usize = STEP_LAYOUT.words();

/// One modular-multiplication step's record: the operands, product, quotient
/// and remainder, each a little-endian limb vector.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StepTrace {
    /// The left operand `A`, eight limbs.
    pub a: Vec<u32>,
    /// The right operand `B`, eight limbs.
    pub b: Vec<u32>,
    /// The modulus `M`, eight limbs.
    pub m: Vec<u32>,
    /// The product `P = A·B`, sixteen limbs.
    pub p: Vec<u32>,
    /// The quotient `Q = P div M`, eight limbs.
    pub q: Vec<u32>,
    /// The remainder `R = A·B mod M`, eight limbs.
    pub r: Vec<u32>,
}

/// One big integer as little-endian 32-bit limbs.
type Limbs = Vec<u32>;

/// The schoolbook product of two limb vectors.
fn mul_limbs(x: &[u32], y: &[u32]) -> Limbs {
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
    trim(&out)
}

/// The comparison `x < y` of two limb vectors.
fn lt(x: &[u32], y: &[u32]) -> bool {
    let len = x.len().max(y.len());
    for k in (0..len).rev() {
        let a = x.get(k).copied().unwrap_or(0);
        let b = y.get(k).copied().unwrap_or(0);
        if a != b {
            return a < b;
        }
    }
    false
}

/// The subtraction `x - y` of two limb vectors, `x ≥ y`.
fn sub_limbs(x: &mut [u32], y: &[u32]) {
    let mut borrow: i64 = 0;
    for (k, cell) in x.iter_mut().enumerate() {
        let yk = y.get(k).copied().unwrap_or(0);
        let diff = i64::from(i64::from(*cell) - i64::from(yk) - borrow);
        *cell = diff as u32;
        borrow = if diff < 0 { 1 } else { 0 };
    }
}

/// The bit length of a limb vector.
fn bit_len(x: &[u32]) -> usize {
    match x.last() {
        None => 0,
        Some(&top) => 32 * (x.len() - 1) + (32 - top.leading_zeros() as usize),
    }
}

/// The bit `k` of a limb vector.
fn bit(x: &[u32], k: usize) -> bool {
    x.get(k / 32).map_or(false, |w| (w >> (k % 32)) & 1 == 1)
}

/// The trimming of a limb vector's high zero limbs.
fn trim(x: &[u32]) -> Limbs {
    let mut out = x.to_vec();
    while out.len() > 1 && *out.last().expect("nonempty") == 0 {
        out.pop();
    }
    out
}

/// The floor division `x / y` and remainder, by restoring subtraction bit by bit.
fn div_mod(x: &[u32], y: &[u32]) -> (Limbs, Limbs) {
    if y.is_empty() || y == &[0] {
        return (vec![0], vec![0]);
    }
    let bits = bit_len(x);
    let mut q = vec![0u32; x.len().max(1)];
    let mut r: Limbs = vec![0];
    for k in (0..bits).rev() {
        // r = r << 1 | bit_k(x), one bit at a time
        let mut carry_in = bit(x, k) as u32;
        for cell in r.iter_mut() {
            let carry_out = (*cell >> 31) & 1;
            *cell = (*cell << 1) | carry_in;
            carry_in = carry_out;
        }
        if carry_in == 1 {
            r.push(1);
        }
        if lt(y, &r) || y == &r {
            sub_limbs(&mut r, y);
            q[k / 32] |= 1 << (k % 32);
            r = trim(&r);
        }
    }
    (trim(&q), trim(&r))
}

/// One modular multiplication over limb vectors: the operands, product,
/// quotient and remainder.
#[must_use]
pub fn mod_mul_step(a: &[u32], b: &[u32], m: &[u32]) -> (Limbs, Limbs, Limbs) {
    let p = mul_limbs(a, b);
    let (q, r) = div_mod(&p, m);
    (p, q, r)
}

/// The EIP-198 semantics: the modular exponentiation of the input.
///
/// The input carries the three 32-byte big-endian sizes then the big-endian
/// operands; the output is the big-endian result padded to the modulus size.
#[must_use]
pub fn modexp(input: &[u8]) -> Vec<u8> {
    if input.len() < 96 {
        return Vec::new();
    }
    let read_size = |off: usize| -> usize {
        let mut buf = [0u8; 8];
        buf.copy_from_slice(&input[off + 24..off + 32]);
        usize::try_from(u64::from_be_bytes(buf)).unwrap_or(usize::MAX)
    };
    let base_size = read_size(0);
    let exp_size = read_size(32);
    let mod_size = read_size(64);
    let read_operand = |off: usize, size: usize| -> Limbs {
        let bytes = input.get(96 + off..96 + off + size).unwrap_or(&[]);
        let mut limbs = vec![0u32; (size + 3) / 4];
        for (k, byte) in bytes.iter().rev().enumerate() {
            limbs[k / 4] |= u32::from(*byte) << (8 * (k % 4));
        }
        trim(&limbs)
    };
    let base = read_operand(0, base_size);
    let exponent = read_operand(base_size, exp_size);
    let modulus = read_operand(base_size + exp_size, mod_size);
    // The EIP's edge rules.
    if mod_size == 0 {
        return Vec::new();
    }
    if modulus.is_empty() || *modulus.first().expect("nonempty") == 0 {
        return vec![0u8; mod_size];
    }
    if exponent.is_empty() {
        return vec![0u8; mod_size];
    }
    if base.is_empty() {
        return vec![0u8; mod_size];
    }
    if modulus == [1] {
        return vec![0u8; mod_size];
    }
    // Square and multiply from the exponent's top bit.
    let one = vec![1u32];
    let mut result = one.clone();
    let bits = bit_len(&exponent);
    for k in (0..bits).rev() {
        let (_, _, squared) = mod_mul_step(&result, &result, &modulus);
        result = squared;
        if bit(&exponent, k) {
            let (_, _, multiplied) = mod_mul_step(&result, &base, &modulus);
            result = multiplied;
        }
    }
    // The big-endian output, padded to the modulus size.
    let mut out = vec![0u8; mod_size];
    for (k, limb) in result.iter().enumerate() {
        if k * 4 >= mod_size {
            break;
        }
        for j in 0..4 {
            let pos = k * 4 + j;
            if pos < mod_size {
                out[mod_size - 1 - pos] = (limb >> (8 * j)) as u8;
            }
        }
    }
    out
}

/// The step records of one 256-bit modular exponentiation's square-and-multiply
/// walk, each step's operands within the circuit's width.
///
/// # Errors
/// Returns [`ProveError`](binary_jolt_precompile_gkr::ProveError) when the
/// operands exceed the circuit's 256-bit width.
pub fn step_records(a: &[u32], b: &[u32], m: &[u32]) -> Result<Vec<StepTrace>, &'static str> {
    let width = STEP_LIMBS * 32;
    if bit_len(a) > width || bit_len(b) > width || bit_len(m) > width {
        return Err("operands exceed the circuit's width");
    }
    let pad = |x: &[u32]| -> Vec<u32> {
        let mut out = vec![0u32; STEP_LIMBS];
        for (k, limb) in x.iter().enumerate() {
            out[k] = *limb;
        }
        out
    };
    let a = pad(a);
    let b = pad(b);
    let m = pad(m);
    if m.iter().all(|&w| w == 0) {
        return Ok(Vec::new());
    }
    let mut records = Vec::new();
    let mut result = pad(&[1]);
    let bits = STEP_LIMBS * 32;
    let exp_bits = {
        let mut e = 0usize;
        for (k, &limb) in b.iter().enumerate().rev() {
            if limb != 0 {
                e = 32 * k + (32 - limb.leading_zeros() as usize);
                break;
            }
        }
        e
    };
    let _ = bits;
    for k in (0..exp_bits).rev() {
        let (p, q, r) = mod_mul_step(&result, &result, &m);
        records.push(StepTrace {
            a: result.clone(),
            b: result.clone(),
            m: m.clone(),
            p: pad16(&p),
            q: pad(&q),
            r: pad(&r),
        });
        result = pad(&r);
        if bit(&b, k) {
            let (p, q, r) = mod_mul_step(&result, &a, &m);
            records.push(StepTrace {
                a: result.clone(),
                b: a.clone(),
                m: m.clone(),
                p: pad16(&p),
                q: pad(&q),
                r: pad(&r),
            });
            result = pad(&r);
        }
    }
    Ok(records)
}

/// The product's sixteen-limb padding.
fn pad16(x: &[u32]) -> Vec<u32> {
    let mut out = vec![0u32; 2 * STEP_LIMBS];
    for (k, limb) in x.iter().enumerate() {
        if k < out.len() {
            out[k] = *limb;
        }
    }
    out
}

/// The step circuit's fixed netlist.
#[must_use]
pub fn step_netlist() -> binary_jolt_precompile_gkr::netlist::Netlist {
    mod_mul_netlist(STEP_LIMBS)
}
