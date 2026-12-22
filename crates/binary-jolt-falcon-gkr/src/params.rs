//! Falcon's fixed parameters: the modulus, the ring, the twiddles.

/// Falcon's modulus, `q = 12289 = 3 * 2^12 + 1`.
pub const Q: u32 = 12289;

/// The default ring's log degree: Falcon-512's `N = 512`.
pub const LOG_RING: usize = 9;

/// The Falcon-512 norm bound, `||s||^2 <= 34034726`.
pub const NORM_BOUND_512: u64 = 34_034_726;

/// The norm bound of a ring of `2^log_ring` coefficients: the Falcon-512
/// bound scaled by the coefficient count.
#[must_use]
pub fn norm_bound(log_ring: usize) -> u64 {
    NORM_BOUND_512 >> (LOG_RING - log_ring)
}

/// `x^e mod q` by square and multiply.
#[must_use]
pub fn pow_mod(mut x: u32, mut e: u32) -> u32 {
    let mut acc = 1u32;
    while e > 0 {
        if e & 1 == 1 {
            acc = (acc * x) % Q;
        }
        x = (x * x) % Q;
        e >>= 1;
    }
    acc
}

/// The primitive `2N`-th root of unity mod `q` for `N = 2^log_ring`:
/// `zeta = g^(2^(11 - log_ring))` with `g = 11^3` a primitive `2^12`-th
/// root — the two-part of `q - 1 = 12288 = 2^12 * 3`. At `log_ring = 9`
/// this is `10302`, microlotus's `FALCON_OMEGA_2N` for Falcon-512.
#[must_use]
pub fn primitive_root(log_ring: usize) -> u32 {
    pow_mod(pow_mod(11, 3), 1u32 << (11 - log_ring))
}

/// The twist twiddle of coefficient `j`: `zeta^j`, the pre-twiddle that
/// turns the cyclic transform into the negacyclic one.
#[must_use]
pub fn twist_twiddle(log_ring: usize, j: usize) -> u32 {
    pow_mod(primitive_root(log_ring), j as u32)
}

/// The Cooley-Tukey twiddle of layer `ell` (`1..=log_ring`) at offset `j`
/// within its block: `omega^(j * stride)` with `stride = 2^(ell - 1)`, the
/// block's half length `N / 2^ell` giving `N / (2 * (N / 2^ell))`.
#[must_use]
pub fn layer_twiddle(log_ring: usize, ell: usize, j: usize) -> u32 {
    let n = 1usize << log_ring;
    let stride = 1usize << (ell - 1);
    let omega = (primitive_root(log_ring) * primitive_root(log_ring)) % Q;
    pow_mod(omega, ((j * stride) % n) as u32)
}
