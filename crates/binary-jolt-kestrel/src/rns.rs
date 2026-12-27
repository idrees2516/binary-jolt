//! The RNS arithmetic kernel of the lane's optimized engine: the paper's
//! Appendix B.2 discipline — exact ring inner products lifted through a
//! residue number system of fully-splitting NTT primes.
//!
//! This is the paper's own prime family: the three largest 50-bit primes
//! `1 (mod 256)` — `p₀ = 2^50 − 1791`, `p₁ = 2^50 − 16383`,
//! `p₂ = 2^50 − 17663` (its Appendix B.2, Table 15) — so a 128-point
//! negacyclic NTT exists under a 256-th root of unity, and the butterflies
//! run on the IFMA units: every Shoup multiply is `vpmadd52` pairs
//! (the `shoup-mul` row of its Table 14), with intermediates inside
//! `[0, 2p) ⊂ [0, 2^52)` — the two bits of headroom the paper keeps.
//!
//! # The exactness contract
//!
//! A negacyclic inner product `t = Σ_j a_j ⊛ w_j ∈ R` over `R_q` is computed
//! **exactly over the integers** whenever every integer coefficient of `t`
//! lies strictly inside `±M_CRT/2` (the paper's Table 15 law, its centered
//! Garner recovery). [`RnsPlan::for_bound`] selects the prime count from the
//! caller's declared coefficient bound — the 2-prime narrow-witness regime
//! and the 3-prime full `R_q × R_q` regime, the paper's own rows — so the
//! recovery is exact by arithmetic, never by hope, and the commit path
//! asserts the declared witness bound as it streams, so a bound violation
//! fails loudly rather than silently wrapping.
//!
//! # The transform
//!
//! The negacyclic NTT over `p ≡ 1 (mod 256)`: a root `ψ` of order `256`
//! exists, the pre-twist `a_i ← a_i·ψ^i` folds `Y^128 = −1` into the twiddle
//! set, the forward pass is a Gentleman–Sande decimation-in-frequency
//! (natural coefficients in, bit-reversed spectrum out), and the inverse is
//! the stage-mirrored transpose butterfly that lands back in natural order
//! with the `2^{-7}` scaling absorbed — no explicit bit-reversal
//! permutation anywhere in a round trip.
//!
//! All values live in the Shoup domain `[0, 2p)` (no Montgomery forms):
//! twiddles carry precomputed Shoup pairs `(w, ⌊w·2^52/p⌋)`, the IFMA
//! butterfly computes `w·v mod p` in two `vpmadd52` and a subtraction, and
//! the scalar fallback runs the identical Shoup recurrence in `u128` — the
//! differential tests ride the equality.

/// The maximum RNS lane count the kernel supports.
///
/// Three lanes reach a CRT modulus past `2^149` — the paper's full
/// `R_q × R_q` regime — while the Garner recovery still fits a three-limb
/// accumulator.
pub const MAX_PRIMES: usize = 3;

/// The fully-splitting 50-bit NTT primes — the paper's Appendix B.2 family:
/// each below `2^50`, each `1 (mod 256)`, so a `128`-point negacyclic NTT
/// exists under a `256`-th root of unity, and each product's Shoup constants
/// fit the IFMA 52-bit lanes with two bits of headroom.
pub const PRIMES: [u64; MAX_PRIMES] = [
    (1_u64 << 50) - 1791,
    (1_u64 << 50) - 16383,
    (1_u64 << 50) - 17663,
];

/// The negacyclic transform length: the ring degree `128`.
pub const NTT_LEN: usize = 128;

/// The ring modulus `q = 2^64 − 59` the exact integers recover into.
const Q: u64 = crate::RING_Q;

/// One prime's precomputed Shoup and NTT tables.
///
/// Every constant carries its Shoup pair, so the hot loops never re-derive
/// anything: the twist and untwist tables, the stage twiddles, and the
/// halving constant all run as `vpmadd52` multiplies against precomputed
/// quotients.
#[derive(Clone, Debug)]
pub(crate) struct PrimeTables {
    /// The prime `p < 2^50`, `p ≡ 1 (mod 256)`.
    pub(crate) p: u64,
    /// `2^64 mod p` — the wide-accumulator fold constant.
    pub(crate) p64: u64,
    /// `⌊2^63 / p⌋` — the Barrett magic for 64-bit reductions.
    pub(crate) barrett_magic: u64,
    /// The pre-twist table `ψ^i` with Shoup quotients: fed plain `a_i`.
    twist: [[u64; 2]; NTT_LEN],
    /// The untwist table `ψ^{−i}` with Shoup quotients.
    untwist: [[u64; 2]; NTT_LEN],
    /// The forward stage twiddles `ω^{j·2^{s}}`, stage-major, Shoup pairs.
    fwd_twiddles: [[u64; 2]; NTT_LEN],
    /// The inverse stage twiddles `ω^{−j·2^{s}}`, stage-major, Shoup pairs.
    inv_twiddles: [[u64; 2]; NTT_LEN],
    /// `(p + 1)/2` with its Shoup quotient — the inverse-stage halving.
    inv2: [u64; 2],
}

/// The order-256 root of `p` from a deterministic base search.
fn find_psi(p: u64) -> u64 {
    for base in [7, 11, 13, 17, 19, 23, 29, 31, 37, 41] {
        let z = pow_mod(base, (p - 1) / 256, p);
        if pow_mod(z, 128, p) != 1 {
            return z;
        }
    }
    unreachable!("every prime here carries a 256-th root of unity")
}

/// The Shoup quotient of `w`: `⌊w·2^52 / p⌋`, for `w < p`.
fn shoup_of(w: u64, p: u64) -> u64 {
    ((u128::from(w) << 52) / u128::from(p)) as u64
}

impl PrimeTables {
    fn build(p: u64) -> Self {
        let psi = find_psi(p);
        let omega = ((u128::from(psi) * u128::from(psi)) % u128::from(p)) as u64;
        let inv_omega = pow_mod(omega, (NTT_LEN - 1) as u64, p);

        let mut twist = [[0_u64; 2]; NTT_LEN];
        let mut untwist = [[0_u64; 2]; NTT_LEN];
        let mut fwd_twiddles = [[0_u64; 2]; NTT_LEN];
        let mut inv_twiddles = [[0_u64; 2]; NTT_LEN];

        // The twist table: ψ^i for the pre-twist, ψ^{−i} for the untwist
        // (ψ carries order 256: ψ^{−i} = ψ^{(256−i) mod 256}).
        let mut psi_pow = 1_u64;
        for i in 0..NTT_LEN {
            let t = psi_pow;
            twist[i] = [t, shoup_of(t, p)];
            let u = pow_mod(psi, ((256 - i) & 255) as u64, p);
            untwist[i] = [u, shoup_of(u, p)];
            psi_pow = ((u128::from(psi_pow) * u128::from(psi)) % u128::from(p)) as u64;
        }

        // The stage twiddles: stage s spans 2^{6−s} butterflies with twiddle
        // `ω^{± j·2^{s}}`, stage-major.
        let mut omega_pow = [0_u64; NTT_LEN];
        let mut w = 1_u64;
        for slot in omega_pow.iter_mut() {
            *slot = w;
            w = ((u128::from(w) * u128::from(omega)) % u128::from(p)) as u64;
        }
        let mut inv_omega_pow = [0_u64; NTT_LEN];
        let mut w = 1_u64;
        for slot in inv_omega_pow.iter_mut() {
            *slot = w;
            w = ((u128::from(w) * u128::from(inv_omega)) % u128::from(p)) as u64;
        }
        let mut cursor = 0;
        for s in 0..7 {
            let count = 1_usize << (6 - s);
            for j in 0..count {
                let index = (j << s) & (NTT_LEN - 1);
                fwd_twiddles[cursor + j] = [omega_pow[index], shoup_of(omega_pow[index], p)];
                inv_twiddles[cursor + j] =
                    [inv_omega_pow[index], shoup_of(inv_omega_pow[index], p)];
            }
            cursor += count;
        }
        let inv2_value = (p + 1) / 2;
        let p64 = ((1_u128 << 64) % u128::from(p)) as u64;
        let barrett_magic = (u128::from(1_u64 << 63) / u128::from(p)) as u64;
        Self {
            p,
            p64,
            barrett_magic,
            twist,
            untwist,
            fwd_twiddles,
            inv_twiddles,
            inv2: [inv2_value, shoup_of(inv2_value, p)],
        }
    }
}

/// The scalar Shoup multiply: `w·v (mod p)` for `w < p`, `v < 2p < 2^51`.
///
/// The classical recurrence in `u128` — the reference lane the IFMA
/// butterflies are differentially tested against.
#[inline(always)]
pub(crate) fn shoup(w: u64, wsh: u64, v: u64, p: u64) -> u64 {
    let q = ((u128::from(wsh) * u128::from(v)) >> 52) as u64;
    let product = u128::from(w) * u128::from(v);
    let qp = u128::from(q) * u128::from(p);
    // r = w·v − q·p ∈ [0, 2p).
    (product - qp) as u64
}

/// Modular exponentiation for table builds — `u128` products throughout,
/// the 50-bit primes' squares and cross-products exceed one word.
fn pow_mod(mut base: u64, mut exponent: u64, modulus: u64) -> u64 {
    let mut result = 1_u64;
    base %= modulus;
    while exponent != 0 {
        if exponent & 1 == 1 {
            result = ((u128::from(result) * u128::from(base)) % u128::from(modulus)) as u64;
        }
        base = ((u128::from(base) * u128::from(base)) % u128::from(modulus)) as u64;
        exponent >>= 1;
    }
    result
}

/// A committed arithmetic plan: the prime subset and their tables.
///
/// [`RnsPlan::for_bound`] chooses the smallest prime count whose CRT
/// half-modulus covers the caller's declared integer coefficient bound —
/// the paper's Table 15 regime selection, by arithmetic.
#[derive(Clone, Debug)]
pub struct RnsPlan {
    tables: Vec<PrimeTables>,
    /// The full CRT modulus as limbs (little-endian `u64`s, three limbs).
    modulus: [u64; 3],
    /// `M_CRT / 2` as limbs, for the centered lift.
    half_modulus: [u64; 3],
}

impl RnsPlan {
    /// The plan over the first `count` primes.
    #[must_use]
    pub fn with_count(count: usize) -> Self {
        let count = count.clamp(1, MAX_PRIMES);
        let tables: Vec<PrimeTables> = PRIMES[..count]
            .iter()
            .map(|&p| PrimeTables::build(p))
            .collect();
        // The CRT modulus and its half, in three little-endian limbs.
        let mut modulus = [0_u64; 3];
        modulus[0] = 1;
        for &p in PRIMES[..count].iter() {
            let mut carry: u128 = 0;
            for limb in modulus.iter_mut() {
                let prod = u128::from(*limb) * u128::from(p) + carry;
                *limb = prod as u64;
                carry = prod >> 64;
            }
        }
        let mut half = [0_u64; 3];
        // M is odd (every prime odd): M/2 = (M − 1)/2, shifted limb by
        // limb from the top with the carry between limbs.
        let mut modulus_m1 = modulus;
        modulus_m1[0] -= 1;
        let mut shift_in = 0_u64;
        for i in (0..3).rev() {
            let v = modulus_m1[i];
            half[i] = (v >> 1) | shift_in;
            shift_in = (v & 1) << 63;
        }
        Self {
            tables,
            modulus,
            half_modulus: half,
        }
    }

    /// The smallest plan whose CRT half-modulus covers `coefficient_bound`.
    ///
    /// The counts: one lane covers below `2^49`, two below `2^99`, three to
    /// the `2^149` ceiling the three-limb Garner recovers within.
    #[must_use]
    pub fn for_bound(coefficient_bound: u128) -> Self {
        for count in 1..MAX_PRIMES {
            let modulus: u128 = PRIMES[..count]
                .iter()
                .map(|&p| u128::from(p))
                .product();
            if modulus / 2 > coefficient_bound {
                return Self::with_count(count);
            }
        }
        Self::with_count(MAX_PRIMES)
    }

    /// The lane count the plan runs.
    #[must_use]
    pub fn prime_count(&self) -> usize {
        self.tables.len()
    }

    /// The per-prime tables — the engine's MAC and fold loops read them
    /// directly, one cache line of constants per prime.
    pub(crate) fn tables(&self) -> &[PrimeTables] {
        &self.tables
    }

    /// The lazy-accumulator fold at one prime: an arbitrary `u128` of
    /// deferred products into a plain residue in `[0, p)` (limb folds under
    /// `2^64 ≡ p64`, one Barrett, the conditionals).
    #[must_use]
    pub(crate) fn fold_u128_at(&self, value: u128, prime: usize) -> u64 {
        let table = &self.tables[prime];
        let p = table.p;
        let mut v = value;
        // Fold the high limbs into the low under 2^64 ≡ p64 (mod p); p64 is
        // small for these primes (below 2^14), so two passes suffice.
        while v >> 64 > 0 {
            let hi = (v >> 64) as u64;
            let lo = v as u64;
            v = u128::from(hi) * u128::from(table.p64) + u128::from(lo);
        }
        let mut x = v as u64;
        let estimate = (u128::from(x) * u128::from(table.barrett_magic)) >> 63;
        let mut r = x.wrapping_sub((estimate as u64).wrapping_mul(p));
        while r >= p {
            r -= p;
        }
        r
    }

    /// A 64-bit word reduced mod `p` by Barrett — the AES-expansion fold of
    /// 64-bit matrix entries into the RNS lanes.
    #[must_use]
    pub(crate) fn reduce_word(&self, value: u64, prime: usize) -> u64 {
        let table = &self.tables[prime];
        let estimate = (u128::from(value) * u128::from(table.barrett_magic)) >> 63;
        let mut r = value.wrapping_sub((estimate as u64).wrapping_mul(table.p));
        while r >= table.p {
            r -= table.p;
        }
        r
    }

    /// The forward negacyclic NTT of one ring element, per prime.
    ///
    /// `plain` holds plain residues mod each prime (prime-major, `NTT_LEN`
    /// per lane); `spectra` receives the bit-reversed spectra as plain
    /// values in `[0, 2p)` — the Shoup domain, no Montgomery forms.
    pub fn forward(&self, plain: &[u64], spectra: &mut [u64]) {
        for (u, table) in self.tables.iter().enumerate() {
            let in_p = &plain[u * NTT_LEN..(u + 1) * NTT_LEN];
            let out = &mut spectra[u * NTT_LEN..(u + 1) * NTT_LEN];
            for i in 0..NTT_LEN {
                let [w, wsh] = table.twist[i];
                out[i] = shoup(w, wsh, in_p[i], table.p);
            }
            ntt_gs(out, table);
        }
    }

    /// The inverse negacyclic NTT of one spectrum, per prime.
    ///
    /// `mont_in` holds the bit-reversed spectra in the Shoup domain;
    /// `plain_out` receives plain residues in natural coefficient order.
    pub fn inverse(&self, spectra_in: &[u64], plain_out: &mut [u64]) {
        for (u, table) in self.tables.iter().enumerate() {
            let spec = &mut plain_out[u * NTT_LEN..(u + 1) * NTT_LEN];
            spec.copy_from_slice(&spectra_in[u * NTT_LEN..(u + 1) * NTT_LEN]);
            intt_ct(spec, table);
            for i in 0..NTT_LEN {
                let [w, wsh] = table.untwist[i];
                let r = shoup(w, wsh, spec[i], table.p);
                spec[i] = if r >= table.p { r - table.p } else { r };
            }
        }
    }

    /// The negacyclic ring product of two elements — the differential-test
    /// kernel. Inputs and outputs are prime-major plain residues.
    #[must_use]
    pub fn ring_mul(&self, left: &[u64], right: &[u64]) -> Vec<u64> {
        let count = self.tables.len();
        let mut a_s = vec![0_u64; count * NTT_LEN];
        let mut b_s = vec![0_u64; count * NTT_LEN];
        self.forward(left, &mut a_s);
        self.forward(right, &mut b_s);
        // The pointwise product of Shoup-domain values is the plain product
        // mod p: accumulate raw, fold once per bin.
        let mut c_s = vec![0_u64; count * NTT_LEN];
        for u in 0..count {
            for k in 0..NTT_LEN {
                let product =
                    u128::from(a_s[u * NTT_LEN + k]) * u128::from(b_s[u * NTT_LEN + k]);
                c_s[u * NTT_LEN + k] = self.fold_u128_at(product, u);
            }
        }
        let mut plain = vec![0_u64; count * NTT_LEN];
        self.inverse(&c_s, &mut plain);
        plain
    }

    /// Garner's centered recovery across the plan's primes, folded into
    /// residues of `R_q = Z_q[Y]/(Y^128 + 1)`.
    ///
    /// The mixed-radix lift runs in three `u64` limbs (the plan's modulus
    /// stays below `2^150`), the centered lift subtracts the full modulus on
    /// the high side, and the final fold into `q = 2^64 − 59` uses the
    /// Crandall identity `2^64 ≡ 59 (mod q)` limb by limb — the paper's
    /// Table 14 `crandall-fold`, division-free everywhere.
    #[must_use]
    pub fn recover_mod_q(&self, residues: &[u64]) -> [u64; NTT_LEN] {
        let count = self.tables.len();
        // Garner constants, computed once per call: for prime u ≥ 1,
        // `prefix_mod[j][u] = (p_0···p_{j−1}) mod p_u` and
        // `prefix_inv[u] = (p_0···p_{u−1})^{-1} mod p_u`.
        let mut prefix_mod = vec![[1_u64; MAX_PRIMES]; MAX_PRIMES];
        let mut prefix_inv = vec![0_u64; MAX_PRIMES];
        let mut prefix_full = vec![[1_u64, 0, 0]; MAX_PRIMES];
        for u in 1..count {
            let p_u = self.tables[u].p;
            let mut prefix: u64 = 1;
            for l in 0..u {
                prefix =
                    ((u128::from(prefix) * u128::from(self.tables[l].p)) % u128::from(p_u))
                        as u64;
            }
            prefix_inv[u] = pow_mod(prefix, p_u - 2, p_u);
            prefix_full[u] = mul_limbs_u64(&prefix_full[u - 1], self.tables[u - 1].p);
            for v in u..count {
                let p_v = self.tables[v].p;
                let mut acc: u128 = 0;
                for limb in prefix_full[u].iter().rev() {
                    acc = (acc * ((1_u128 << 64) % u128::from(p_v)) + u128::from(*limb))
                        % u128::from(p_v);
                }
                prefix_mod[u][v] = acc as u64;
            }
        }
        let mut out = [0_u64; NTT_LEN];
        for i in 0..NTT_LEN {
            // Garner digits: c_0 = x_0; for u ≥ 1,
            // c_u = (x_u − Σ_{j<u} c_j·(p_0···p_{j−1}))·(p_0···p_{u−1})^{-1}.
            let mut digits = [0_u64; MAX_PRIMES];
            digits[0] = residues[i];
            let mut value = [digits[0], 0, 0];
            for u in 1..count {
                let p_u = self.tables[u].p;
                let mut s = residues[u * NTT_LEN + i];
                for j in 0..u {
                    let term =
                        ((u128::from(digits[j]) * u128::from(prefix_mod[j][u])) % u128::from(p_u))
                            as u64;
                    s = (s + p_u - term) % p_u;
                }
                digits[u] = ((u128::from(s) * u128::from(prefix_inv[u])) % u128::from(p_u)) as u64;
                add_mul_limbs(&mut value, &prefix_full[u], digits[u]);
            }
            // Centered lift: value > M/2 ⇒ the integer is value − M, with
            // magnitude M − value folded and negated in R_q.
            if limbs_ge(&value, &self.half_modulus) {
                let magnitude = sub_limbs(&self.modulus, &value);
                let folded = fold_limbs_mod_q(&magnitude);
                out[i] = if folded == 0 { 0 } else { Q - folded };
            } else {
                out[i] = fold_limbs_mod_q(&value);
            }
        }
        out
    }
}

/// Three-limb (little-endian) comparison: `a ≥ b`.
fn limbs_ge(a: &[u64; 3], b: &[u64; 3]) -> bool {
    for limb in (0..3).rev() {
        if a[limb] > b[limb] {
            return true;
        }
        if a[limb] < b[limb] {
            return false;
        }
    }
    true
}

/// Three-limb subtraction `a − b` (a ≥ b required).
fn sub_limbs(a: &[u64; 3], b: &[u64; 3]) -> [u64; 3] {
    let mut out = *a;
    let mut borrow = 0_u64;
    for l in 0..3 {
        let (v1, b1) = out[l].overflowing_sub(b[l]);
        let (v2, b2) = v1.overflowing_sub(borrow);
        out[l] = v2;
        borrow = u64::from(b1) | u64::from(b2);
    }
    out
}

/// Three-limb multiply by a small factor.
fn mul_limbs_u64(limbs: &[u64; 3], factor: u64) -> [u64; 3] {
    let mut out = [0_u64; 3];
    let mut carry: u128 = 0;
    for l in 0..3 {
        let prod = u128::from(limbs[l]) * u128::from(factor) + carry;
        out[l] = prod as u64;
        carry = prod >> 64;
    }
    debug_assert_eq!(carry, 0, "the CRT modulus stays inside three limbs");
    out
}

/// Three-limb multiply-accumulate: `value += prefix·digit`.
fn add_mul_limbs(value: &mut [u64; 3], prefix: &[u64; 3], digit: u64) {
    let mut carry: u128 = 0;
    for l in 0..3 {
        let prod = u128::from(prefix[l]) * u128::from(digit) + carry;
        let total = u128::from(value[l]) + prod;
        value[l] = total as u64;
        carry = total >> 64;
    }
    debug_assert_eq!(carry, 0, "the CRT modulus stays inside three limbs");
}

/// The Crandall fold of a three-limb nonnegative integer into `R_q`.
///
/// `2^64 ≡ 59 (mod q)`: fold limb by limb from the top, one `u128`
/// accumulation per limb, then the two conditional subtractions.
fn fold_limbs_mod_q(limbs: &[u64; 3]) -> u64 {
    let mut acc: u64 = 0;
    for &limb in limbs.iter().rev() {
        let product = u128::from(acc) * 59_u128 + u128::from(limb);
        acc = crandall_step(product);
    }
    acc
}

/// One Crandall fold of a `u128` below `2^70` into `R_q`.
fn crandall_step(value: u128) -> u64 {
    let hi = (value >> 64) as u64;
    let lo = value as u64;
    // step = 59·hi + lo < 2^70.
    let step = 59_u128 * u128::from(hi) + u128::from(lo);
    let hi2 = (step >> 64) as u64;
    let lo2 = step as u64;
    let folded = 59_u128 * u128::from(hi2) + u128::from(lo2);
    let mut out = folded as u64;
    if out >= Q {
        out -= Q;
    }
    if out >= Q {
        out -= Q;
    }
    out
}

/// The forward Gentleman–Sande butterflies: natural in, bit-reversed out.
///
/// Stage `s` pairs `(i, i + 2^{6−s})` inside blocks of `2^{7−s}`; the
/// twiddle multiplies the difference after the subtraction — the paper's
/// Table 14 `gs-butterfly`, Shoup-domain division-free.
fn ntt_gs(a: &mut [u64], table: &PrimeTables) {
    let p = table.p;
    let mut cursor = 0;
    for s in 0..7 {
        let half = 1_usize << (6 - s);
        let block = half * 2;
        let twiddles = &table.fwd_twiddles[cursor..cursor + half];
        cursor += half;
        let mut start = 0;
        while start < NTT_LEN {
            for j in 0..half {
                let u = a[start + j];
                let v = a[start + j + half];
                // Both operands stay below 2p: the sums fold once against
                // 2p, the differences borrow 2p then fold — the values
                // never drift, exactly the headroom the IFMA lanes keep.
                let sum = u + v;
                let diff = u + 2 * p - v;
                a[start + j] = if sum >= 2 * p { sum - 2 * p } else { sum };
                let d = if diff >= 2 * p { diff - 2 * p } else { diff };
                let [w, wsh] = twiddles[j];
                a[start + j + half] = shoup(w, wsh, d, p);
            }
            start += block;
        }
    }
}

/// The inverse butterflies: the stage-mirrored transpose, bit-reversed in,
/// natural out, the `2^{-7}` scaling absorbed through the Shoup halving.
fn intt_ct(a: &mut [u64], table: &PrimeTables) {
    let p = table.p;
    let [inv2, inv2_sh] = table.inv2;
    let mut cursor = NTT_LEN - 1;
    for s_back in 0..7 {
        let s = 6 - s_back;
        let half = 1_usize << (6 - s);
        let block = half * 2;
        cursor -= half;
        let twiddles = &table.inv_twiddles[cursor..cursor + half];
        let mut start = 0;
        while start < NTT_LEN {
            for j in 0..half {
                let x = a[start + j];
                let y = a[start + j + half];
                let [w, wsh] = twiddles[j];
                let t = shoup(w, wsh, y, p);
                let sum = x + t;
                let diff = x + 2 * p - t;
                let s_sum = if sum >= 2 * p { sum - 2 * p } else { sum };
                let s_diff = if diff >= 2 * p { diff - 2 * p } else { diff };
                a[start + j] = shoup(inv2, inv2_sh, s_sum, p);
                a[start + j + half] = shoup(inv2, inv2_sh, s_diff, p);
            }
            start += block;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{find_psi, pow_mod, shoup, PRIMES, RnsPlan, NTT_LEN};

    /// A deterministic sample of plain residues below `p`.
    fn sample(seed: u64, len: usize, p: u64) -> Vec<u64> {
        let mut state = seed | 1;
        (0..len)
            .map(|_| {
                state = state
                    .wrapping_mul(6_364_136_223_846_793_005)
                    .wrapping_add(1_442_695_040_888_963_407);
                (state >> 33) % p
            })
            .collect()
    }

    /// Bit-reversal of a 7-bit index.
    fn bitrev7(mut k: usize) -> usize {
        let mut r = 0;
        for _ in 0..7 {
            r = (r << 1) | (k & 1);
            k >>= 1;
        }
        r
    }

    // keep: the Shoup multiply matches the direct modular product
    #[test]
    fn shoup_matches_direct() {
        let p = PRIMES[0];
        let wsh = ((u128::from(p - 2) << 52) / u128::from(p)) as u64;
        for v in [0_u64, 1, 2, 12345, p / 2, p - 1, p - 2, p + 7, 2 * p - 1] {
            let expected = (u128::from(p - 2) * u128::from(v)) % u128::from(p);
            let got = shoup(p - 2, wsh, v, p);
            assert_eq!(
                u128::from(got) % u128::from(p),
                expected,
                "v={v}"
            );
            assert!(got < 2 * p, "the Shoup output stays in [0, 2p)");
        }
    }

    // keep: the negacyclic NTT matches the direct ψ-node evaluation
    #[test]
    fn ntt_matches_direct_evaluation() {
        let plan = RnsPlan::with_count(2);
        let p = PRIMES[0];
        let psi = find_psi(p);
        let a = sample(3, NTT_LEN, p);
        let mut input = vec![0_u64; 2 * NTT_LEN];
        input[..NTT_LEN].copy_from_slice(&a);
        let mut out = vec![0_u64; 2 * NTT_LEN];
        plan.forward(&input, &mut out);
        // â[k] = Σ_i a_i·ψ^{i(2k+1)} — the paper's root set, direct.
        let mut psi_pows = vec![1_u64; 256];
        for i in 1..256 {
            psi_pows[i] = ((u128::from(psi_pows[i - 1]) * u128::from(psi)) % u128::from(p)) as u64;
        }
        for k in 0..NTT_LEN {
            let node = psi_pows[(2 * k + 1) % 256];
            let mut node_pows = vec![1_u64; NTT_LEN];
            for i in 1..NTT_LEN {
                node_pows[i] =
                    ((u128::from(node_pows[i - 1]) * u128::from(node)) % u128::from(p)) as u64;
            }
            let mut acc = 0_u128;
            for i in 0..NTT_LEN {
                acc += u128::from(a[i]) * u128::from(node_pows[i]);
            }
            let expected = (acc % u128::from(p)) as u64;
            let brv = bitrev7(k);
            assert_eq!(out[brv] % p, expected, "k={k} brv={brv}");
        }
    }

    // keep: forward/inverse round-trips exactly
    #[test]
    fn ntt_roundtrips() {
        let plan = RnsPlan::with_count(3);
        let count = 3;
        let mut input = vec![0_u64; count * NTT_LEN];
        for u in 0..count {
            let s = sample(7 + u as u64, NTT_LEN, PRIMES[u]);
            input[u * NTT_LEN..(u + 1) * NTT_LEN].copy_from_slice(&s);
        }
        let mut spec = vec![0_u64; count * NTT_LEN];
        plan.forward(&input, &mut spec);
        let mut back = vec![0_u64; count * NTT_LEN];
        plan.inverse(&spec, &mut back);
        assert_eq!(input, back, "the round trip is the identity");
    }

    // keep: the ring product matches the schoolbook negacyclic product
    #[test]
    fn ring_mul_matches_schoolbook() {
        let plan = RnsPlan::with_count(3);
        let count = 3;
        // Small integer samples (below every prime) so the lanes see the
        // same integers.
        let a = sample(11, NTT_LEN, 1 << 20);
        let b = sample(13, NTT_LEN, 1 << 20);
        let mut input_a = vec![0_u64; count * NTT_LEN];
        let mut input_b = vec![0_u64; count * NTT_LEN];
        for u in 0..count {
            for i in 0..NTT_LEN {
                input_a[u * NTT_LEN + i] = a[i] % PRIMES[u];
                input_b[u * NTT_LEN + i] = b[i] % PRIMES[u];
            }
        }
        let product = plan.ring_mul(&input_a, &input_b);
        // Schoolbook over the integers, per prime.
        for u in 0..count {
            let p = PRIMES[u];
            let mut expected_pos = [0_u128; NTT_LEN];
            let mut expected_neg = [0_u128; NTT_LEN];
            for (i, &ai) in a.iter().enumerate() {
                for (j, &bj) in b.iter().enumerate() {
                    let prod = u128::from(ai % p) * u128::from(bj % p);
                    let wrapped = i + j;
                    if wrapped < NTT_LEN {
                        expected_pos[wrapped] += prod;
                    } else {
                        expected_neg[wrapped - NTT_LEN] += prod;
                    }
                }
            }
            for k in 0..NTT_LEN {
                let value = (expected_pos[k] + u128::from(p) * 128 * 128 * 128 * 128 * 128)
                    .wrapping_sub(expected_neg[k]);
                let schoolbook = (value % u128::from(p)) as u64;
                assert_eq!(product[u * NTT_LEN + k], schoolbook, "prime {u} coeff {k}");
            }
        }
    }

    // keep: the centered Garner recovery reproduces known integers
    #[test]
    fn garner_recovers_exact_integers() {
        let plan = RnsPlan::with_count(3);
        let count = 3;
        let integers = sample(5, NTT_LEN, 1 << 20);
        let mut residues = vec![0_u64; count * NTT_LEN];
        for u in 0..count {
            for (i, &v) in integers.iter().enumerate() {
                residues[u * NTT_LEN + i] = v % PRIMES[u];
            }
        }
        let recovered = plan.recover_mod_q(&residues);
        for (i, (&v, &r)) in integers.iter().zip(recovered.iter()).enumerate() {
            let expected = v % crate::RING_Q;
            assert_eq!(r, expected, "coefficient {i}: {v} mod q");
        }
    }

    // keep: negative integers recover as their centered representatives
    #[test]
    fn garner_recovers_negative_integers() {
        let plan = RnsPlan::with_count(3);
        let count = 3;
        let negatives = sample(9, NTT_LEN, 1 << 20);
        let mut residues = vec![0_u64; count * NTT_LEN];
        for u in 0..count {
            for (i, &v) in negatives.iter().enumerate() {
                residues[u * NTT_LEN + i] = (PRIMES[u] - v % PRIMES[u]) % PRIMES[u];
            }
        }
        let recovered = plan.recover_mod_q(&residues);
        for (i, (&v, &r)) in negatives.iter().zip(recovered.iter()).enumerate() {
            let expected = (u128::from(crate::RING_Q) - (u128::from(v) % u128::from(crate::RING_Q)))
                % u128::from(crate::RING_Q);
            assert_eq!(u128::from(r), expected, "coefficient {i}: -{v} mod q");
        }
    }

    // keep: the regime selection follows the bound arithmetic — the
    // paper's Table 15 rows: two lanes narrow, three lanes full.
    #[test]
    fn regime_selection_follows_bounds() {
        // 2^40: one lane (half-modulus ≈ 2^49).
        assert_eq!(RnsPlan::for_bound(1_u128 << 40).prime_count(), 1);
        // 2^60: two lanes (half-modulus ≈ 2^99).
        assert_eq!(RnsPlan::for_bound(1_u128 << 60).prime_count(), 2);
        assert_eq!(RnsPlan::for_bound(1_u128 << 98).prime_count(), 2);
        // 2^100: three lanes (the full R_q × R_q regime).
        assert_eq!(RnsPlan::for_bound(1_u128 << 100).prime_count(), 3);
        assert_eq!(RnsPlan::for_bound(u128::MAX).prime_count(), 3);
    }
}

// The AVX-512 IFMA batch backend: eight independent transforms per
// register, every Shoup multiply in `vpmadd52` pairs — the paper's
// Appendix B.2 `shoup-mul` row realized on the units it was sized for:
// intermediates inside `[0, 2p) ⊂ [0, 2^52)`, two bits of headroom.
#[cfg(target_arch = "x86_64")]
mod vec {
    use super::NTT_LEN;
    use core::arch::x86_64::*;

    /// Whether the host carries the IFMA pipeline.
    pub fn supported() -> bool {
        static SUPPORTED: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
        *SUPPORTED.get_or_init(|| {
            if std::env::var_os("KESTREL_NO_IFMA").is_some() {
                return false;
            }
            std::arch::is_x86_feature_detected!("avx512ifma")
                && std::arch::is_x86_feature_detected!("avx512f")
        })
    }

    /// The vector Shoup multiply: `w·v (mod p)` over eight lanes, `w < p`
    /// and `v < 2p` — `q = ⌊wsh·v/2^52⌋` from the product's high lanes,
    /// `r = w·v − q·p` from the two low-lane products.
    #[target_feature(enable = "avx512f,avx512ifma")]
    unsafe fn shoup_vec(w: __m512i, wsh: __m512i, v: __m512i, p: __m512i) -> __m512i {
        // The ISA's accumulation semantics: `vpmadd52lo` contributes the
        // product's bits [0, 52), `vpmadd52hi` its bits [52, 104) — so the
        // remainder rides the low-52 lanes with a bias fold:
        // `r = (w·v mod 2^52 + 2^52 − q·p mod 2^52) mod 2^52`, the value
        // the classical Shoup bound keeps inside `[0, 2p) ⊂ [0, 2^52)`.
        let zero = _mm512_setzero_si512();
        let q = _mm512_madd52hi_epu64(zero, wsh, v);
        let a = _mm512_madd52lo_epu64(zero, w, v);
        let b = _mm512_madd52lo_epu64(zero, q, p);
        // The 2^64 wrap vanishes under the 52-bit mask (2^64 ≡ 0 mod 2^52),
        // so the masked subtraction alone recovers the remainder.
        _mm512_and_si512(
            _mm512_sub_epi64(a, b),
            _mm512_set1_epi64(((1_u64 << 52) - 1) as i64),
        )
    }

    /// One conditional fold: `v − 2p·(v ≥ 2p)`.
    #[target_feature(enable = "avx512f,avx512ifma")]
    unsafe fn fold_2p_vec(v: __m512i, p2: __m512i) -> __m512i {
        let ge = _mm512_cmpgt_epu64_mask(v, _mm512_sub_epi64(p2, _mm512_set1_epi64(1)));
        _mm512_mask_sub_epi64(v, ge, v, p2)
    }

    /// The batched forward Gentleman–Sande transform: `soa[f]` holds
    /// coefficient `f` of eight elements, one per lane; the spectra land
    /// bit-reversed, values in `[0, 2p)`.
    ///
    /// # Safety
    /// Requires the host's IFMA pipeline ([`supported`]).
    #[target_feature(enable = "avx512f,avx512ifma")]
    unsafe fn ntt_gs_vec(
        soa: &mut [[u64; 8]; NTT_LEN],
        twiddles: &[[u64; 2]; NTT_LEN],
        p: __m512i,
    ) {
        let p2 = _mm512_add_epi64(p, p);
        let mut cursor = 0;
        for s in 0..7 {
            let half = 1_usize << (6 - s);
            let block = half * 2;
            let tw = &twiddles[cursor..cursor + half];
            cursor += half;
            let mut start = 0;
            while start < NTT_LEN {
                for j in 0..half {
                    let u = load(&soa[start + j]);
                    let v = load(&soa[start + j + half]);
                    let sum = fold_2p_vec(_mm512_add_epi64(u, v), p2);
                    let diff = fold_2p_vec(_mm512_sub_epi64(_mm512_add_epi64(u, p2), v), p2);
                    store(&mut soa[start + j], sum);
                    let w = _mm512_set1_epi64(tw[j][0] as i64);
                    let wsh = _mm512_set1_epi64(tw[j][1] as i64);
                    store(&mut soa[start + j + half], shoup_vec(w, wsh, diff, p));
                }
                start += block;
            }
        }
    }

    /// The batched inverse: the stage-mirrored transpose butterflies, then
    /// the untwist into plain residues below `p`.
    ///
    /// # Safety
    /// Requires the host's IFMA pipeline ([`supported`]).
    #[target_feature(enable = "avx512f,avx512ifma")]
    unsafe fn intt_ct_vec(
        soa: &mut [[u64; 8]; NTT_LEN],
        inv_twiddles: &[[u64; 2]; NTT_LEN],
        inv2: &[u64; 2],
        untwist: &[[u64; 2]; NTT_LEN],
        p: __m512i,
    ) {
        let p2 = _mm512_add_epi64(p, p);
        let mut cursor = NTT_LEN - 1;
        for s_back in 0..7 {
            let s = 6 - s_back;
            let half = 1_usize << (6 - s);
            let block = half * 2;
            cursor -= half;
            let tw = &inv_twiddles[cursor..cursor + half];
            let mut start = 0;
            while start < NTT_LEN {
                for j in 0..half {
                    let x = load(&soa[start + j]);
                    let y = load(&soa[start + j + half]);
                    let w = _mm512_set1_epi64(tw[j][0] as i64);
                    let wsh = _mm512_set1_epi64(tw[j][1] as i64);
                    let t = shoup_vec(w, wsh, y, p);
                    let sum = fold_2p_vec(_mm512_add_epi64(x, t), p2);
                    let diff = fold_2p_vec(_mm512_sub_epi64(_mm512_add_epi64(x, p2), t), p2);
                    let i2 = _mm512_set1_epi64(inv2[0] as i64);
                    let i2sh = _mm512_set1_epi64(inv2[1] as i64);
                    store(&mut soa[start + j], shoup_vec(i2, i2sh, sum, p));
                    store(&mut soa[start + j + half], shoup_vec(i2, i2sh, diff, p));
                }
                start += block;
            }
        }
        // The untwist: plain constants, Shoup pairs, folded below p.
        for f in 0..NTT_LEN {
            let x = load(&soa[f]);
            let w = _mm512_set1_epi64(untwist[f][0] as i64);
            let wsh = _mm512_set1_epi64(untwist[f][1] as i64);
            let r = shoup_vec(w, wsh, x, p);
            // Fold below p for the Garner recovery: at most one subtract.
            let ge = _mm512_cmpgt_epu64_mask(r, _mm512_sub_epi64(p, _mm512_set1_epi64(1)));
            store(&mut soa[f], _mm512_mask_sub_epi64(r, ge, r, p));
        }
    }

    #[inline]
    unsafe fn load(row: &[u64; 8]) -> __m512i {
        _mm512_loadu_si512(row.as_ptr().cast())
    }

    #[inline]
    unsafe fn store(row: &mut [u64; 8], value: __m512i) {
        _mm512_storeu_si512(row.as_mut_ptr().cast(), value)
    }

    /// The batched forward negacyclic NTT of up to eight elements under one
    /// prime: the caller packs plain residues into `soa` (coefficient
    /// major, lane minor, unused lanes zero); the spectra land in place.
    pub fn forward_batch8(prime: &super::PrimeTables, soa: &mut [[u64; 8]; NTT_LEN]) {
        if !supported() {
            forward_batch8_scalar(prime, soa);
            return;
        }
        // SAFETY: the host's IFMA pipeline is present.
        unsafe {
            let p = _mm512_set1_epi64(prime.p as i64);
            // The twist: plain a_i against the twist's Shoup pairs.
            for f in 0..NTT_LEN {
                let x = load(&soa[f]);
                let w = _mm512_set1_epi64(prime.twist[f][0] as i64);
                let wsh = _mm512_set1_epi64(prime.twist[f][1] as i64);
                store(&mut soa[f], shoup_vec(w, wsh, x, p));
            }
            ntt_gs_vec(soa, &prime.fwd_twiddles, p);
        }
    }

    /// The scalar fallback of the batched forward — identical semantics,
    /// element by element.
    fn forward_batch8_scalar(prime: &super::PrimeTables, soa: &mut [[u64; 8]; NTT_LEN]) {
        for lane in 0..8 {
            let mut row = [0_u64; NTT_LEN];
            for (f, slot) in row.iter_mut().enumerate() {
                *slot = soa[f][lane];
            }
            for f in 0..NTT_LEN {
                let [w, wsh] = prime.twist[f];
                row[f] = super::shoup(w, wsh, row[f], prime.p);
            }
            ntt_gs_lane(&mut row, prime);
            for f in 0..NTT_LEN {
                soa[f][lane] = row[f];
            }
        }
    }

    /// The scalar Gentleman–Sande transform of one lane's row.
    fn ntt_gs_lane(a: &mut [u64], prime: &super::PrimeTables) {
        let p = prime.p;
        let mut cursor = 0;
        for s in 0..7 {
            let half = 1_usize << (6 - s);
            let block = half * 2;
            let tw = &prime.fwd_twiddles[cursor..cursor + half];
            cursor += half;
            let mut start = 0;
            while start < NTT_LEN {
                for j in 0..half {
                    let u = a[start + j];
                    let v = a[start + j + half];
                    let sum = u + v;
                    let diff = u + 2 * p - v;
                    let s_sum = if sum >= 2 * p { sum - 2 * p } else { sum };
                    let s_diff = if diff >= 2 * p { diff - 2 * p } else { diff };
                    a[start + j] = s_sum;
                    let [w, wsh] = tw[j];
                    a[start + j + half] = super::shoup(w, wsh, s_diff, p);
                }
                start += block;
            }
        }
    }

    /// The batched inverse negacyclic NTT of up to eight elements under one
    /// prime: bit-reversed spectra in, plain residues below `p` out.
    pub fn inverse_batch8(prime: &super::PrimeTables, soa: &mut [[u64; 8]; NTT_LEN]) {
        if !supported() {
            inverse_batch8_scalar(prime, soa);
            return;
        }
        // SAFETY: the host's IFMA pipeline is present.
        unsafe {
            let p = _mm512_set1_epi64(prime.p as i64);
            intt_ct_vec(
                soa,
                &prime.inv_twiddles,
                &prime.inv2,
                &prime.untwist,
                p,
            );
        }
    }

    /// The scalar fallback of the batched inverse.
    fn inverse_batch8_scalar(prime: &super::PrimeTables, soa: &mut [[u64; 8]; NTT_LEN]) {
        for lane in 0..8 {
            let mut row = [0_u64; NTT_LEN];
            for (f, slot) in row.iter_mut().enumerate() {
                *slot = soa[f][lane];
            }
            intt_ct_lane(&mut row, prime);
            for f in 0..NTT_LEN {
                soa[f][lane] = row[f];
            }
        }
    }

    /// The scalar inverse transform of one lane's row.
    fn intt_ct_lane(a: &mut [u64], prime: &super::PrimeTables) {
        let p = prime.p;
        let [inv2, inv2_sh] = prime.inv2;
        let mut cursor = NTT_LEN - 1;
        for s_back in 0..7 {
            let s = 6 - s_back;
            let half = 1_usize << (6 - s);
            let block = half * 2;
            cursor -= half;
            let tw = &prime.inv_twiddles[cursor..cursor + half];
            let mut start = 0;
            while start < NTT_LEN {
                for j in 0..half {
                    let x = a[start + j];
                    let y = a[start + j + half];
                    let [w, wsh] = tw[j];
                    let t = super::shoup(w, wsh, y, p);
                    let sum = x + t;
                    let diff = x + 2 * p - t;
                    let s_sum = if sum >= 2 * p { sum - 2 * p } else { sum };
                    let s_diff = if diff >= 2 * p { diff - 2 * p } else { diff };
                    a[start + j] = super::shoup(inv2, inv2_sh, s_sum, p);
                    a[start + j + half] = super::shoup(inv2, inv2_sh, s_diff, p);
                }
                start += block;
            }
        }
        for f in 0..NTT_LEN {
            let [w, wsh] = prime.untwist[f];
            let r = super::shoup(w, wsh, a[f], p);
            a[f] = if r >= p { r - p } else { r };
        }
    }
}
#[cfg(target_arch = "x86_64")]
pub(crate) use vec::forward_batch8;
#[cfg(target_arch = "x86_64")]
pub(crate) use vec::inverse_batch8;

impl RnsPlan {
    /// The batched forward transform of eight elements under prime `u`:
    /// the SoA buffer holds coefficient-major, lane-minor plain residues
    /// (unused lanes zero); the spectra land in place. The IFMA backend
    /// batches eight butterflies per register; the scalar fallback runs the
    /// same transform lane by lane.
    #[cfg(target_arch = "x86_64")]
    pub(crate) fn forward_soa8(&self, prime: usize, soa: &mut [[u64; 8]; NTT_LEN]) {
        vec::forward_batch8(&self.tables[prime], soa);
    }

    /// The batched inverse transform of eight elements under prime `u`:
    /// bit-reversed spectra in, plain residues out, in place.
    #[cfg(target_arch = "x86_64")]
    pub(crate) fn inverse_soa8(&self, prime: usize, soa: &mut [[u64; 8]; NTT_LEN]) {
        vec::inverse_batch8(&self.tables[prime], soa);
    }
}

#[cfg(target_arch = "x86_64")]
#[cfg(test)]
mod batch_tests {
    use super::vec::{forward_batch8, inverse_batch8};
    use super::{PrimeTables, RnsPlan, NTT_LEN};

    // keep: the batched transform matches the single-element transform
    #[test]
    fn batch8_matches_single_element() {
        let plan = RnsPlan::with_count(3);
        let prime: &PrimeTables = plan.tables().first().expect("one prime");
        // Six elements: a full batch of eight with two unused lanes.
        let mut elements = vec![[0_u64; NTT_LEN]; 6];
        for (e, element) in elements.iter_mut().enumerate() {
            let mut state = (17 + e as u64) | 1;
            for f in element.iter_mut() {
                state = state
                    .wrapping_mul(6_364_136_223_846_793_005)
                    .wrapping_add(1_442_695_040_888_963_407);
                *f = (state >> 33) % prime.p;
            }
        }
        // The single-element reference through the plan's own forward.
        let mut reference = vec![0_u64; 6 * NTT_LEN];
        for (e, element) in elements.iter().enumerate() {
            let mut plain = vec![0_u64; 3 * NTT_LEN];
            plain[..NTT_LEN].copy_from_slice(element);
            let mut spectra = vec![0_u64; 3 * NTT_LEN];
            plan.forward(&plain, &mut spectra);
            reference[e * NTT_LEN..(e + 1) * NTT_LEN].copy_from_slice(&spectra[..NTT_LEN]);
        }
        // The batched path: pack, transform, compare per lane.
        let mut soa = [[0_u64; 8]; NTT_LEN];
        for f in 0..NTT_LEN {
            for (lane, element) in elements.iter().enumerate() {
                soa[f][lane] = element[f];
            }
        }
        forward_batch8(prime, &mut soa);
        for (e, slot) in reference.chunks_exact_mut(NTT_LEN).enumerate() {
            for f in 0..NTT_LEN {
                assert_eq!(soa[f][e] % prime.p, slot[f] % prime.p, "element {e} coeff {f}");
            }
        }
        // The inverse round trip: back to the plain residues.
        inverse_batch8(prime, &mut soa);
        for (e, element) in elements.iter().enumerate() {
            for f in 0..NTT_LEN {
                assert_eq!(soa[f][e], element[f], "round trip {e}/{f}");
            }
        }
    }
}
