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
    /// The untwist table scaled by `2^{−7}`: the seven per-stage halvings
    /// of the mirrored inverse fold into the final untwist — the paper's
    /// Table 14 note that the `gs`/`ct` pair "folds `2^{−d}` into final
    /// twiddles" — so the inverse butterflies run one Shoup multiply each
    /// instead of three.
    untwist_scaled: [[u64; 2]; NTT_LEN],
    /// The forward stage twiddles `ω^{j·2^{s}}`, stage-major, Shoup pairs.
    fwd_twiddles: [[u64; 2]; NTT_LEN],
    /// The inverse stage twiddles `ω^{−j·2^{s}}`, stage-major, Shoup pairs.
    inv_twiddles: [[u64; 2]; NTT_LEN],
    /// `2^52 mod p = 4·(2^50 − p)` — the deferred-sum end fold: a lane pair
    /// `(hi, lo)` holds `S = hi·2^52 + lo` exactly (the ISA's 52-bit field
    /// split), and `S ≡ hi·p52 + lo (mod p)` — the paper's
    /// `2^52 ≡ 4c_r (mod p_r)`.
    pub(crate) p52: u64,
}

/// The scalar reference of the deferred lane-pair fold: `S = hi·2^52 + lo
/// ≡ hi·p52 + lo (mod p)` in `u128`, folded by [`RnsPlan::fold_u128_at`]
/// — the reference the vector fold is differentially tested against.
#[inline]
pub(crate) fn fold_pair(table: &PrimeTables, lo: u64, hi: u64) -> u64 {
    let value = u128::from(hi) * u128::from(table.p52) + u128::from(lo);
    let mut v = value;
    while v >> 64 > 0 {
        let hi_limb = (v >> 64) as u64;
        let lo_limb = v as u64;
        v = u128::from(hi_limb) * u128::from(table.p64) + u128::from(lo_limb);
    }
    let x = v as u64;
    let estimate = (u128::from(x) * u128::from(table.barrett_magic)) >> 63;
    let mut r = x.wrapping_sub((estimate as u64).wrapping_mul(table.p));
    while r >= table.p {
        r -= table.p;
    }
    r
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
        let mut untwist_scaled = [[0_u64; 2]; NTT_LEN];
        let mut fwd_twiddles = [[0_u64; 2]; NTT_LEN];
        let mut inv_twiddles = [[0_u64; 2]; NTT_LEN];

        // The untwist tables: ψ^{−i}, plain, and ψ^{−i}·2^{−7} scaled — the
        // seven halvings folded once (ψ carries order 256: ψ^{−i} =
        // ψ^{(256−i) mod 256}).
        let inv_128 = pow_mod((p + 1) / 2, 7, p);
        let mut psi_pow = 1_u64;
        for i in 0..NTT_LEN {
            let t = psi_pow;
            twist[i] = [t, shoup_of(t, p)];
            let u = pow_mod(psi, ((256 - i) & 255) as u64, p);
            untwist[i] = [u, shoup_of(u, p)];
            let us = ((u128::from(u) * u128::from(inv_128)) % u128::from(p)) as u64;
            untwist_scaled[i] = [us, shoup_of(us, p)];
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
        let p52 = (1_u64 << 52) - 4 * p;
        let p64 = ((1_u128 << 64) % u128::from(p)) as u64;
        let barrett_magic = (u128::from(1_u64 << 63) / u128::from(p)) as u64;
        Self {
            p,
            p64,
            barrett_magic,
            twist,
            untwist,
            untwist_scaled,
            fwd_twiddles,
            inv_twiddles,
            p52,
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

/// The scalar Barrett reduction of one `R_q` word below `p` — the
/// differential reference the vector reduction is pinned against.
#[inline]
pub(crate) fn barrett_reduce(word: u64, table: &PrimeTables) -> u64 {
    let estimate = (u128::from(word) * u128::from(table.barrett_magic)) >> 63;
    let mut r = word.wrapping_sub((estimate as u64).wrapping_mul(table.p));
    while r >= table.p {
        r -= table.p;
    }
    r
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

/// The Garner constants of a plan — hoisted once per plan instead of
/// rebuilt per recovery: for prime `u ≥ 1`, `prefix_mod[j][u] =
/// (p_0···p_{j−1}) mod p_u`, `prefix_inv[u] = (p_0···p_{u−1})^{-1}
/// mod p_u`, and `prefix_full[u]` the three-limb running product.
#[derive(Clone, Debug)]
struct GarnerTables {
    prefix_mod: [[u64; MAX_PRIMES]; MAX_PRIMES],
    prefix_inv: [u64; MAX_PRIMES],
    prefix_full: [[u64; 3]; MAX_PRIMES],
}

impl GarnerTables {
    fn build(tables: &[PrimeTables]) -> Self {
        let count = tables.len();
        let mut out = Self {
            prefix_mod: [[1; MAX_PRIMES]; MAX_PRIMES],
            prefix_inv: [0; MAX_PRIMES],
            prefix_full: [[1, 0, 0]; MAX_PRIMES],
        };
        for u in 1..count {
            let p_u = tables[u].p;
            let mut prefix: u64 = 1;
            for l in 0..u {
                prefix = ((u128::from(prefix) * u128::from(tables[l].p)) % u128::from(p_u)) as u64;
            }
            out.prefix_inv[u] = pow_mod(prefix, p_u - 2, p_u);
            out.prefix_full[u] = mul_limbs_u64(&out.prefix_full[u - 1], tables[u - 1].p);
            for v in u..count {
                let p_v = tables[v].p;
                let mut acc: u128 = 0;
                for limb in out.prefix_full[u].iter().rev() {
                    acc = (acc * ((1_u128 << 64) % u128::from(p_v)) + u128::from(*limb))
                        % u128::from(p_v);
                }
                out.prefix_mod[u][v] = acc as u64;
            }
        }
        out
    }
}

/// A committed arithmetic plan: the prime subset and their tables.
///
/// [`RnsPlan::for_bound`] chooses the smallest prime count whose CRT
/// half-modulus covers the caller's declared integer coefficient bound —
/// the paper's Table 15 regime selection, by arithmetic.
#[derive(Clone, Debug)]
pub struct RnsPlan {
    tables: Vec<PrimeTables>,
    /// The hoisted Garner recovery constants.
    garner: GarnerTables,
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
        let garner = GarnerTables::build(&tables);
        Self {
            tables,
            garner,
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
    ///
    /// The inv2-hoisted schedule: one Shoup multiply per butterfly, the
    /// `2^{−7}` scaling carried by the scaled untwist — matching the
    /// vector kernel's lane semantics exactly.
    pub fn inverse(&self, spectra_in: &[u64], plain_out: &mut [u64]) {
        for (u, table) in self.tables.iter().enumerate() {
            let spec = &mut plain_out[u * NTT_LEN..(u + 1) * NTT_LEN];
            spec.copy_from_slice(&spectra_in[u * NTT_LEN..(u + 1) * NTT_LEN]);
            intt_ct(spec, table);
            for i in 0..NTT_LEN {
                let [w, wsh] = table.untwist_scaled[i];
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
        // The hoisted Garner constants: `prefix_mod`, `prefix_inv`,
        // `prefix_full` — built once per plan, read per coefficient.
        let prefix_mod = &self.garner.prefix_mod;
        let prefix_inv = &self.garner.prefix_inv;
        let prefix_full = &self.garner.prefix_full;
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
/// natural out — the `2^{−7}` scaling hoisted into the scaled untwist, one
/// Shoup multiply per butterfly.
fn intt_ct(a: &mut [u64], table: &PrimeTables) {
    let p = table.p;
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
                a[start + j] = s_sum;
                a[start + j + half] = s_diff;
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
                // The full lane width — the narrow ladder masked the lazy
                // regimes; the differentials must see the whole range.
                state % p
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
    // keep: the transform matches direct evaluation at full range
    #[test]
    fn ntt_matches_direct_evaluation_full_range() {
        let plan = RnsPlan::with_count(2);
        let p = PRIMES[0];
        let psi = find_psi(p);
        // Full-range words, not the narrow sample ladder.
        let mut state = 0x0DD_BA11_u64 | 1;
        let a: Vec<u64> = (0..NTT_LEN)
            .map(|_| {
                state = state
                    .wrapping_mul(6_364_136_223_846_793_005)
                    .wrapping_add(1_442_695_040_888_963_407);
                state % p
            })
            .collect();
        let mut input = vec![0_u64; 2 * NTT_LEN];
        input[..NTT_LEN].copy_from_slice(&a);
        let mut out = vec![0_u64; 2 * NTT_LEN];
        plan.forward(&input, &mut out);
        let mut psi_pows = vec![1_u64; 256];
        for i in 1..256 {
            psi_pows[i] = ((u128::from(psi_pows[i - 1]) * u128::from(psi)) % u128::from(p)) as u64;
        }
        let mut bad = 0;
        for k in 0..NTT_LEN {
            let node = psi_pows[(2 * k + 1) % 256];
            let mut acc = 0_u128;
            let mut nodepow = 1_u64;
            for i in 0..NTT_LEN {
                acc += u128::from(a[i]) * u128::from(nodepow);
                nodepow = ((u128::from(nodepow) * u128::from(node)) % u128::from(p)) as u64;
            }
            let expected = (acc % u128::from(p)) as u64;
            let brv = bitrev7(k);
            if out[brv] % p != expected {
                bad += 1;
            }
        }
        assert_eq!(bad, 0, "{bad} of 128 spectrum nodes off at full range");
    }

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

    /// The two-op Shoup schedule: two shoup-muls interleaved — both
    /// quotients issue before both products, both corrections before both
    /// subtractions — so the two serial chains (`q → q·p → subtract`)
    /// overlap instead of stacking latencies, the butterfly pair's
    /// throughput floor. The lane semantics are exactly two
    /// [`shoup_vec`] calls.
    #[target_feature(enable = "avx512f,avx512ifma")]
    unsafe fn shoup_pair(
        w0: __m512i,
        wsh0: __m512i,
        v0: __m512i,
        w1: __m512i,
        wsh1: __m512i,
        v1: __m512i,
        p: __m512i,
    ) -> (__m512i, __m512i) {
        let zero = _mm512_setzero_si512();
        let q0 = _mm512_madd52hi_epu64(zero, wsh0, v0);
        let q1 = _mm512_madd52hi_epu64(zero, wsh1, v1);
        let a0 = _mm512_madd52lo_epu64(zero, w0, v0);
        let a1 = _mm512_madd52lo_epu64(zero, w1, v1);
        let b0 = _mm512_madd52lo_epu64(zero, q0, p);
        let b1 = _mm512_madd52lo_epu64(zero, q1, p);
        let mask = _mm512_set1_epi64(((1_u64 << 52) - 1) as i64);
        (
            _mm512_and_si512(_mm512_sub_epi64(a0, b0), mask),
            _mm512_and_si512(_mm512_sub_epi64(a1, b1), mask),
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
    /// The kernel round's cuts: butterflies run in **pairs** on the
    /// two-op Shoup schedule (both quotients, both products, both
    /// corrections interleaved), and the difference path runs **lazy** —
    /// `u + 2p − v` lands in `[0, 4p) ⊂ [0, 2^52)` and feeds the Shoup
    /// multiply unreduced (its remainder bound holds for any input
    /// below `2^52`), the fold the pre-round kernel paid dropped.
    /// Only the sum path keeps its single conditional fold: the next
    /// stage's `u + v` needs both operands back under `2p`.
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
                if half == 1 {
                    // The last stage's single butterfly: one Shoup, unpaired.
                    let u = load(&soa[start]);
                    let v = load(&soa[start + 1]);
                    let sum = fold_2p_vec(_mm512_add_epi64(u, v), p2);
                    let diff = _mm512_sub_epi64(_mm512_add_epi64(u, p2), v);
                    store(&mut soa[start], sum);
                    let w = _mm512_set1_epi64(tw[0][0] as i64);
                    let wsh = _mm512_set1_epi64(tw[0][1] as i64);
                    store(&mut soa[start + 1], shoup_vec(w, wsh, diff, p));
                    start += block;
                    continue;
                }
                let mut j = 0;
                while j + 1 < half {
                    let u0 = load(&soa[start + j]);
                    let v0 = load(&soa[start + j + half]);
                    let u1 = load(&soa[start + j + 1]);
                    let v1 = load(&soa[start + j + 1 + half]);
                    let sum0 = fold_2p_vec(_mm512_add_epi64(u0, v0), p2);
                    let sum1 = fold_2p_vec(_mm512_add_epi64(u1, v1), p2);
                    let diff0 = _mm512_sub_epi64(_mm512_add_epi64(u0, p2), v0);
                    let diff1 = _mm512_sub_epi64(_mm512_add_epi64(u1, p2), v1);
                    store(&mut soa[start + j], sum0);
                    store(&mut soa[start + j + 1], sum1);
                    let (r0, r1) = shoup_pair(
                        _mm512_set1_epi64(tw[j][0] as i64),
                        _mm512_set1_epi64(tw[j][1] as i64),
                        diff0,
                        _mm512_set1_epi64(tw[j + 1][0] as i64),
                        _mm512_set1_epi64(tw[j + 1][1] as i64),
                        diff1,
                        p,
                    );
                    store(&mut soa[start + j + half], r0);
                    store(&mut soa[start + j + 1 + half], r1);
                    j += 2;
                }
                if j < half {
                    let u = load(&soa[start + j]);
                    let v = load(&soa[start + j + half]);
                    let sum = fold_2p_vec(_mm512_add_epi64(u, v), p2);
                    let diff = _mm512_sub_epi64(_mm512_add_epi64(u, p2), v);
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
    /// The kernel round's cut: the seven per-stage `2^{−1}` Shoup
    /// multiplies are **hoisted out of the butterflies entirely** — the
    /// overall `2^{−7}` scaling folds into the untwist constants
    /// (`untwist_scaled`, the paper's Table 14 note that the `gs`/`ct`
    /// pair folds `2^{−d}` into the final twiddles) — so each butterfly
    /// runs **one** Shoup multiply instead of three. The butterflies run
    /// in pairs on the two-op schedule. Both outputs keep their single
    /// conditional fold: the CT pairing flips a slot's role between
    /// stages (a `y`-slot of stage `k` is the `x`-slot of stage `k+1`),
    /// so the difference path's laziness — the forward kernel's free cut —
    /// is not sound here, and the fold stays.
    ///
    /// # Safety
    /// Requires the host's IFMA pipeline ([`supported`]).
    #[target_feature(enable = "avx512f,avx512ifma")]
    unsafe fn intt_ct_vec(
        soa: &mut [[u64; 8]; NTT_LEN],
        inv_twiddles: &[[u64; 2]; NTT_LEN],
        untwist_scaled: &[[u64; 2]; NTT_LEN],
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
                if half == 1 {
                    let x = load(&soa[start]);
                    let y = load(&soa[start + 1]);
                    let w = _mm512_set1_epi64(tw[0][0] as i64);
                    let wsh = _mm512_set1_epi64(tw[0][1] as i64);
                    let t = shoup_vec(w, wsh, y, p);
                    let sum = fold_2p_vec(_mm512_add_epi64(x, t), p2);
                    let diff = fold_2p_vec(_mm512_sub_epi64(_mm512_add_epi64(x, p2), t), p2);
                    store(&mut soa[start], sum);
                    store(&mut soa[start + 1], diff);
                    start += block;
                    continue;
                }
                let mut j = 0;
                while j + 1 < half {
                    let x0 = load(&soa[start + j]);
                    let y0 = load(&soa[start + j + half]);
                    let x1 = load(&soa[start + j + 1]);
                    let y1 = load(&soa[start + j + 1 + half]);
                    let (t0, t1) = shoup_pair(
                        _mm512_set1_epi64(tw[j][0] as i64),
                        _mm512_set1_epi64(tw[j][1] as i64),
                        y0,
                        _mm512_set1_epi64(tw[j + 1][0] as i64),
                        _mm512_set1_epi64(tw[j + 1][1] as i64),
                        y1,
                        p,
                    );
                    let sum0 = fold_2p_vec(_mm512_add_epi64(x0, t0), p2);
                    let sum1 = fold_2p_vec(_mm512_add_epi64(x1, t1), p2);
                    let diff0 = fold_2p_vec(
                        _mm512_sub_epi64(_mm512_add_epi64(x0, p2), t0),
                        p2,
                    );
                    let diff1 = fold_2p_vec(
                        _mm512_sub_epi64(_mm512_add_epi64(x1, p2), t1),
                        p2,
                    );
                    store(&mut soa[start + j], sum0);
                    store(&mut soa[start + j + 1], sum1);
                    store(&mut soa[start + j + half], diff0);
                    store(&mut soa[start + j + 1 + half], diff1);
                    j += 2;
                }
                if j < half {
                    let x = load(&soa[start + j]);
                    let y = load(&soa[start + j + half]);
                    let w = _mm512_set1_epi64(tw[j][0] as i64);
                    let wsh = _mm512_set1_epi64(tw[j][1] as i64);
                    let t = shoup_vec(w, wsh, y, p);
                    let sum = fold_2p_vec(_mm512_add_epi64(x, t), p2);
                    let diff = fold_2p_vec(_mm512_sub_epi64(_mm512_add_epi64(x, p2), t), p2);
                    store(&mut soa[start + j], sum);
                    store(&mut soa[start + j + half], diff);
                }
                start += block;
            }
        }
        // The untwist: the scaled constants absorb the 2^{−7} of the seven
        // hoisted halvings — paired Shoup multiplies, folded below `p` for
        // the Garner recovery.
        let mut f = 0;
        while f + 1 < NTT_LEN {
            let x0 = load(&soa[f]);
            let x1 = load(&soa[f + 1]);
            let (r0, r1) = shoup_pair(
                _mm512_set1_epi64(untwist_scaled[f][0] as i64),
                _mm512_set1_epi64(untwist_scaled[f][1] as i64),
                x0,
                _mm512_set1_epi64(untwist_scaled[f + 1][0] as i64),
                _mm512_set1_epi64(untwist_scaled[f + 1][1] as i64),
                x1,
                p,
            );
            let ge0 = _mm512_cmpgt_epu64_mask(r0, _mm512_sub_epi64(p, _mm512_set1_epi64(1)));
            let ge1 = _mm512_cmpgt_epu64_mask(r1, _mm512_sub_epi64(p, _mm512_set1_epi64(1)));
            store(&mut soa[f], _mm512_mask_sub_epi64(r0, ge0, r0, p));
            store(&mut soa[f + 1], _mm512_mask_sub_epi64(r1, ge1, r1, p));
            f += 2;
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
            // The twist: plain a_i against the twist's Shoup pairs — the
            // 128 independent multiplies run on the two-op schedule.
            let mut f = 0;
            while f + 1 < NTT_LEN {
                let x0 = load(&soa[f]);
                let x1 = load(&soa[f + 1]);
                let (r0, r1) = shoup_pair(
                    _mm512_set1_epi64(prime.twist[f][0] as i64),
                    _mm512_set1_epi64(prime.twist[f][1] as i64),
                    x0,
                    _mm512_set1_epi64(prime.twist[f + 1][0] as i64),
                    _mm512_set1_epi64(prime.twist[f + 1][1] as i64),
                    x1,
                    p,
                );
                store(&mut soa[f], r0);
                store(&mut soa[f + 1], r1);
                f += 2;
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

    /// The deferred MAC of one accumulator row against one source row:
    /// each of the 128 coefficient lanes accumulates `a·w` split at the
    /// ISA's 52-bit fields — `lo += (a·w) mod 2^52`, `hi += (a·w) >> 52`
    /// — so the lane pair holds `S = hi·2^52 + lo` **exactly** for up to
    /// `2^12` terms (each low field stays below `2^52`, so the 64-bit
    /// lanes never wrap: the paper's deferred 116-bit ifma sums).
    ///
    /// The kernel round's replacement of the u128 accumulation lanes:
    /// two `vpmadd52` per eight coefficients against the scalar path's
    /// eight `u128` multiply-accumulates.
    pub fn mac_row(band_row: &[u64], w_row: &[u64], acc_lo: &mut [u64], acc_hi: &mut [u64]) {
        debug_assert_eq!(band_row.len(), NTT_LEN);
        debug_assert_eq!(w_row.len(), NTT_LEN);
        if supported() {
            // SAFETY: the host's IFMA pipeline is present; the row lengths
            // are pinned by the debug contract above.
            unsafe { mac_row_vec(band_row.as_ptr(), w_row.as_ptr(), acc_lo.as_mut_ptr(), acc_hi.as_mut_ptr()) };
        } else {
            mac_row_scalar(band_row, w_row, acc_lo, acc_hi);
        }
    }

    /// The IFMA body of [`mac_row`]: sixteen `(lo, hi)` madd pairs over the
    /// row's coefficient lanes. Compiled with the feature flags on so the
    /// intrinsics inline to instructions, not outlined calls.
    ///
    /// # Safety
    /// Requires the host's IFMA pipeline; the four pointers each address
    /// 128 contiguous lanes.
    #[target_feature(enable = "avx512f,avx512ifma")]
    unsafe fn mac_row_vec(band: *const u64, w: *const u64, lo: *mut u64, hi: *mut u64) {
        for g in 0..NTT_LEN / 8 {
            let a = _mm512_loadu_si512(band.add(8 * g).cast());
            let x = _mm512_loadu_si512(w.add(8 * g).cast());
            let l = _mm512_loadu_si512(lo.add(8 * g).cast());
            let h = _mm512_loadu_si512(hi.add(8 * g).cast());
            _mm512_storeu_si512(lo.add(8 * g).cast(), _mm512_madd52lo_epu64(l, a, x));
            _mm512_storeu_si512(hi.add(8 * g).cast(), _mm512_madd52hi_epu64(h, a, x));
        }
    }

    /// The blocked MAC of one `(k, u)` accumulator against a full SoA of
    /// witness spectra: per coefficient `f`, the band's scalar broadcast
    /// multiplies the eight column-lanes of `w_soa[f]`, the lane pairs
    /// accumulating the products — one broadcast and one vector multiply
    /// per coefficient where the per-column kernel paid a full row of
    /// madds per column. The register-blocked column discipline of the
    /// paper's Algorithm 1: the A-band row is read once for eight
    /// columns, the accumulator lanes stay resident.
    pub fn mac_row_blocked(
        band_row: &[u64],
        w_soa: &[[u64; 8]; NTT_LEN],
        acc_lo: &mut [[u64; 8]; NTT_LEN],
        acc_hi: &mut [[u64; 8]; NTT_LEN],
    ) {
        debug_assert_eq!(band_row.len(), NTT_LEN);
        if supported() {
            // SAFETY: the host's IFMA pipeline is present; the row lengths
            // are pinned by the debug contract above.
            unsafe {
                mac_row_blocked_vec(
                    band_row.as_ptr(),
                    w_soa.as_ptr(),
                    acc_lo.as_mut_ptr(),
                    acc_hi.as_mut_ptr(),
                )
            };
        } else {
            let mask = (1_u128 << 52) - 1;
            for f in 0..NTT_LEN {
                for lane in 0..8 {
                    let product = u128::from(band_row[f]) * u128::from(w_soa[f][lane]);
                    acc_lo[f][lane] = acc_lo[f][lane].wrapping_add((product & mask) as u64);
                    acc_hi[f][lane] = acc_hi[f][lane].wrapping_add((product >> 52) as u64);
                }
            }
        }
    }

    /// The IFMA body of [`mac_row_blocked`].
    ///
    /// # Safety
    /// Requires the host's IFMA pipeline; the four pointers each address
    /// 128 coefficient rows.
    #[target_feature(enable = "avx512f,avx512ifma")]
    unsafe fn mac_row_blocked_vec(
        band: *const u64,
        w: *const [u64; 8],
        lo: *mut [u64; 8],
        hi: *mut [u64; 8],
    ) {
        for f in 0..NTT_LEN {
            let b = _mm512_set1_epi64(*band.add(f) as i64);
            let x = _mm512_loadu_si512((*w.add(f)).as_ptr().cast());
            let l = _mm512_loadu_si512((*lo.add(f)).as_ptr().cast());
            let h = _mm512_loadu_si512((*hi.add(f)).as_ptr().cast());
            _mm512_storeu_si512(
                (*lo.add(f)).as_mut_ptr().cast(),
                _mm512_madd52lo_epu64(l, b, x),
            );
            _mm512_storeu_si512(
                (*hi.add(f)).as_mut_ptr().cast(),
                _mm512_madd52hi_epu64(h, b, x),
            );
        }
    }

    /// The SoA MAC stream: per coefficient row `f`, the two SoA rows
    /// multiply lane-wise into the accumulator lane pairs — the B-pass's
    /// register-blocked form. The accumulator lanes hold per-position
    /// partial sums (the lane's positions across blocks); the caller
    /// collapses the lanes once at the pass's end. The accumulator rows
    /// stay in registers across the whole block stream — no per-block
    /// accumulator traffic.
    ///
    /// # Safety
    /// Requires the host's IFMA pipeline; the pointers each address
    /// `NTT_LEN` coefficient rows.
    #[target_feature(enable = "avx512f,avx512ifma")]
    unsafe fn mac_soa_stream_vec(
        b_soa: *const [[u64; 8]; NTT_LEN],
        d_soa: *const [[u64; 8]; NTT_LEN],
        blocks: usize,
        lo: *mut [u64; 8],
        hi: *mut [u64; 8],
    ) {
        for g in 0..NTT_LEN {
            let mut l = _mm512_loadu_si512(lo.add(g).cast());
            let mut h = _mm512_loadu_si512(hi.add(g).cast());
            for b in 0..blocks {
                let x = _mm512_loadu_si512((*b_soa.add(b))[g].as_ptr().cast());
                let y = _mm512_loadu_si512((*d_soa.add(b))[g].as_ptr().cast());
                l = _mm512_madd52lo_epu64(l, x, y);
                h = _mm512_madd52hi_epu64(h, x, y);
            }
            _mm512_storeu_si512(lo.add(g).cast(), l);
            _mm512_storeu_si512(hi.add(g).cast(), h);
        }
    }

    /// The public seam of the SoA MAC stream: `b_soa` and `d_soa` each
    /// address `blocks` consecutive SoA blocks (one per position block),
    /// the lane pairs accumulating the lane-wise products.
    pub fn mac_soa_stream(
        b_soa: &[[[u64; 8]; NTT_LEN]],
        d_soa: &[[[u64; 8]; NTT_LEN]],
        lo: &mut [[u64; 8]; NTT_LEN],
        hi: &mut [[u64; 8]; NTT_LEN],
    ) {
        let blocks = b_soa.len();
        debug_assert_eq!(d_soa.len(), blocks);
        if supported() {
            // SAFETY: the host's IFMA pipeline is present; the block counts
            // are pinned by the debug contract above.
            unsafe {
                mac_soa_stream_vec(
                    b_soa.as_ptr(),
                    d_soa.as_ptr(),
                    blocks,
                    lo.as_mut_ptr(),
                    hi.as_mut_ptr(),
                )
            };
        } else {
            let mask = (1_u128 << 52) - 1;
            for b in 0..blocks {
                for f in 0..NTT_LEN {
                    for lane in 0..8 {
                        let product =
                            u128::from(b_soa[b][f][lane]) * u128::from(d_soa[b][f][lane]);
                        lo[f][lane] = lo[f][lane].wrapping_add((product & mask) as u64);
                        hi[f][lane] = hi[f][lane].wrapping_add((product >> 52) as u64);
                    }
                }
            }
        }
    }

    /// The end-of-pass fold of eight `(lo, hi)` lane pairs into residues
    /// below `p` — the vector form of [`super::fold_pair`].
    ///
    /// `S ≡ hi·p52 + lo (mod p)`: the `hi` lane first reduces mod `p` (the
    /// deferred sums push it past the ISA's 52-bit operand field), the
    /// reduced product splits through the ISA's own fields
    /// (`X = ⌊hr·p52 / 2^52⌋`, `Y = (hr·p52) mod 2^52`), the `Y + lo` wrap
    /// (at most one) corrects under `2^64 ≡ p64`, and the tail reductions
    /// run the Crandall split with single conditional folds. The residue in
    /// `[0, p)` is unique, so the vector path agrees with the scalar
    /// reference exactly.
    ///
    /// # Safety
    /// Requires the host's IFMA pipeline.
    #[target_feature(enable = "avx512f,avx512ifma")]
    unsafe fn fold_pair_vec(
        lo: __m512i,
        hi: __m512i,
        p: __m512i,
        p52: __m512i,
        p64: __m512i,
        c: __m512i,
    ) -> __m512i {
        let zero = _mm512_setzero_si512();
        let mask50 = _mm512_set1_epi64(((1_u64 << 50) - 1) as i64);
        let pm1 = _mm512_sub_epi64(p, _mm512_set1_epi64(1));
        // First: `hi` reduced mod p — the deferred sums push the high lane
        // past the 52-bit operand field (`rows` terms of ~`2^50` each),
        // and the ISA's operands would silently truncate it. The Crandall
        // split at `2^50` — `(hi >> 50)·c + lo50`, one conditional fold —
        // lands below `p < 2^50`, an operand both fields hold exactly.
        // `S ≡ hi·2^52 + lo ≡ (hi mod p)·2^52 + lo (mod p)` keeps the
        // value.
        let hh = _mm512_srli_epi64(hi, 50);
        let hl = _mm512_and_si512(hi, mask50);
        let mut hr = _mm512_add_epi64(_mm512_madd52lo_epu64(zero, hh, c), hl);
        let ge0 = _mm512_cmpgt_epu64_mask(hr, pm1);
        hr = _mm512_mask_sub_epi64(hr, ge0, hr, p);
        // hr·p52 split at the ISA's own fields.
        let x = _mm512_madd52hi_epu64(zero, hr, p52);
        let y = _mm512_madd52lo_epu64(zero, hr, p52);
        // Z = Y + lo — at most one wrap, the carry correcting under
        // 2^64 ≡ p64 (mod p).
        let z = _mm512_add_epi64(y, lo);
        let carry = _mm512_cmplt_epu64_mask(z, y);
        // Z reduced mod p: the Crandall split at 2^50, one conditional fold
        // (the split's sum stays below `2^51`).
        let zh = _mm512_srli_epi64(z, 50);
        let zl = _mm512_and_si512(z, mask50);
        let mut r = _mm512_add_epi64(_mm512_madd52lo_epu64(zero, zh, c), zl);
        let ge = _mm512_cmpgt_epu64_mask(r, pm1);
        r = _mm512_mask_sub_epi64(r, ge, r, p);
        // The carry's `k·p64` and X's `X·p52` — both tiny, folded together.
        r = _mm512_mask_add_epi64(r, carry, r, p64);
        r = _mm512_add_epi64(r, _mm512_madd52lo_epu64(zero, x, p52));
        // One conditional fold below p.
        let ge2 = _mm512_cmpgt_epu64_mask(r, pm1);
        _mm512_mask_sub_epi64(r, ge2, r, p)
    }

    /// The public seam of the vector end-fold: eight lane pairs in, eight
    /// residues out.
    pub fn fold_pair8(
        prime: &super::PrimeTables,
        lo: &[u64; 8],
        hi: &[u64; 8],
    ) -> [u64; 8] {
        let mut out = [0_u64; 8];
        if !supported() {
            for lane in 0..8 {
                out[lane] = super::fold_pair(prime, lo[lane], hi[lane]);
            }
            return out;
        }
        // SAFETY: the host's IFMA pipeline is present.
        unsafe {
            let l = _mm512_loadu_si512(lo.as_ptr().cast());
            let h = _mm512_loadu_si512(hi.as_ptr().cast());
            let p = _mm512_set1_epi64(prime.p as i64);
            let p52 = _mm512_set1_epi64(prime.p52 as i64);
            let p64 = _mm512_set1_epi64(prime.p64 as i64);
            let c = _mm512_set1_epi64(((1_u64 << 50) - prime.p) as i64);
            let folded = fold_pair_vec(l, h, p, p52, p64, c);
            _mm512_storeu_si512(out.as_mut_ptr().cast(), folded);
        }
        out
    }

    /// The scalar fallback of the MAC — the ISA's lane semantics in
    /// `u128` arithmetic, so the two paths agree lane for lane.
    fn mac_row_scalar(band_row: &[u64], w_row: &[u64], acc_lo: &mut [u64], acc_hi: &mut [u64]) {
        let mask = (1_u128 << 52) - 1;
        for f in 0..NTT_LEN {
            let product = u128::from(band_row[f]) * u128::from(w_row[f]);
            acc_lo[f] = acc_lo[f].wrapping_add((product & mask) as u64);
            acc_hi[f] = acc_hi[f].wrapping_add((product >> 52) as u64);
        }
    }

    /// The vector reduction of eight `R_q` words below `p`: the
    /// Crandall split at the modulus's own boundary — `x ≡ (x >> 50)·c +
    /// (x mod 2^50)` with `c = 2^50 − p < 2^15` — one `vpmadd52` for the
    /// high-limb fold, one conditional subtraction. The value
    /// `(x >> 50)·c + lo50 < p + 2^29 < 2p`, so the single fold lands
    /// below `p` exactly. The scalar [`super::barrett_reduce`] is the
    /// differential reference; the residue in `[0, p)` is unique, so the
    /// two agree exactly.
    ///
    /// # Safety
    /// Requires the host's IFMA pipeline; inputs below `q = 2^64 − 59`.
    #[target_feature(enable = "avx512f,avx512ifma")]
    unsafe fn reduce_word_vec(x: __m512i, p: __m512i, c: __m512i) -> __m512i {
        let hi = _mm512_srli_epi64(x, 50);
        let lo = _mm512_and_si512(x, _mm512_set1_epi64(((1_u64 << 50) - 1) as i64));
        let folded = _mm512_add_epi64(_mm512_madd52lo_epu64(_mm512_setzero_si512(), hi, c), lo);
        let ge = _mm512_cmpgt_epu64_mask(folded, _mm512_sub_epi64(p, _mm512_set1_epi64(1)));
        _mm512_mask_sub_epi64(folded, ge, folded, p)
    }

    /// The vector reduction of a full row of `R_q` words into residues
    /// below `p`, in place over an 8-word block.
    pub fn reduce_words8(prime: &super::PrimeTables, words: &mut [u64; 8]) {
        if !supported() {
            for word in words.iter_mut() {
                *word = super::barrett_reduce(*word, prime);
            }
            return;
        }
        // SAFETY: the host's IFMA pipeline is present.
        unsafe { reduce_words8_vec(prime.p, words.as_mut_ptr()) };
    }

    /// The IFMA body of [`reduce_words8`] — the load, the Crandall split,
    /// the conditional fold, and the store under one feature-flagged frame.
    ///
    /// # Safety
    /// Requires the host's IFMA pipeline; `words` addresses 8 lanes.
    #[target_feature(enable = "avx512f,avx512ifma")]
    unsafe fn reduce_words8_vec(p: u64, words: *mut u64) {
        let x = _mm512_loadu_si512(words.cast());
        let pv = _mm512_set1_epi64(p as i64);
        let c = _mm512_set1_epi64(((1_u64 << 50) - p) as i64);
        _mm512_storeu_si512(words.cast(), reduce_word_vec(x, pv, c));
    }

    /// The 8×8 transpose of u64 lanes — the SoA/AoS seam's shuffle kernel:
    /// unpack pairs, block pairs, cross-family interleaves, twenty-four
    /// shuffles for a full 8-element coefficient group. Validated as an
    /// involution on the probed `vshufi64x2` selector semantics.
    ///
    /// # Safety
    /// Requires the host's AVX-512F pipeline.
    #[target_feature(enable = "avx512f")]
    unsafe fn transpose_8x8(r: &mut [__m512i; 8]) {
        let l0 = _mm512_unpacklo_epi64(r[0], r[1]);
        let h0 = _mm512_unpackhi_epi64(r[0], r[1]);
        let l1 = _mm512_unpacklo_epi64(r[2], r[3]);
        let h1 = _mm512_unpackhi_epi64(r[2], r[3]);
        let l2 = _mm512_unpacklo_epi64(r[4], r[5]);
        let h2 = _mm512_unpackhi_epi64(r[4], r[5]);
        let l3 = _mm512_unpacklo_epi64(r[6], r[7]);
        let h3 = _mm512_unpackhi_epi64(r[6], r[7]);
        let a = _mm512_shuffle_i64x2(l0, l1, 0x44);
        let b = _mm512_shuffle_i64x2(l2, l3, 0x44);
        let c = _mm512_shuffle_i64x2(l0, l1, 0xEE);
        let d = _mm512_shuffle_i64x2(l2, l3, 0xEE);
        let e = _mm512_shuffle_i64x2(h0, h1, 0x44);
        let f = _mm512_shuffle_i64x2(h2, h3, 0x44);
        let g = _mm512_shuffle_i64x2(h0, h1, 0xEE);
        let i = _mm512_shuffle_i64x2(h2, h3, 0xEE);
        r[0] = _mm512_shuffle_i64x2(a, b, 0x88);
        r[2] = _mm512_shuffle_i64x2(a, b, 0xDD);
        r[4] = _mm512_shuffle_i64x2(c, d, 0x88);
        r[6] = _mm512_shuffle_i64x2(c, d, 0xDD);
        r[1] = _mm512_shuffle_i64x2(e, f, 0x88);
        r[3] = _mm512_shuffle_i64x2(e, f, 0xDD);
        r[5] = _mm512_shuffle_i64x2(g, i, 0x88);
        r[7] = _mm512_shuffle_i64x2(g, i, 0xDD);
    }

    /// The transpose's public seam — the packing pass's reduce/transpose
    /// cut: eight element-major coefficient groups transpose into the
    /// coefficient-major SoA block (or back — the kernel is its own
    /// inverse), twenty-four shuffles instead of the scalar 64-word
    /// sweep.
    pub fn transpose_block8(rows: &mut [[u64; 8]; 8]) {
        if !supported() {
            // The scalar fallback — the transpose is mandatory, never a
            // no-op: identical semantics to the shuffle kernel.
            let mut transposed = [[0_u64; 8]; 8];
            for (e, row) in rows.iter().enumerate() {
                for (c, &word) in row.iter().enumerate() {
                    transposed[c][e] = word;
                }
            }
            *rows = transposed;
            return;
        }
        // SAFETY: the host's AVX-512F pipeline is present.
        unsafe { transpose_block8_vec(rows.as_mut_ptr()) };
    }

    /// The AVX-512F body of [`transpose_block8`] — the loads, the shuffle
    /// kernel, and the stores under one feature-flagged frame.
    ///
    /// # Safety
    /// Requires the host's AVX-512F pipeline; `rows` addresses the block.
    #[target_feature(enable = "avx512f")]
    unsafe fn transpose_block8_vec(rows: *mut [u64; 8]) {
        let mut block: [__m512i; 8] = core::array::from_fn(|e| _mm512_loadu_si512(
            (*rows.add(e)).as_ptr().cast(),
        ));
        transpose_8x8(&mut block);
        for (e, value) in block.iter().enumerate() {
            _mm512_storeu_si512((*rows.add(e)).as_mut_ptr().cast(), *value);
        }
    }

    /// The scalar Gentleman–Sande transform of one lane's row: the same
    /// lazy-difference schedule as the vector kernel — the difference path
    /// rides `u + 2p − v` unreduced into the Shoup multiply.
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
                    a[start + j] = s_sum;
                    let [w, wsh] = tw[j];
                    a[start + j + half] = super::shoup(w, wsh, diff, p);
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
                &prime.untwist_scaled,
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

    /// The scalar inverse transform of one lane's row: the same
    /// inv2-hoisted schedule as the vector kernel — one Shoup multiply per
    /// butterfly, the `2^{−7}` scaling folded into the scaled untwist —
    /// with both outputs' conditional folds kept (the CT pairing flips
    /// slot roles between stages).
    fn intt_ct_lane(a: &mut [u64], prime: &super::PrimeTables) {
        let p = prime.p;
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
                    a[start + j] = s_sum;
                    a[start + j + half] = s_diff;
                }
                start += block;
            }
        }
        for f in 0..NTT_LEN {
            let [w, wsh] = prime.untwist_scaled[f];
            let r = super::shoup(w, wsh, a[f], p);
            a[f] = if r >= p { r - p } else { r };
        }
    }
}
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

    /// The scalar fallback of [`Self::forward_soa8`] — the per-lane
    /// transform, identical semantics.
    #[cfg(not(target_arch = "x86_64"))]
    pub(crate) fn forward_soa8(&self, prime: usize, soa: &mut [[u64; 8]; NTT_LEN]) {
        let table = &self.tables[prime];
        for lane in 0..8 {
            let mut row = [0_u64; NTT_LEN];
            for (f, slot) in row.iter_mut().enumerate() {
                *slot = soa[f][lane];
            }
            for f in 0..NTT_LEN {
                let [w, wsh] = table.twist[f];
                row[f] = shoup(w, wsh, row[f], table.p);
            }
            ntt_gs(&mut row, table);
            for f in 0..NTT_LEN {
                soa[f][lane] = row[f];
            }
        }
    }

    /// The batched inverse transform of eight elements under prime `u`:
    /// bit-reversed spectra in, plain residues out, in place.
    #[cfg(target_arch = "x86_64")]
    pub(crate) fn inverse_soa8(&self, prime: usize, soa: &mut [[u64; 8]; NTT_LEN]) {
        vec::inverse_batch8(&self.tables[prime], soa);
    }

    /// The scalar fallback of [`Self::inverse_soa8`] — the per-lane
    /// transform, identical semantics.
    #[cfg(not(target_arch = "x86_64"))]
    pub(crate) fn inverse_soa8(&self, prime: usize, soa: &mut [[u64; 8]; NTT_LEN]) {
        let table = &self.tables[prime];
        for lane in 0..8 {
            let mut row = [0_u64; NTT_LEN];
            for (f, slot) in row.iter_mut().enumerate() {
                *slot = soa[f][lane];
            }
            intt_ct(&mut row, table);
            for f in 0..NTT_LEN {
                let [w, wsh] = table.untwist_scaled[f];
                let r = shoup(w, wsh, row[f], table.p);
                row[f] = if r >= table.p { r - table.p } else { r };
            }
            for f in 0..NTT_LEN {
                soa[f][lane] = row[f];
            }
        }
    }

    /// One term of the deferred MAC: the `(lo, hi)` lane pair of an
    /// accumulator row gains `band_row · w_row`, both below `2p < 2^52`.
    /// Exact over the integers for up to `2^12` terms per fold — the
    /// caller's per-pass term counts stay far below (rows, columns, and
    /// digit positions at the witnessing scales), and the discipline is
    /// the caller's to keep. The lane split is modulus-free: the residue
    /// enters only at [`Self::fold_pair_at`].
    #[cfg(target_arch = "x86_64")]
    pub(crate) fn mac_row_at(
        &self,
        band_row: &[u64],
        w_row: &[u64],
        acc_lo: &mut [u64],
        acc_hi: &mut [u64],
    ) {
        vec::mac_row(band_row, w_row, acc_lo, acc_hi);
    }

    /// The blocked MAC against a full SoA of witness spectra: the band row
    /// broadcasts per coefficient, the eight column-lanes accumulate the
    /// products — the register-blocked form of [`Self::mac_row_at`].
    #[cfg(target_arch = "x86_64")]
    pub(crate) fn mac_row_blocked_at(
        &self,
        band_row: &[u64],
        w_soa: &[[u64; 8]; NTT_LEN],
        acc_lo: &mut [[u64; 8]; NTT_LEN],
        acc_hi: &mut [[u64; 8]; NTT_LEN],
    ) {
        vec::mac_row_blocked(band_row, w_soa, acc_lo, acc_hi);
    }

    /// The vector end-fold of eight lane pairs into residues — the
    /// lane-parallel form of [`Self::fold_pair_at`], the scalar reference
    /// the vector path is differentially tested against.
    #[cfg(target_arch = "x86_64")]
    pub(crate) fn fold_pair8_at(&self, prime: usize, lo: &[u64; 8], hi: &[u64; 8]) -> [u64; 8] {
        vec::fold_pair8(&self.tables[prime], lo, hi)
    }

    /// The non-vector fallback of [`Self::fold_pair8_at`].
    #[cfg(not(target_arch = "x86_64"))]
    pub(crate) fn fold_pair8_at(&self, prime: usize, lo: &[u64; 8], hi: &[u64; 8]) -> [u64; 8] {
        let mut out = [0_u64; 8];
        for lane in 0..8 {
            out[lane] = self.fold_pair_at(lo[lane], hi[lane], prime);
        }
        out
    }

    #[cfg(target_arch = "x86_64")]
    pub(crate) fn mac_soa_stream_at(
        &self,
        b_soa: &[[[u64; 8]; NTT_LEN]],
        d_soa: &[[[u64; 8]; NTT_LEN]],
        lo: &mut [[u64; 8]; NTT_LEN],
        hi: &mut [[u64; 8]; NTT_LEN],
    ) {
        vec::mac_soa_stream(b_soa, d_soa, lo, hi);
    }

    /// The non-vector fallback of [`Self::mac_soa_stream_at`].
    #[cfg(not(target_arch = "x86_64"))]
    pub(crate) fn mac_soa_stream_at(
        &self,
        b_soa: &[[[u64; 8]; NTT_LEN]],
        d_soa: &[[[u64; 8]; NTT_LEN]],
        lo: &mut [[u64; 8]; NTT_LEN],
        hi: &mut [[u64; 8]; NTT_LEN],
    ) {
        let mask = (1_u128 << 52) - 1;
        for b in 0..b_soa.len() {
            for f in 0..NTT_LEN {
                for lane in 0..8 {
                    let product = u128::from(b_soa[b][f][lane]) * u128::from(d_soa[b][f][lane]);
                    lo[f][lane] = lo[f][lane].wrapping_add((product & mask) as u64);
                    hi[f][lane] = hi[f][lane].wrapping_add((product >> 52) as u64);
                }
            }
        }
    }

    /// The non-vector fallback of [`Self::mac_row_blocked_at`].
    #[cfg(not(target_arch = "x86_64"))]
    pub(crate) fn mac_row_blocked_at(
        &self,
        band_row: &[u64],
        w_soa: &[[u64; 8]; NTT_LEN],
        acc_lo: &mut [[u64; 8]; NTT_LEN],
        acc_hi: &mut [[u64; 8]; NTT_LEN],
    ) {
        let mask = (1_u128 << 52) - 1;
        for f in 0..NTT_LEN {
            for lane in 0..8 {
                let product = u128::from(band_row[f]) * u128::from(w_soa[f][lane]);
                acc_lo[f][lane] = acc_lo[f][lane].wrapping_add((product & mask) as u64);
                acc_hi[f][lane] = acc_hi[f][lane].wrapping_add((product >> 52) as u64);
            }
        }
    }

    /// The non-vector fallback of [`Self::mac_row_at`] — hosts without
    /// the IFMA pipeline keep the u128-free lane discipline bit for bit.
    #[cfg(not(target_arch = "x86_64"))]
    pub(crate) fn mac_row_at(
        &self,
        band_row: &[u64],
        w_row: &[u64],
        acc_lo: &mut [u64],
        acc_hi: &mut [u64],
    ) {
        let mask = (1_u128 << 52) - 1;
        for f in 0..NTT_LEN {
            let product = u128::from(band_row[f]) * u128::from(w_row[f]);
            acc_lo[f] = acc_lo[f].wrapping_add((product & mask) as u64);
            acc_hi[f] = acc_hi[f].wrapping_add((product >> 52) as u64);
        }
    }

    /// The end-of-pass fold of one `(lo, hi)` lane pair into a plain
    /// residue: `S = hi·2^52 + lo ≡ hi·p52 + lo (mod p)` — the paper's
    /// `2^52 ≡ 4c_r` — evaluated in `u128` (the value stays below
    /// `2^69`) and folded by the existing exact [`Self::fold_u128_at`].
    pub(crate) fn fold_pair_at(&self, lo: u64, hi: u64, prime: usize) -> u64 {
        let p52 = self.tables[prime].p52;
        let value = u128::from(hi) * u128::from(p52) + u128::from(lo);
        self.fold_u128_at(value, prime)
    }

    /// The vector reduction of an 8-word `R_q` group below the prime —
    /// the packing seam's element-major side.
    #[cfg(target_arch = "x86_64")]
    pub(crate) fn reduce_words8_at(&self, prime: usize, words: &mut [u64; 8]) {
        vec::reduce_words8(&self.tables[prime], words);
    }

    /// The non-vector fallback of [`Self::reduce_words8_at`].
    #[cfg(not(target_arch = "x86_64"))]
    pub(crate) fn reduce_words8_at(&self, prime: usize, words: &mut [u64; 8]) {
        for word in words.iter_mut() {
            *word = self.reduce_word(*word, prime);
        }
    }

    /// The 8×8 lane transpose of a coefficient group — the SoA/AoS seam.
    #[cfg(target_arch = "x86_64")]
    pub(crate) fn transpose_block8_at(&self, rows: &mut [[u64; 8]; 8]) {
        vec::transpose_block8(rows);
    }

    /// The non-vector fallback of [`Self::transpose_block8_at`] — the
    /// scalar 64-word sweep, identical semantics.
    #[cfg(not(target_arch = "x86_64"))]
    pub(crate) fn transpose_block8_at(&self, rows: &mut [[u64; 8]; 8]) {
        let mut transposed = [[0_u64; 8]; 8];
        for (e, row) in rows.iter().enumerate() {
            for (c, &word) in row.iter().enumerate() {
                transposed[c][e] = word;
            }
        }
        *rows = transposed;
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

    // keep: the deferred MAC's (lo, hi) lanes hold the exact integer sum
    #[test]
    fn mac_lane_pair_matches_u128_reference() {
        let plan = RnsPlan::with_count(2);
        let mut state = 0xDEAD_BEEF_u64 | 1;
        let mut sample = || {
            state = state
                .wrapping_mul(6_364_136_223_846_793_005)
                .wrapping_add(1_442_695_040_888_963_407);
            state
        };
        // Rows of spectrum-domain values in [0, 2p): the commit MAC's
        // operand regime.
        let p = plan.tables().first().expect("one prime").p;
        let terms = 2048_usize; // below the 2^12 exactness ceiling
        let band: Vec<[u64; NTT_LEN]> = (0..terms)
            .map(|_| {
                let mut row = [0_u64; NTT_LEN];
                for f in row.iter_mut() {
                    *f = sample() % (2 * p);
                }
                row
            })
            .collect();
        let w: Vec<[u64; NTT_LEN]> = (0..terms)
            .map(|_| {
                let mut row = [0_u64; NTT_LEN];
                for f in row.iter_mut() {
                    *f = sample() % (2 * p);
                }
                row
            })
            .collect();
        // The u128 reference: the exact integer sum, folded per prime.
        let mut reference = vec![0_u128; NTT_LEN];
        for i in 0..terms {
            for f in 0..NTT_LEN {
                reference[f] += u128::from(band[i][f]) * u128::from(w[i][f]);
            }
        }
        // The kernel: deferred (lo, hi) lanes, one fold at the pass's end.
        let mut lo = [0_u64; NTT_LEN];
        let mut hi = [0_u64; NTT_LEN];
        for i in 0..terms {
            super::vec::mac_row(&band[i], &w[i], &mut lo, &mut hi);
        }
        for u in 0..2 {
            for f in 0..NTT_LEN {
                let folded = plan.fold_pair_at(lo[f], hi[f], u);
                assert_eq!(folded, plan.fold_u128_at(reference[f], u), "lane {f} prime {u}");
            }
        }
    }

    // keep: the vector reduction matches the scalar Barrett residue
    #[test]
    fn reduce_words8_matches_barrett() {
        let plan = RnsPlan::with_count(2);
        let q = crate::RING_Q;
        let mut state = 0x51D3_u64 | 1;
        for u in 0..2 {
            let mut words = [0_u64; 8];
            for word in words.iter_mut() {
                state = state
                    .wrapping_mul(6_364_136_223_846_793_005)
                    .wrapping_add(1_442_695_040_888_963_407);
                *word = state % q;
            }
            let expected: Vec<u64> = words
                .iter()
                .map(|&word| plan.reduce_word(word, u))
                .collect();
            super::vec::reduce_words8(&plan.tables[u], &mut words);
            for (word, &expected) in words.iter().zip(expected.iter()) {
                assert_eq!(*word, expected);
                assert!(*word < plan.tables[u].p);
            }
        }
    }

    // keep: the vector end-fold matches the plan's own scalar fold — the
    // original u128 path — carry paths included
    #[test]
    fn fold_pair8_matches_scalar() {
        let plan = RnsPlan::with_count(3);
        let mut state = 0xFEED_FACE_u64 | 1;
        for u in 0..3 {
            let prime = &plan.tables[u];
            for _ in 0..64 {
                let mut lo = [0_u64; 8];
                let mut hi = [0_u64; 8];
                for lane in 0..8 {
                    state = state
                        .wrapping_mul(6_364_136_223_846_793_005)
                        .wrapping_add(1_442_695_040_888_963_407);
                    // lo spans the full lane width (the carry path lives
                    // near the top); hi spans the deferred sums' real range
                    // — past the 52-bit operand field, where the kernel
                    // must reduce it before it multiplies.
                    lo[lane] = state;
                    hi[lane] = (state >> 4) & ((1_u64 << 60) - 1);
                }
                let out = super::vec::fold_pair8(prime, &lo, &hi);
                for lane in 0..8 {
                    assert_eq!(
                        out[lane],
                        plan.fold_pair_at(lo[lane], hi[lane], u),
                        "prime {u} lane {lane}"
                    );
                }
            }
        }
    }

    // keep: the shuffle transpose matches the scalar transpose, and is its
    // own inverse
    #[test]
    fn transpose_block8_matches_scalar() {
        let mut state = 0xAB12_u64 | 1;
        let mut rows = [[0_u64; 8]; 8];
        for row in rows.iter_mut() {
            for word in row.iter_mut() {
                state = state
                    .wrapping_mul(6_364_136_223_846_793_005)
                    .wrapping_add(1_442_695_040_888_963_407);
                *word = state;
            }
        }
        let mut expected = [[0_u64; 8]; 8];
        for (e, row) in rows.iter().enumerate() {
            for (c, &word) in row.iter().enumerate() {
                expected[c][e] = word;
            }
        }
        let mut block = rows;
        super::vec::transpose_block8(&mut block);
        assert_eq!(block, expected);
        // The involution: back to the original.
        super::vec::transpose_block8(&mut block);
        assert_eq!(block, rows);
    }
}
