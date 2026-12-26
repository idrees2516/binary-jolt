//! The Fejér three-regime machinery: the shift-uniform small-ball lemma and
//! the regime classification the paper's exact-combinatorics culture rests
//! on, as the style guide for stating bounds so they can be mechanized.
//!
//! **Lemma 3.4 (Shift-uniform Fejér small-ball bound).** For `q ≥ 2`, `L ≥ 1`
//! and `c ≥ 0` with `2πLc/q ≤ π/2`, for any `v ∈ Z^M`, any shift `a ∈ Z`,
//! and independent `r ← Bin^M_1` (respectively Rademacher signs),
//!
//! ```text
//! P[ |⟨r, v⟩ + a mod q| ≤ c ] ≤ (1 / (L·cos²(πLc/q))) · (1 + (2/L)·Σ_{k=1}^{L−1} (L−k)·|Φ_v(k)|)
//! ```
//!
//! with `Φ^Bin_v(k) = Π_j |cos(πk v_j / q)|` for Bin1 and
//! `Φ^Rad_v(k) = Π_j |cos(2πk v_j / q)|` for Rademacher signs. The bound
//! eliminates the shift and every Gaussian approximation under it: the
//! proof's shape — Markov's inequality on the nonnegative Fejér kernel —
//! is the template.
//!
//! **The three regimes** of Theorem 3.5's proof split balanced witnesses
//! with `‖w‖₂ ≥ θ` by where their mass sits:
//!
//! - **Peaked** (`‖w‖∞ ≥ q/(2L)`): the dominant coordinate's mass excludes
//!   either the zero or the ±1 chunk of each row's three-point support, and
//!   Hoeffding bounds the rows that pass: `e^{−0.32n} ≤ ε`.
//! - **Spread** (`‖w‖₂ ≥ q/(6√n)` and `‖w‖∞ < q/(2L)`): every cosine factor
//!   stays below the exponential regime and each row's bound integrates to
//!   `< 0.47`; Hoeffding again finishes.
//! - **Short** (`‖w‖₂ < q/(6√n)`): the sub-Gaussian MGF rules out wraparound
//!   (`2ne^{−9n}`) and the lower tail bounds the rest (`2^{−0.202n}`).
//!
//! The exact constants of the companion theorems, stated for mechanization:
//! Theorem 3.5 (dense Bin1) at `ε ∈ (0, 1)` — `n = max(8, ⌈8·log₂(1/ε)⌉)`,
//! `α = √n/4`, `β = 2√n`, `b = 64√n`; Theorem 3.8 (KN(32, 32, M)) —
//! completeness `‖Jw‖₂ ≤ 11‖w‖₂`, modular soundness `‖Jw mod q‖₂ > √5·θ`
//! at `θ ≤ q/56 000`, each `2^-128`.

use num_bigint::BigUint;
use num_traits::{One, ToPrimitive, Zero};

/// The Rademacher (`±1`) coefficient family.
pub const RADEMACHER: Family = Family::Rademacher;
/// The Bernoulli (`0/1`) coefficient family: dense Bin1.
pub const BIN1: Family = Family::Bin1;

/// The coefficient family of the projection's random signs.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Family {
    /// `σ ∈ {−1, +1}^M`: `Φ^Rad_v(k) = Π_j |cos(2πk v_j / q)|`.
    Rademacher,
    /// `r ← Bin^M_1`: `Φ^Bin_v(k) = Π_j |cos(πk v_j / q)|`.
    Bin1,
}

impl Family {
    /// The characteristic function factor `|Φ_v(k)|` of `v` under the family.
    #[must_use]
    pub fn phi(&self, v: &[i64], k: u64, q: u64) -> f64 {
        let factor = |value: i64| -> f64 {
            let angle = match self {
                Self::Rademacher => 2.0 * std::f64::consts::PI * (k as f64) * (value as f64) / (q as f64),
                Self::Bin1 => std::f64::consts::PI * (k as f64) * (value as f64) / (q as f64),
            };
            angle.cos().abs()
        };
        v.iter().map(|&value| factor(value)).product::<f64>().max(0.0)
    }
}

/// The Fejér kernel `F_L(φ) = (1/L)·(sin(Lφ/2)/sin(φ/2))²`, `F_L(0) = L`.
#[must_use]
pub fn fejer_kernel(phi: f64, l: u64) -> f64 {
    let half = phi / 2.0;
    let denominator = half.sin();
    if denominator.abs() < 1e-12 {
        // The removable singularity: the kernel peaks at L.
        return l as f64;
    }
    let numerator = (l as f64 * half).sin();
    numerator * numerator / (l as f64 * denominator * denominator)
}

/// The Lemma 3.4 bound evaluated numerically for `(v, q, L, c, family)`.
///
/// The evaluation is numerical — the cosines are transcendental — but the
/// *statement* the bound feeds is exact; the regime classification and the
/// theorem constants below are the mechanizable part.
#[must_use]
pub fn lemma34_bound(v: &[i64], q: u64, l: u64, c: u64, family: Family) -> f64 {
    let pi = std::f64::consts::PI;
    let cos_squared = (pi * l as f64 * c as f64 / q as f64).cos().powi(2);
    if cos_squared <= 0.0 {
        return f64::INFINITY;
    }
    let mut sum = 0.0;
    for k in 1..l {
        let weight = (l - k) as f64 / l as f64 * 2.0;
        sum += weight * family.phi(v, k, q);
    }
    (1.0 + sum) / (l as f64 * cos_squared)
}

/// The regime a balanced witness sits in, with the paper's cutoffs.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Regime {
    /// `‖w‖∞ ≥ q/(2L)`: the dominant-coordinate regime — the bucket
    /// pigeonhole and the three-point exclusion bound it.
    Peaked,
    /// `‖w‖₂ ≥ q/(6√n)` with the peak cutoff refused: every cosine factor
    /// in the exponential regime, each row `< 0.47`, Hoeffding finishes.
    Spread,
    /// `‖w‖₂ < q/(6√n)`: the sub-Gaussian MGF rules out wraparound and the
    /// lower tail bounds the rest.
    Short,
}

impl Regime {
    /// Classifies `w` into its regime at the paper's cutoffs `(q, L, n)`.
    #[must_use]
    pub fn classify(w: &[i64], q: u64, l: u64, n: u64) -> Self {
        let infinity_norm = w.iter().map(|&value| value.unsigned_abs()).max().unwrap_or(0);
        let peaked_cutoff = q / (2 * l);
        if infinity_norm >= peaked_cutoff {
            return Self::Peaked;
        }
        // The short cutoff compares the squared norm against the squared
        // threshold: ‖w‖₂ < q/(6√n) ⟺ ‖w‖₂² < q²/(36n).
        let two_norm = squared_norm(w);
        let short_cutoff = {
            let threshold = q / (6 * (n as f64).sqrt() as u64).max(1);
            threshold.saturating_mul(threshold)
        };
        if two_norm < short_cutoff {
            Self::Short
        } else {
            Self::Spread
        }
    }

    /// The regime's tail bound at `n` rows and target `ε`: each regime's
    /// closing inequality, stated with its explicit constant.
    #[must_use]
    pub fn tail_bound(&self, n: u64) -> TailBound {
        match self {
            Self::Peaked | Self::Spread => {
                // Hoeffding at e^{-0.32 n}: P[≥0.9n rows pass] ≤ e^{-0.32n}.
                TailBound::Hoeffding { rows: n }
            }
            Self::Short => TailBound::SubGaussian {
                wrap: 2 * n,
                lower: n,
            },
        }
    }
}

/// The closing tail bound of a regime, with explicit constants.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TailBound {
    /// `e^{−0.32·rows}` — the Hoeffding close of the peaked and spread
    /// regimes.
    Hoeffding {
        /// The rows the bound closes over.
        rows: u64,
    },
    /// `2·rows·e^{−9·rows} + 2^{−0.202·rows}` — the short regime's
    /// wraparound union the lower tail.
    SubGaussian {
        /// The wraparound term's row count.
        wrap: u64,
        /// The lower tail's row count.
        lower: u64,
    },
}

impl TailBound {
    /// The bound evaluated exactly as a dyadic rational's bit length: the
    /// least `g` with `bound ≤ 2^{−g}`, the ledger's own currency.
    #[must_use]
    pub fn bits(&self) -> u32 {
        match *self {
            Self::Hoeffding { rows } => {
                // e^{−0.32n} ≤ 2^{−0.32n·log2 e}: the exponent in bits,
                // floor for the bit length.
                let exponent = 0.32 * rows as f64 * std::f64::consts::LOG2_E;
                exponent.floor() as u32
            }
            Self::SubGaussian { wrap, lower } => {
                let wrap_exponent = 9.0 * wrap as f64 * std::f64::consts::LOG2_E
                    - (wrap as f64).log2()
                    - 1.0;
                let lower_exponent = 0.202 * lower as f64;
                wrap_exponent.min(lower_exponent).floor() as u32
            }
        }
    }
}

/// The squared Euclidean norm of `w`, in `u64` with saturation below the
/// wrap; the classification cutoffs only need its magnitude class.
fn squared_norm(w: &[i64]) -> u64 {
    w.iter()
        .map(|&value| u64::from(value.unsigned_abs()).saturating_mul(u64::from(value.unsigned_abs())))
        .fold(0_u64, |total, square| total.saturating_add(square))
}

/// Theorem 3.5's parameter calculator for dense Bin1 at target `ε`: the
/// exact constants `n = max(8, ⌈8·log₂(1/ε)⌉)`, `α = √n/4`, `β = 2√n`,
/// `b = 64√n`, stated for mechanization.
#[must_use]
pub fn dense_bin1_parameters(epsilon: f64) -> DenseBin1Parameters {
    let n = (8.0 * (1.0 / epsilon).log2().ceil()).max(8.0);
    let sqrt_n = n.sqrt();
    DenseBin1Parameters {
        rows: n as u64,
        alpha: sqrt_n / 4.0,
        beta: 2.0 * sqrt_n,
        b: (64.0 * sqrt_n) as u64,
    }
}

/// The exact constants of Theorem 3.5.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct DenseBin1Parameters {
    /// The row count `n = max(8, ⌈8·log₂(1/ε)⌉)`.
    pub rows: u64,
    /// The lower norm factor `α = √n/4`.
    pub alpha: f64,
    /// The upper norm factor `β = 2√n`.
    pub beta: f64,
    /// The modulus headroom `b = 64√n`: `θ ≤ q/b`.
    pub b: u64,
}

/// The exact `2^-128` accounting of one theorem instance, in the ledger's
/// dyadic currency: the numerator over `2^exponent`, stated as exact
/// integers for the Lean lemma the Qed program mechanizes.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExactDyadic {
    /// The numerator, in lowest terms.
    pub numerator: BigUint,
    /// The exponent: the value is `numerator / 2^exponent`.
    pub exponent: u64,
    /// The phase's name, for the ledger row.
    pub phase: &'static str,
}

impl ExactDyadic {
    /// The dyadic `numerator / 2^exponent`.
    #[must_use]
    pub fn new(numerator: BigUint, exponent: u64) -> Self {
        Self {
            numerator,
            exponent,
            phase: "",
        }
    }

    /// Names the phase, for the ledger row.
    #[must_use]
    pub const fn named(mut self, phase: &'static str) -> Self {
        self.phase = phase;
        self
    }

    /// Whether the dyadic sits at or below `2^-128`: the exact check the
    /// certificate replaces replay with.
    #[must_use]
    pub fn within_target(&self) -> bool {
        if self.numerator.is_zero() {
            return true;
        }
        if self.exponent < 128 {
            return false;
        }
        self.numerator <= BigUint::one() << (self.exponent - 128)
    }

    /// The value in `f64`, for the reports.
    #[must_use]
    pub fn to_f64(&self) -> f64 {
        let numerator = self
            .numerator
            .to_f64()
            .unwrap_or_else(|| f64::INFINITY);
        numerator / (self.exponent as f64).exp2()
    }
}

#[cfg(test)]
mod tests {
    use super::{
        dense_bin1_parameters, lemma34_bound, ExactDyadic, Family, Regime, TailBound,
    };
    use num_bigint::BigUint;
    use num_traits::{One, Zero};

    // keep: (a) the Fejér kernel is the nonnegative lens: `F_L(0) = L`
    #[test]
    fn fejer_kernel_peaks_at_zero() {
        assert_eq!(super::fejer_kernel(0.0, 16), 16.0, "the removable singularity peaks at L");
        // Nonnegativity: sampled angles stay above zero.
        for step in 1..16 {
            let phi = std::f64::consts::PI * step as f64 / 32.0;
            assert!(super::fejer_kernel(phi, 16) > 0.0);
        }
        // The kernel's value at the first zero of sin(Lφ/2): φ = 2π/L.
        let phi = 2.0 * std::f64::consts::PI / 16.0;
        assert!(super::fejer_kernel(phi, 16) < 1e-9);
    }

    // keep: (b) Lemma 3.4's bound is small on spread witnesses
    #[test]
    fn lemma34_bound_is_small_on_spread_witnesses() {
        // The spread bound's decay rides on ‖w‖₂ ≥ q/(6√n) at the
        // theorem's own L = ⌈16√n⌉: q = 4096, L = 256, n = 256.
        let q: u64 = 4_096;
        let v: Vec<i64> = (0..128).map(|index| 5 - (index % 5) as i64).collect();
        let bound = lemma34_bound(&v, q, 256, q / 4096, Family::Bin1);
        assert!(bound < 0.6, "the spread bound sits under the 0.47 class: {bound}");
    }

    // keep: (c) the regime classification follows the paper's cutoffs
    #[test]
    fn regimes_follow_the_cutoffs() {
        // The cutoffs bite at a modulus on the witnesses' scale: q = 4096,
        // L = 64, n = 256 — q/(2L) = 32, q/(6√n) ≈ 42.7.
        let q: u64 = 4_096;
        let n = 256_u64;
        let l = 64_u64;
        // Peaked: one dominant coordinate above q/(2L) = 32.
        let peaked = vec![64_i64, 1, 1, 1, 1];
        assert_eq!(Regime::classify(&peaked, q, l, n), Regime::Peaked);
        // Short: total norm below q/(6√n): ‖w‖₂ = 2.
        let short = vec![1_i64, 1, 1, 1];
        assert_eq!(Regime::classify(&short, q, l, n), Regime::Short);
        // Spread: ‖w‖₂² = 128·avg(v²) ≥ q²/(36n) with max under q/(2L):
        // values in 4..=8, max 8 < 32.
        let spread: Vec<i64> = (0..128).map(|index| 4 + (index % 5) as i64).collect();
        assert!(
            spread.iter().all(|&value| value.unsigned_abs() < 32),
            "the spread witness stays under the peaked cutoff"
        );
        assert_eq!(Regime::classify(&spread, q, l, n), Regime::Spread);
    }

    // keep: (d) the tail bounds' bit lengths clear 128 bits at the lane's rows
    #[test]
    fn tail_bounds_clear_128_bits() {
        let hoeffding = TailBound::Hoeffding { rows: 1024 };
        assert!(hoeffding.bits() >= 128, "{}", hoeffding.bits());
        let sub_gaussian = TailBound::SubGaussian {
            wrap: 1024,
            lower: 1024,
        };
        assert!(sub_gaussian.bits() >= 128);
    }

    // keep: (e) Theorem 3.5's parameters are the paper's exact constants
    #[test]
    fn dense_bin1_parameters_are_exact() {
        let parameters = dense_bin1_parameters(2_f64.powi(-128));
        // n = max(8, ceil(8·log2(1/eps))) = 8·128 = 1024 at the 2^-128 target.
        assert_eq!(parameters.rows, 1024);
        assert!((parameters.alpha - 8.0).abs() < 1e-9, "alpha = sqrt(1024)/4");
        assert!((parameters.beta - 64.0).abs() < 1e-9, "beta = 2·sqrt(1024)");
        assert_eq!(parameters.b, 2048, "b = 64·sqrt(1024)");
    }

    // keep: (f) the exact dyadic accounting is the ledger's currency
    #[test]
    fn exact_dyadic_targets_128_bits() {
        // A phase error of 3/2^130 sits within the target.
        let within = ExactDyadic::new(BigUint::from(3_u32), 130).named("phase");
        assert!(within.within_target());
        // A phase error of 3/2^127 does not.
        let outside = ExactDyadic::new(BigUint::from(3_u32), 127);
        assert!(!outside.within_target());
        // The 2^-128 target itself.
        assert!(ExactDyadic::new(BigUint::one(), 128).within_target());
        assert!(!ExactDyadic::new(BigUint::from(3_u32), 128).within_target());
        // Zero error is always within.
        assert!(ExactDyadic::new(BigUint::zero(), 0).within_target());
        assert_eq!(within.phase, "phase");
    }
}
