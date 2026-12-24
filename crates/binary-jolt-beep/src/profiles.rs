//! The parameterized query-and-folding profiles of the BEEP v2 IOR.
//!
//! This module ports the numerics of the BEEP paper's Section "Example
//! instantiations" (and of its `paper/scripts/fold_numbers.py`, every
//! number a formula of the paper): the error accounting of
//! [`crate::deep2`]'s IOR — the "DEEP Revisited" order in which `m` DEEP
//! sample points are drawn once per stage and serve every fold of the
//! stage, the prover sending `m` values after the samples and `m` values
//! in each fold round, `m (log k + 1)` in total for an arity-`k` stage.
//!
//! # The regimes
//!
//! The profiles are parameterized by the decoding regime, and the regimes
//! are the two lanes the crate keeps side by side:
//!
//! * [`Regime::UniqueStrict`] — the strict unique-decoding-radius
//!   Ligerito profile: proximity strictly below the unique radius
//!   `Delta/2`, list size one, no MCA error, `M = |F|`. The conservative
//!   lane: nothing about the code beyond its minimum distance is used.
//! * [`Regime::Johnson`] — any linear code at the Johnson bound: the list
//!   size is the Johnson bound `floor(1 / (2 eta sqrt(1 - Delta)))` and
//!   `M = |F|`. The BEEP-Ligerito reference run's regime.
//! * [`Regime::JohnsonMca`] — Reed-Solomon at the Johnson bound with the
//!   MCA error of Dao-Kominers-Thaler (ePrint 2026/2056, Theorem 4.4):
//!   `M = eps_MCA |F|` is the exceptional-challenge count, and the fold
//!   squeeze carries `2 L`.
//! * [`Regime::CapacityList`] — beyond the Johnson bound: a hypothetical
//!   `(delta, 2^log_list)`-list decodable code at distance `eta` from
//!   capacity, no MCA error. The regime of the paper's second table, with
//!   exponential list sizes (`2^1000` in the reference).
//!
//! # The accounting
//!
//! With a field of `2^128` elements, a code of dimension `ell` and rate
//! `2^-k` (block length `n`), the multilinear zero evader has error
//! `(v/|F|)^m` on messages of `2^v` entries, and the paper's Theorem (with
//! the thresholds `p_j = 1/|F|`) gives, for a stage that folds `2^r` rows
//! in `r` rounds with `m` pinned points and threshold `t`:
//!
//! * the binding (the pin of Round 1): `L^2 ((r + d)/|F|)^m / 2`;
//! * the sampling error of fold `j`: `(M L)^3 ((r - j + d)/|F|)^m /
//!   (t (t - 1) (t - N))`, with `N = delta n + 1`, times `|F|^(j - 1)`
//!   under the `p_j = 1/|F|` thresholds — and `M` the field without an
//!   MCA error, `width` times the count with one (a fold of two words of
//!   the `width`-interleaving, by a union bound over the rows);
//! * a fold round: `(t - 1)/|F|`, and `(t - 1 + 2 L)/|F|` with an MCA
//!   error — the table takes `t` so that this is exactly `2^g / |F|` for
//!   the least `g` with `2^g >= N + extra`;
//! * the claim batching of a stage boundary: `1/|F|`;
//! * the query round of the codeswitch: `(1 - delta)^Q`.
//!
//! The stage plan the IOR runs is chosen by [`best_split`]: the least
//! evaluations the prover sends over every split of the folds into
//! consecutive stages, exactly the paper's paragraph "Which configuration
//! to use" — each additional fold of a stage costs about one more point,
//! so the best arity is about `2^sqrt(m - 1)`.
//!
//! # Security
//!
//! Every profile carries its [`SecurityBasis`] — the annotation the lane's
//! artifacts quote: which radius the proximity is taken at, whether an
//! MCA error is used, and whether the list size is a bound or an
//! assumption ([`Regime::CapacityList`] is the paper's hypothetical code:
//! no such code is known to exist). The error terms are `f64` bits of
//! `log2` of the reference's exact rational formulas; the integer
//! quantities — the agreement, the list size, the pretender bound, the
//! DKT count and the threshold — stay exact.

use crate::budget::LOG_FIELD;

/// The cap of the sample-point search, the reference's `MAX_POINTS`.
pub const MAX_POINTS: usize = 64;

/// An exact rational slack `eta`, parsed from a decimal string such as
/// `"0.05"`: the distance of the proximity parameter to the radius of
/// the regime's analysis.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Eta {
    /// The numerator.
    num: u64,
    /// The denominator.
    den: u64,
}

impl Eta {
    /// The slack of a decimal string of up to nine fractional digits,
    /// or of a plain integer below one.
    ///
    /// # Errors
    /// Returns [`String`] when the string is not a decimal in `(0, 1)`.
    pub fn new(decimal: &str) -> Result<Self, String> {
        let trimmed = decimal.trim();
        let bad = || format!("slack {decimal:?} is not a decimal in (0, 1)");
        let (num, den) = match trimmed.split_once('.') {
            None => (trimmed.parse::<u64>().map_err(|_| bad())?, 1u64),
            Some((whole, frac)) => {
                if whole != "0"
                    || frac.is_empty()
                    || frac.len() > 9
                    || !frac.chars().all(|c| c.is_ascii_digit())
                {
                    return Err(bad());
                }
                (
                    frac.parse::<u64>().map_err(|_| bad())?,
                    10u64.pow(frac.len() as u32),
                )
            }
        };
        Self::from_parts(num, den).map_err(|_| bad())
    }

    fn from_parts(num: u64, den: u64) -> Result<Self, String> {
        if num == 0 || num >= den || den == 0 {
            return Err(String::new());
        }
        let gcd = gcd(num, den);
        Ok(Self {
            num: num / gcd,
            den: den / gcd,
        })
    }

    /// The slack as an `f64`, for the reports.
    #[must_use]
    pub fn as_f64(&self) -> f64 {
        self.num as f64 / self.den as f64
    }
}

fn gcd(mut a: u64, mut b: u64) -> u64 {
    while b != 0 {
        let t = b;
        b = a % b;
        a = t;
    }
    a
}

/// The integer square root of a `u128`.
fn isqrt128(x: u128) -> u128 {
    if x < 2 {
        return x;
    }
    let mut lo = 0u128;
    let mut hi = x;
    while lo + 1 < hi {
        let mid = lo + (hi - lo) / 2;
        if mid * mid <= x {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    lo
}

/// The ceiling of a non-negative rational `num / den`.
fn ceil_ratio(num: u128, den: u128) -> u128 {
    num.div_ceil(den)
}

/// The zero-evader chain of the DEEP samples, the paper's two examples:
/// the multilinear chain of the folding tables, and the univariate chain
/// of Reed-Solomon messages.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum EvaderChain {
    /// The multilinear chain: on messages of `2^v` entries, one point
    /// has error `v/|F|` — the Schwartz-Zippel bound of the multilinear
    /// extension.
    Multilinear,
    /// The univariate chain: one point has error `(2^v - 1)/|F|` — the
    /// root count of the polynomial whose coefficients are the message.
    Univariate,
}

impl EvaderChain {
    /// `log2` of the per-point degree on messages of `2^vars` entries:
    /// `log2(vars)` for the multilinear chain — the degree is the number
    /// of variables — and `log2(2^vars - 1)` for the univariate one.
    #[must_use]
    pub fn log_degree(&self, vars: usize) -> f64 {
        match self {
            Self::Multilinear => (vars as f64).log2(),
            Self::Univariate => (((1u128 << vars) - 1) as f64).log2(),
        }
    }

    /// The chain's name, for the security-basis annotation.
    #[must_use]
    pub fn name(&self) -> &'static str {
        match self {
            Self::Multilinear => "multilinear",
            Self::Univariate => "univariate",
        }
    }
}

/// The security basis of a profile: the annotation every artifact of the
/// lane carries.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SecurityBasis {
    /// Proximity strictly below the unique-decoding radius: list size
    /// one, no list decoding, no MCA error, `M = |F|`.
    UniqueDecodingRadius,
    /// Johnson-radius list decoding of an arbitrary linear code: the list
    /// size is the Johnson bound, no MCA error, `M = |F|`.
    JohnsonListDecoding,
    /// Johnson radius of Reed-Solomon with the MCA error of
    /// Dao-Kominers-Thaler: `M = eps_MCA |F|` is the exceptional-challenge
    /// count, and the fold squeeze carries `2 L`.
    JohnsonMca,
    /// Beyond the Johnson bound: an exponential list size that is an
    /// assumption of the instantiation, not a bound — the paper's
    /// hypothetical code, whose existence is open.
    BeyondJohnsonList,
}

impl SecurityBasis {
    /// The basis's one-line annotation.
    #[must_use]
    pub fn describe(&self) -> &'static str {
        match self {
            Self::UniqueDecodingRadius => {
                "unique-decoding radius: proximity below Delta/2, list size one, no MCA"
            }
            Self::JohnsonListDecoding => {
                "Johnson-radius list decoding of any linear code, M = |F|, no MCA"
            }
            Self::JohnsonMca => {
                "Johnson radius of Reed-Solomon with the DKT26 MCA count, fold carries 2L"
            }
            Self::BeyondJohnsonList => {
                "beyond-Johnson exponential list size, an assumption of the hypothetical code"
            }
        }
    }
}

/// The decoding regime of a profile: the proximity, the list size and the
/// `M` of the DEEP error.
#[derive(Clone, Debug)]
pub enum Regime {
    /// The strict unique-decoding-radius Ligerito profile: agreement
    /// `ceil(((1 + rho)/2 + eta) n)`, list size one, no MCA error.
    UniqueStrict {
        /// The slack below the unique radius `Delta/2`.
        eta: Eta,
    },
    /// Any linear code at the Johnson bound: agreement
    /// `ceil((sqrt(1 - Delta) + eta) n)`, list size
    /// `floor(1 / (2 eta sqrt(1 - Delta)))`, `M = |F|`.
    Johnson {
        /// The slack to the Johnson radius.
        eta: Eta,
    },
    /// Reed-Solomon at the Johnson bound with the DKT26 MCA count: the
    /// agreement and list size of [`Regime::Johnson`], `M` the count.
    JohnsonMca {
        /// The slack to the Johnson radius.
        eta: Eta,
    },
    /// Beyond the Johnson bound: a hypothetical `(delta, 2^log_list)`-list
    /// decodable code at distance `eta` from capacity — agreement
    /// `ceil((rho + eta) n)`, no MCA error.
    CapacityList {
        /// The slack to capacity.
        eta: Eta,
        /// `log2` of the assumed list size.
        log_list: u32,
    },
}

impl Regime {
    /// The regime's slack.
    #[must_use]
    pub fn eta(&self) -> Eta {
        match *self {
            Self::UniqueStrict { eta }
            | Self::Johnson { eta }
            | Self::JohnsonMca { eta }
            | Self::CapacityList { eta, .. } => eta,
        }
    }

    /// The regime's name, for the reports.
    #[must_use]
    pub fn name(&self) -> &'static str {
        match self {
            Self::UniqueStrict { .. } => "ligerito-strict",
            Self::Johnson { .. } => "whir-johnson",
            Self::JohnsonMca { .. } => "whir-johnson-mca",
            Self::CapacityList { .. } => "whir-capacity",
        }
    }

    /// The setting of the regime at a code of dimension `2^log_ell` words
    /// and rate `2^-log_inv_rate`: the agreement, the list size, the
    /// pretender bound `N`, and the `M` of the DEEP error.
    ///
    /// # Errors
    /// Returns [`String`] when the proximity is outside the regime's
    /// range (`delta n` not in `[1, n - ell]`), or when the DKT lane's
    /// count does not exist for the agreement.
    pub fn setting(&self, log_ell: usize, log_inv_rate: usize) -> Result<Setting, String> {
        if log_ell < 1 {
            return Err("the Johnson lanes need a dimension of at least two words".to_string());
        }
        let ell = 1usize << log_ell;
        let n = ell << log_inv_rate;
        let (agreement, list, log_list, log_m, mca, basis) = match self {
            Self::UniqueStrict { eta } => {
                // a >= ((1 + rho)/2 + eta) n, exactly:
                // a (2^(k+1) den) >= n ((2^k + 1) den + num 2^(k+1)).
                let num = u128::from(eta.num);
                let den = u128::from(eta.den);
                let power = 1u128 << (log_inv_rate + 1);
                let target = (power / 2 + 1) * den + num * power;
                let a = ceil_ratio(u128::from(n as u64) * target, power * den) as usize;
                (
                    a,
                    Some(1usize),
                    0.0,
                    LOG_FIELD,
                    false,
                    SecurityBasis::UniqueDecodingRadius,
                )
            }
            Self::Johnson { eta } | Self::JohnsonMca { eta } => {
                let a = johnson_agreement(n, log_inv_rate, *eta);
                let list = johnson_list(n, ell, *eta);
                let log_l = (list as f64).log2();
                if let Self::JohnsonMca { .. } = self {
                    let count = dkt_count(n, ell, a).ok_or_else(|| {
                        format!("no DKT26 count at n = {n}, dimension {ell}, agreement {a}")
                    })?;
                    (
                        a,
                        Some(list),
                        log_l,
                        (count as f64).log2(),
                        true,
                        SecurityBasis::JohnsonMca,
                    )
                } else {
                    (
                        a,
                        Some(list),
                        log_l,
                        LOG_FIELD,
                        false,
                        SecurityBasis::JohnsonListDecoding,
                    )
                }
            }
            Self::CapacityList { eta, log_list } => (
                capacity_agreement(n, ell, *eta),
                None,
                f64::from(*log_list),
                LOG_FIELD,
                false,
                SecurityBasis::BeyondJohnsonList,
            ),
        };
        let delta_n = n - agreement;
        if delta_n < 1 || delta_n > n - ell {
            let ceiling = n - ell;
            return Err(format!(
                "delta n = {delta_n} outside [1, {ceiling}] at agreement {agreement}"
            ));
        }
        let fold_extra = if mca { 2 * list.unwrap_or(0) } else { 0 };
        Ok(Setting {
            log_words: log_ell + log_inv_rate,
            log_ell,
            agreement,
            exact_list: list,
            log_list,
            pretenders: delta_n + 1,
            log_m,
            mca,
            fold_extra,
            basis,
            eta: self.eta().as_f64(),
        })
    }
}

/// The agreement `ceil((sqrt(rho) + eta) n)` of the Johnson regime,
/// exactly: the least `a` with `a >= eta n` and
/// `(a - eta n)^2 >= rho n^2`.
fn johnson_agreement(n: usize, log_inv_rate: usize, eta: Eta) -> usize {
    let approx = (2.0f64.powf(-(log_inv_rate as f64) / 2.0) + eta.as_f64()) * n as f64;
    let mut a = approx.ceil() as usize;
    let ok = |a: usize| -> bool {
        let slack = a as i128 * eta.den as i128 - i128::from(eta.num) * n as i128;
        slack >= 0
            && u128::try_from(slack).unwrap_or(0).pow(2) * (1u128 << log_inv_rate)
                >= u128::from(n as u64).pow(2) * u128::from(eta.den).pow(2)
    };
    while a > 1 && ok(a - 1) {
        a -= 1;
    }
    while !ok(a) {
        a += 1;
    }
    a
}

/// The Johnson list size `floor(1 / (2 eta sqrt(1 - Delta)))`, exactly:
/// the largest `L` with `(2 eta L)^2 (ell - 1) <= n`.
fn johnson_list(n: usize, ell: usize, eta: Eta) -> usize {
    let approx = 1.0 / (2.0 * eta.as_f64() * ((ell - 1) as f64 / n as f64).sqrt());
    let mut list = approx as usize;
    let ok = |l: usize| -> bool {
        let scaled = u128::from(2 * l as u64) * u128::from(eta.num);
        scaled * scaled * u128::from(ell as u64 - 1)
            <= u128::from(n as u64) * u128::from(eta.den).pow(2)
    };
    while list > 1 && !ok(list) {
        list -= 1;
    }
    while ok(list + 1) {
        list += 1;
    }
    list.max(1)
}

/// The agreement `ceil((rho + eta) n)` of the capacity regime: `rho n` is
/// the integer `ell`, so the least `a` with `a >= ell + eta n`.
fn capacity_agreement(n: usize, ell: usize, eta: Eta) -> usize {
    let slack = ceil_ratio(
        u128::from(n as u64) * u128::from(eta.num),
        u128::from(eta.den),
    );
    (ell as u128 + slack) as usize
}

/// The count of exceptional challenges of Dao-Kominers-Thaler (ePrint
/// 2026/2056, Theorem 4.4) in integers: `D = ell - 1`, `m` the least
/// integer at least `3` with `4 m^2 a^2 >= (2m+1)^2 D n`, `B_jet` the
/// largest integer with `4 D B_jet^2 < (2m+1)^2 n`, `B_Z` the largest one
/// with `12 D B_Z < (2m+1)^2 n`, and
/// `(2 B_jet - 1) B_Z + ceil((n - D)(B_jet + B_Z Psi)/(a - D)) +
/// (n - D - 1) B_jet`, with `Psi = 1 + (2D - 1)(2 B_jet - 1) +
/// 2 (B_jet - 2D - 1)_+`.
///
/// The count is the `eps_MCA |F|` of the DEEP error's `M`. `None` when
/// the theorem does not apply: the agreement must be above the Johnson
/// radius of the code.
#[must_use]
pub fn dkt_count(n: usize, dim: usize, agreement: usize) -> Option<u128> {
    let d = u128::from(dim as u64 - 1);
    let a = u128::from(agreement as u64);
    let words = u128::from(n as u64);
    if !(1 <= d && d <= words - 2 && a <= words && a * a > words * d) {
        return None;
    }
    let mut m = 3u128;
    while 4 * m * m * a * a < (2 * m + 1) * (2 * m + 1) * d * words {
        m += 1;
    }
    let t2n = (2 * m + 1) * (2 * m + 1) * words;
    let b_jet = isqrt128((t2n - 1) / (4 * d));
    let b_z = (t2n - 1) / (12 * d);
    let psi = 1 + (2 * d - 1) * (2 * b_jet - 1) + 2 * b_jet.saturating_sub(2 * d + 1);
    let off = ceil_ratio((words - d) * (b_jet + b_z * psi), a - d);
    Some((2 * b_jet - 1) * b_z + off + (words - d - 1) * b_jet)
}

/// One regime's derived quantities, the input of every error term.
#[derive(Clone, Debug)]
pub struct Setting {
    /// `log2 n`, the block length in words.
    pub log_words: usize,
    /// `log2 ell`, the dimension in words.
    pub log_ell: usize,
    /// The agreement threshold `a`.
    pub agreement: usize,
    /// The exact list size `L` when it fits a `usize` — one in the strict
    /// lane, the Johnson bound at the Johnson radius — `None` for the
    /// exponential sizes of the capacity lane.
    pub exact_list: Option<usize>,
    /// `log2` of the list size `L`.
    pub log_list: f64,
    /// The pretender bound `N = delta n + 1`.
    pub pretenders: usize,
    /// `log2` of the `M` of the DEEP error: `|F|`, or the MCA count.
    pub log_m: f64,
    /// Whether the MCA lane's errors apply (the fold squeeze carries `2L`).
    pub mca: bool,
    /// The extra of the fold squeeze: `2L` with an MCA error, `0` without.
    pub fold_extra: usize,
    /// The security basis of the regime.
    pub basis: SecurityBasis,
    /// The slack `eta`.
    pub eta: f64,
}

impl Setting {
    /// The extra of the fold squeeze: `2L` with an MCA error, `0`
    /// without — fixed when the setting is built.
    #[must_use]
    pub fn fold_extra(&self) -> usize {
        self.fold_extra
    }

    /// The least `Q` with the spot-check error `(1 - delta)^Q` at or
    /// below `2^-lambda`.
    #[must_use]
    pub fn queries(&self, lambda: f64) -> usize {
        let n = (1usize << self.log_words) as f64;
        let per_query = (self.agreement as f64 / n).log2();
        let mut q = (lambda / -per_query).ceil() as usize;
        while per_query * q as f64 > -lambda {
            q += 1;
        }
        while q > 1 && per_query * (q - 1) as f64 <= -lambda {
            q -= 1;
        }
        q
    }

    /// `log2` of the DEEP sampling error of one fold: the paper's
    /// `eps^DEEP = (M L)^3 (deg(v)/|F|)^m / (t (t - 1) (t - N))`, with
    /// `deg(v)` the per-point degree of the chain on messages of `2^v`
    /// entries and `v = vars` the variables of the word the fold halves.
    #[must_use]
    pub fn deep_error_bits(&self, chain: EvaderChain, vars: usize, m: usize, t: usize) -> f64 {
        if m == 0 {
            return f64::INFINITY;
        }
        let numerator =
            3.0 * (self.log_m + self.log_list) + m as f64 * (chain.log_degree(vars) - LOG_FIELD);
        numerator - self.threshold_denominator_bits(t)
    }

    /// `log2` of the threshold denominator `t (t - 1) (t - N)`.
    fn threshold_denominator_bits(&self, t: usize) -> f64 {
        (t as f64).log2()
            + ((t - 1).max(1) as f64).log2()
            + (t.saturating_sub(self.pretenders).max(1) as f64).log2()
    }

    /// `log2` of a stage's whole sampling error `kappa_pin + kappa_sample`:
    /// the binding of the stage's whole word — `L^2 deg(v)^m / (2 |F|^m)`
    /// at `v = window.rows_total - window.start + message_vars` — plus,
    /// for each fold `i` of the window's folds, the DEEP error at
    /// `v = window.rows_total - window.start - i + message_vars` times
    /// `|F|^(i - 1)` — the thresholds `p_j = 1/|F|` of the paper's first
    /// parameter choice.
    #[must_use]
    pub fn rows_group_bits(
        &self,
        chain: EvaderChain,
        m: usize,
        window: FoldWindow,
        message_vars: usize,
        t: usize,
    ) -> f64 {
        let (rows_total, start, folds) = (window.rows_total, window.start, window.folds);
        if m == 0 || folds == 0 || start + folds > rows_total {
            return f64::INFINITY;
        }
        let d = message_vars;
        let mut terms = Vec::with_capacity(folds + 1);
        let binding = 2.0 * self.log_list
            + m as f64 * (chain.log_degree(rows_total - start + d) - LOG_FIELD)
            - 1.0;
        terms.push(binding);
        for i in 1..=folds {
            let log_m_i = if self.mca {
                // A fold of two words of the `width`-interleaving: `width`
                // times the count, by a union bound over the rows.
                let width = 1u128 << (rows_total - start - i);
                self.log_m + (width as f64).log2()
            } else {
                self.log_m
            };
            let vars = rows_total - start - i + d;
            let deep = 3.0 * (log_m_i + self.log_list)
                + m as f64 * (chain.log_degree(vars) - LOG_FIELD)
                - self.threshold_denominator_bits(t)
                + (i - 1) as f64 * LOG_FIELD;
            terms.push(deep);
        }
        log_sum_exp2(&terms)
    }

    /// The least `m` with a stage's sampling error at or below
    /// `2^-lambda`: the paper's number of DEEP sample points of the
    /// window's stage.
    #[must_use]
    pub fn least_points(
        &self,
        chain: EvaderChain,
        window: FoldWindow,
        message_vars: usize,
        t: usize,
        lambda: f64,
    ) -> Option<usize> {
        (1..=MAX_POINTS)
            .find(|&m| self.rows_group_bits(chain, m, window, message_vars, t) <= -lambda)
    }
}

/// The window of folds one stage covers inside a whole fold of rows:
/// the stage follows `start` folds of the `rows_total` and makes `folds`
/// of its own.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FoldWindow {
    /// The whole fold's rows.
    pub rows_total: usize,
    /// The folds already made when the stage starts.
    pub start: usize,
    /// The folds the stage makes.
    pub folds: usize,
}

impl FoldWindow {
    /// The window of the first stage of `folds` folds.
    #[must_use]
    pub fn first(rows_total: usize, folds: usize) -> Self {
        Self {
            rows_total,
            start: 0,
            folds,
        }
    }
}

/// `log2` of the sum of terms given by their `log2` values.
fn log_sum_exp2(terms: &[f64]) -> f64 {
    let max = terms.iter().copied().fold(f64::NEG_INFINITY, f64::max);
    if max.is_infinite() {
        return max;
    }
    let sum = terms.iter().map(|&x| 2.0f64.powf(x - max)).sum::<f64>();
    max + sum.log2()
}

/// The least `g` of the fold threshold: the table's threshold is the `t`
/// with `t - 1 + extra = 2^g`, the least power of two above
/// `N + extra`, so that every fold round has error exactly
/// `2^(g - 128)`.
#[must_use]
pub fn select_threshold(pretenders: usize, extra: usize) -> (usize, usize) {
    let total = pretenders + extra;
    let g = (usize::BITS - total.leading_zeros()) as usize;
    let t = (1usize << g) - extra + 1;
    (g, t)
}

/// The fold round's error in bits, `log2((t - 1 + extra)/|F|)`: negative
/// bits are good, and the value is `-lambda` after
/// [`fold_grinding_bits`] bits of proof of work.
#[must_use]
pub fn fold_error_bits(t: usize, extra: usize) -> f64 {
    ((t - 1 + extra) as f64).log2() - LOG_FIELD
}

/// The grinding bits that bring the fold round's squeeze to the target:
/// the least `g` with `(numerator / |F|) 2^-g <= 2^-lambda`.
#[must_use]
pub fn fold_grinding_bits(t: usize, extra: usize, lambda: f64) -> usize {
    let bits = fold_error_bits(t, extra);
    let gap = (lambda + bits).ceil();
    if gap <= 0.0 {
        0
    } else {
        gap as usize
    }
}

/// One stage of a ladder plan: the folds the stage makes and the pinned
/// sample points it draws.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StagePlan {
    /// The stage's fold rounds `r`: its arity is `k = 2^r`, the rows it
    /// folds in one execution with one tuple of pinned points.
    pub folds: usize,
    /// The pinned DEEP sample points `m` of the stage.
    pub samples: usize,
}

impl StagePlan {
    /// The DEEP evaluations the prover sends in the stage: `m` after the
    /// samples and `m` in each fold round — `m (r + 1)`, the paper's
    /// `m (log k + 1)` of the arity-`k` sumcheck.
    #[must_use]
    pub fn evals(&self) -> usize {
        self.samples * (self.folds + 1)
    }
}

/// A split of a fold of `2^rows` rows into consecutive stages, with the
/// plan's totals.
#[derive(Clone, Debug)]
pub struct SplitPlan {
    /// The stages, coarsest first.
    pub stages: Vec<StagePlan>,
    /// The sum of the stages' evaluations.
    pub values: usize,
    /// The sum of the stages' sample points.
    pub points: usize,
}

/// Every split of `rows` folds into consecutive stages at the analysis
/// threshold `t`: for each split of the folds into groups (`(3, 2)` and
/// `(2, 3)` are different splits), the least points of each group that
/// reach the target, their sum, and the evaluations the prover sends.
#[must_use]
pub fn split_plans_at(
    setting: &Setting,
    chain: EvaderChain,
    rows: usize,
    message_vars: usize,
    t: usize,
    lambda: f64,
) -> Vec<SplitPlan> {
    let mut groups = vec![vec![None::<usize>; rows + 1]; rows + 1];
    for (start, row) in groups.iter_mut().enumerate().take(rows) {
        for (folds, cell) in row.iter_mut().enumerate().take(rows - start + 1).skip(1) {
            let window = FoldWindow {
                rows_total: rows,
                start,
                folds,
            };
            *cell = setting.least_points(chain, window, message_vars, t, lambda);
        }
    }
    let mut plans = Vec::new();
    for sizes in compositions(rows) {
        let mut stages = Vec::with_capacity(sizes.len());
        let mut values = 0;
        let mut points = 0;
        let mut start = 0;
        for &folds in &sizes {
            let m = groups[start][folds].unwrap_or(MAX_POINTS + 1);
            stages.push(StagePlan { folds, samples: m });
            values += m * (folds + 1);
            points += m;
            start += folds;
        }
        plans.push(SplitPlan {
            stages,
            values,
            points,
        });
    }
    plans
}

/// Every split of `rows` folds at the profile's own threshold — the
/// least power of two above `N + extra`, which every fold round's error
/// meets exactly. The paper's tables take one common threshold across
/// their columns; a single profile's own is this.
#[must_use]
pub fn split_plans(
    setting: &Setting,
    chain: EvaderChain,
    rows: usize,
    message_vars: usize,
    lambda: f64,
) -> Vec<SplitPlan> {
    let (_, t) = select_threshold(setting.pretenders, setting.fold_extra());
    split_plans_at(setting, chain, rows, message_vars, t, lambda)
}

/// The best split at the analysis threshold `t`: the fewest
/// evaluations the prover sends, then the fewest sample points, then the
/// lexicographically first stage vector.
#[must_use]
pub fn best_split_at(
    setting: &Setting,
    chain: EvaderChain,
    rows: usize,
    message_vars: usize,
    t: usize,
    lambda: f64,
) -> SplitPlan {
    let mut plans = split_plans_at(setting, chain, rows, message_vars, t, lambda);
    plans.sort_by(|a, b| {
        (a.values, a.points, stage_key(&a.stages)).cmp(&(b.values, b.points, stage_key(&b.stages)))
    });
    plans.remove(0)
}

/// The best split at the profile's own threshold.
#[must_use]
pub fn best_split(
    setting: &Setting,
    chain: EvaderChain,
    rows: usize,
    message_vars: usize,
    lambda: f64,
) -> SplitPlan {
    let (_, t) = select_threshold(setting.pretenders, setting.fold_extra());
    best_split_at(setting, chain, rows, message_vars, t, lambda)
}

/// A comparable key of a stage vector, for the split tie-break.
fn stage_key(stages: &[StagePlan]) -> Vec<usize> {
    stages.iter().map(|s| s.folds).collect()
}

/// Every composition of `rows` into consecutive positive groups, the
/// splits of the fold schedule.
fn compositions(rows: usize) -> Vec<Vec<usize>> {
    let mut out = Vec::new();
    if rows == 0 {
        return out;
    }
    let mut current = vec![0usize; rows];
    fn walk(left: usize, used: usize, current: &mut Vec<usize>, out: &mut Vec<Vec<usize>>) {
        if left == 0 {
            out.push(current[..used].to_vec());
            return;
        }
        for first in 1..=left {
            current[used] = first;
            walk(left - first, used + 1, current, out);
        }
    }
    walk(rows, 0, &mut current, &mut out);
    out
}

/// The assembled profile of a whole ladder over `2^log_words` words: the
/// stage plan, the threshold, the grinding the fold squeezes need, the
/// queries of the codeswitch, and the annotation of the security basis.
#[derive(Clone, Debug)]
pub struct Deep2Profile {
    /// The ladder's stages, coarsest first: the plan [`crate::deep2`] runs.
    pub stages: Vec<StagePlan>,
    /// The analysis threshold `t` of every fold round.
    pub threshold: usize,
    /// A fold round's error in bits, `log2((t - 1 + extra)/|F|)`.
    pub fold_bits: f64,
    /// The grinding bits that bring a fold round's squeeze to the target.
    pub fold_grinding_bits: usize,
    /// The queries `Q` of the codeswitch's query round.
    pub queries: usize,
    /// The regime's security basis.
    pub basis: SecurityBasis,
    /// The zero-evader chain.
    pub chain: EvaderChain,
    /// The soundness target in bits.
    pub lambda: f64,
    /// The DEEP evaluations the prover sends, summed over the stages.
    pub evals: usize,
    /// The DEEP sample points the verifier sends, summed over the stages.
    pub points: usize,
}

impl Deep2Profile {
    /// The profile of a ladder over `2^log_words` words under the regime,
    /// with `message_vars` variables of the message the rows fold: the
    /// best split of the folds into stages, at the code of dimension
    /// `2^log_ell` words and rate `2^-log_inv_rate`.
    ///
    /// # Errors
    /// Returns [`String`] when the regime's setting is out of range or no
    /// split of the folds reaches the target.
    pub fn select(
        regime: &Regime,
        chain: EvaderChain,
        log_words: usize,
        message_vars: usize,
        log_ell: usize,
        log_inv_rate: usize,
        lambda: f64,
    ) -> Result<Self, String> {
        if log_words == 0 || log_words < message_vars {
            return Err(format!("ladder of {log_words} words folds nothing"));
        }
        let setting = regime.setting(log_ell, log_inv_rate)?;
        let rows = log_words - message_vars;
        let (_, t) = select_threshold(setting.pretenders, setting.fold_extra());
        let extra = setting.fold_extra();
        let split = best_split(&setting, chain, rows, message_vars, lambda);
        if split.stages.iter().any(|s| s.samples > MAX_POINTS) {
            return Err(format!(
                "no stage plan of {rows} folds reaches {lambda} bits"
            ));
        }
        Ok(Self {
            stages: split.stages,
            threshold: t,
            fold_bits: fold_error_bits(t, extra),
            fold_grinding_bits: fold_grinding_bits(t, extra, lambda),
            queries: setting.queries(lambda),
            basis: setting.basis,
            chain,
            lambda,
            evals: split.values,
            points: split.points,
        })
    }

    /// The profile's annotation: the lane, the basis, the chain, the fold
    /// threshold and its grinding, and the counts — the line every
    /// artifact of the lane quotes.
    #[must_use]
    pub fn annotation(&self) -> String {
        format!(
            "beep-deep2/{}: {} via the {} chain, fold error 2^{:.0} bits, {} grinding bits, \
             {} DEEP evals over {} points, {} queries",
            self.basis_name(),
            self.basis.describe(),
            self.chain.name(),
            self.fold_bits,
            self.fold_grinding_bits,
            self.evals,
            self.points,
            self.queries
        )
    }

    fn basis_name(&self) -> &'static str {
        match self.basis {
            SecurityBasis::UniqueDecodingRadius => "ligerito-strict",
            SecurityBasis::JohnsonListDecoding => "whir-johnson",
            SecurityBasis::JohnsonMca => "whir-johnson-mca",
            SecurityBasis::BeyondJohnsonList => "whir-capacity",
        }
    }
}
