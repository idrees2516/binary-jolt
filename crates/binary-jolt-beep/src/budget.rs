//! The error accounting of the BEEP ladder, in bits.
//!
//! Every term follows the paper's Section 4 (Construction 4.5 and Theorem
//! 4.6) under the conventions of the BEEP-Ligerito reference
//! implementation: the levels' codes are analyzed at the Johnson radius
//! `sqrt(rho) + eta`, where every linear code is `(delta, L)`-list
//! decodable with `L = floor(1 / (2 eta sqrt(rho)))`, and no mutual
//! correlated agreement is assumed. `M` is either `|F|` — the paper's `M`
//! when no MCA error is known, the binary tower's case — or
//! `epsilon_MCA |F|` when one is.
//!
//! The DEEP points' error at a threshold `t` is
//! `epsilon_1(t) = (M L)^3 (mu / |F|)^m / (t (t - 1) (t - N))`, with `N`
//! the pretender bound, `mu` the message variables the multilinear evader
//! evaluates over — the halves' coordinates, `mu = log2(n) - 1` for a
//! plain `2^log_words`-word table — and `m` the samples per round. The
//! multilinear evader's per-point error is `mu / |F|`, the
//! Schwartz-Zippel bound of a multilinear polynomial in `mu` variables.
//! The threshold is a knob of the analysis: bigger `t` shrinks the DEEP
//! error's numerator at the price of the fold squeeze
//! `epsilon_2(t) = (t - 1 + 3L) / |F|`, which the fold grinding covers at
//! the numerator `t + 3L`. The reference selection picks, per `m`, the
//! least `t` whose DEEP error reaches the target, then the pair with the
//! least grinding — the paper's rule of thumb "m is 4 to 5 when `M =
//! |F|`, and 2 when an MCA error is known" falls out of it.

/// The field's log size, `log2 |F|`, fixed at 128 for the binary tower.
pub const LOG_FIELD: f64 = 128.0;

/// The least threshold the search admits above the pretender bound `N`.
const SEARCH_HI: usize = 1 << 62;

/// The samples cap of the reference selection, its `MAX_SAMPLES`.
const MAX_SAMPLES: usize = 8;

/// The grinding cap of the reference selection, its `MAX_FOLD_GRINDING`.
const MAX_FOLD_GRINDING: usize = 40;

/// One level's parameters: `2^log_words` words at rate `1 / 2^inv_log_rate`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LevelParams {
    /// `log2 n`, the level's block length in words.
    pub log_words: usize,
    /// `k`, the inverse log rate: the level's code has rate `2^-k`.
    pub inv_log_rate: usize,
}

impl LevelParams {
    /// The block length in words, `n = 2^log_words`.
    #[must_use]
    pub fn words(&self) -> usize {
        1 << self.log_words
    }

    /// The rate, `rho = 2^-k`.
    #[must_use]
    pub fn rate(&self) -> f64 {
        2.0f64.powi(-(self.inv_log_rate as i32))
    }

    /// The message variables the multilinear evader evaluates over: the
    /// halves' coordinates of a plain table, `log2(n) - 1`.
    #[must_use]
    pub fn message_variables(&self) -> usize {
        self.log_words.saturating_sub(1)
    }
}

/// One level's derived list-decoding quantities.
///
/// * `s` — the agreement threshold, `ceil((sqrt(rho) + eta) n)`.
/// * `L` — the Johnson list size, `floor(1 / (2 eta sqrt(rho)))`.
/// * `N` — the pretender bound `max(n - s + 1, 2)`.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct ListBound {
    /// The block length `n`.
    pub words: usize,
    /// The agreement threshold `s`.
    pub agreement: usize,
    /// The list size `L`.
    pub list: usize,
    /// The pretender bound `N = max(n - s + 1, 2)`.
    pub pretenders: usize,
}

/// The Johnson list bound of one level at slack `eta`.
///
/// `eta` is the additive distance to the exact Johnson radius; in agreement
/// terms the analysis takes `s = ceil((sqrt(rho) + eta) n)`. The list size
/// is the paper's `L = floor(1 / (2 eta sqrt(rho)))`.
#[must_use]
pub fn level_list_bound(params: LevelParams, eta: f64) -> ListBound {
    let n = params.words();
    let sqrt_rho = params.rate().sqrt();
    let agreement = ((sqrt_rho + eta) * n as f64).ceil() as usize;
    let list = ((1.0 / (2.0 * eta * sqrt_rho)).floor() as usize).max(1);
    ListBound {
        words: n,
        agreement,
        list,
        pretenders: (n - agreement + 1).max(2),
    }
}

/// `log2` of the DEEP sampling error at the threshold `t`, Theorem 3.4's
/// `epsilon_1(t) = (M L)^3 (mu/|F|)^m / (t (t-1) (t-N))`.
///
/// `log_m` is `log2 M`: [`LOG_FIELD`] when no MCA error is known (then
/// `M = |F|`, the binary tower's case) — or the MCA error's bits added to
/// it when one is known (then `M = epsilon_MCA |F|`). `mu` is the message
/// variables the multilinear evader evaluates over. Positive bits are
/// bad: a level reaches the target when this is at most `-lambda`.
#[must_use]
pub fn deep_error_bits(bound: &ListBound, log_m: f64, mu: usize, m: usize, t: usize) -> f64 {
    if m == 0 || bound.list == 0 || mu == 0 {
        return f64::INFINITY;
    }
    let numerator =
        3.0 * (log_m + (bound.list as f64).log2()) + m as f64 * ((mu as f64).log2() - LOG_FIELD);
    let denominator = (t as f64).log2()
        + (t.saturating_sub(1) as f64).log2()
        + (t.saturating_sub(bound.pretenders) as f64).log2();
    numerator - denominator
}

/// `log2` of the fold squeeze error `(t - 1 + 3L) / |F|` of one level:
/// bad fold challenges `t - 1`, the sumcheck round `2L` and the batching
/// `L`, with the next round's points drawn after it — the squeeze the fold
/// grinding covers at the numerator `t + 3L`.
#[must_use]
pub fn fold_error_bits(bound: &ListBound, t: usize) -> f64 {
    let numerator = t.saturating_sub(1) + 3 * bound.list;
    (numerator as f64).log2() - LOG_FIELD
}

/// `log2` of the claim-batching error `(L + 2) / |F|`.
#[must_use]
pub fn claim_batching_bits(bound: &ListBound) -> f64 {
    (bound.list as f64 + 2.0).log2() - LOG_FIELD
}

/// `log2` of the query-batching error `L' ceil(log2 Q) / |F|`, with `L'` the
/// list bound of the level the queries land on.
#[must_use]
pub fn query_batching_bits(next_list: usize, queries: usize) -> f64 {
    let log_queries = (queries.max(2).next_power_of_two() as f64).log2();
    (next_list as f64).log2() + log_queries.ceil() - LOG_FIELD
}

/// `log2` of the spot-check error `(1 - delta)^Q`, the probability that all
/// `Q` queries of the final level hit agreeing positions.
#[must_use]
pub fn spot_check_bits(bound: &ListBound, queries: usize) -> f64 {
    let agreement = bound.agreement as f64 / bound.words as f64;
    queries as f64 * agreement.log2()
}

/// The least threshold above `N` whose DEEP error reaches the target, or
/// `None` when none does within the search cap.
#[must_use]
pub fn least_threshold(
    bound: &ListBound,
    log_m: f64,
    mu: usize,
    m: usize,
    lambda: f64,
) -> Option<usize> {
    let lo = bound.pretenders + 1;
    let hi = SEARCH_HI;
    if deep_error_bits(bound, log_m, mu, m, hi) > -lambda {
        return None;
    }
    let (mut lo, mut hi) = (lo, hi);
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        if deep_error_bits(bound, log_m, mu, m, mid) <= -lambda {
            hi = mid;
        } else {
            lo = mid + 1;
        }
    }
    Some(lo)
}

/// The least grinding bits `g` with `(numerator / |F|) 2^-g < 2^-lambda`,
/// the reference's `strict_bits`.
#[must_use]
pub fn strict_grinding_bits(numerator: usize, lambda: f64) -> usize {
    let mut g = 0usize;
    while (numerator as f64).log2() - LOG_FIELD - g as f64 >= -lambda {
        g += 1;
    }
    g
}

/// One level's selected parameters: the samples, the threshold and the
/// fold grinding that reach the target.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Selection {
    /// The DEEP samples per round, `m`.
    pub samples: usize,
    /// The analysis threshold `t`, at least `N + 1`.
    pub threshold: usize,
    /// The fold grinding bits, covering `(t + 3L) / |F|`.
    pub grinding: usize,
}

/// The reference selection: per `m` up to [`MAX_SAMPLES`], the least
/// threshold whose DEEP error reaches the target and the grinding it
/// needs; the pair with the least grinding, then the fewest samples.
#[must_use]
pub fn select_fold(bound: &ListBound, log_m: f64, mu: usize, lambda: f64) -> Option<Selection> {
    let mut best: Option<Selection> = None;
    for m in 1..=MAX_SAMPLES {
        let Some(t) = least_threshold(bound, log_m, mu, m, lambda) else {
            continue;
        };
        let grinding = strict_grinding_bits(t + 3 * bound.list, lambda);
        if grinding > MAX_FOLD_GRINDING {
            continue;
        }
        let better =
            best.is_none_or(|b| grinding < b.grinding || (grinding == b.grinding && m < b.samples));
        if better {
            best = Some(Selection {
                samples: m,
                threshold: t,
                grinding,
            });
        }
    }
    best
}

/// The least samples per round that reach the target at the least
/// threshold `t = N + 1` — the paper's rule-of-thumb search, for callers
/// that do not trade the threshold up.
#[must_use]
pub fn least_deep_samples(
    params: LevelParams,
    eta: f64,
    log_m: f64,
    lambda: f64,
    cap: usize,
) -> Option<usize> {
    let bound = level_list_bound(params, eta);
    let mu = params.message_variables();
    let t = bound.pretenders + 1;
    (1..=cap).find(|&m| deep_error_bits(&bound, log_m, mu, m, t) <= -lambda)
}

/// The 64-bit threshold of a proof of work covering a numerator `m`: a nonce
/// passes when the first eight bytes of its hash, big-endian, are below
/// `target = floor((2^64 - 1) / m)`, so the probability `target / 2^64`
/// times the error `m / |F|` stays below `2^-128` — the reference
/// implementation's `grinding_target_for_degree`.
#[must_use]
pub fn grinding_target(numerator: usize) -> u64 {
    (u64::MAX / numerator.max(1) as u64).saturating_sub(1)
}

/// The whole ladder's per-level accounting: the BEEP-Ligerito ladder shape
/// `c_0, c_0 - 1, …, c_min` words, one level per fold, at a fixed slack.
///
/// The levels' rates double as the tables halve — the dimension stays, so
/// level `j` has `2^(c_0 - j)` words at rate `2^-k · 2^j` — until the
/// minimum table; the last level's queries land on the final commitment.
#[derive(Clone, Debug)]
pub struct LadderBudget {
    /// The ladder's levels, coarsest first: `(params, list bound, selection)`.
    pub levels: Vec<(LevelParams, ListBound, Selection)>,
    /// The slack `eta` the analysis takes.
    pub eta: f64,
    /// The soundness target in bits, `lambda`.
    pub lambda: f64,
}

impl LadderBudget {
    /// The budget of a ladder from `2^log_words` words down to the minimum
    /// table, selecting per level the reference's `(m, t, grinding)` —
    /// `M = |F|` (`log_m = 0`, the binary tower's case).
    ///
    /// # Errors
    /// Returns [`String`] when a level's selection is empty or exceeds the
    /// grinding cap.
    pub fn new(
        log_words: usize,
        inv_log_rate: usize,
        eta: f64,
        lambda: f64,
    ) -> Result<Self, String> {
        const C_MIN: usize = 2;
        let mut levels = Vec::new();
        for j in 0..=(log_words - C_MIN) {
            let params = LevelParams {
                log_words: log_words - j,
                inv_log_rate: (inv_log_rate + j).min(13),
            };
            let bound = level_list_bound(params, eta);
            let selection = select_fold(&bound, LOG_FIELD, params.message_variables(), lambda)
                .ok_or_else(|| format!("level of {} words has no selection", params.words()))?;
            levels.push((params, bound, selection));
        }
        Ok(Self {
            levels,
            eta,
            lambda,
        })
    }

    /// The DEEP samples of the round that folds a table of `2^remaining`
    /// words: the level of that table's own selection, the minimum table's
    /// for the final rounds below it.
    #[must_use]
    pub fn samples_for(&self, remaining: usize) -> usize {
        let coarsest = self
            .levels
            .first()
            .map_or(0, |(params, _, _)| params.log_words);
        let idx = coarsest.saturating_sub(remaining);
        let last = self.levels.len().saturating_sub(1);
        self.levels[idx.min(last)].2.samples.max(1)
    }

    /// The ladder's whole accounting in bits, the sum of every level's
    /// terms: the DEEP points at the selected thresholds, the fold squeezes
    /// and the claim batchings, and the final query batching and spot check
    /// against the first level's list bound. The fold, claim and query
    /// terms are the ones the proofs of work grind to their thresholds; the
    /// DEEP points' term is the one the selections keep at the target.
    #[must_use]
    pub fn total_error_bits(&self, queries: usize) -> f64 {
        let mut total = 0.0;
        for (j, ((params, bound, selection), _)) in
            self.levels.iter().zip(self.levels.iter()).enumerate()
        {
            let _ = params;
            total += deep_error_bits(
                bound,
                LOG_FIELD,
                (self.levels[j].0).message_variables(),
                selection.samples,
                selection.threshold,
            );
            total += fold_error_bits(bound, selection.threshold);
            total += claim_batching_bits(bound);
            if j + 1 == self.levels.len() {
                total += query_batching_bits(self.levels[0].1.list, queries);
                total += spot_check_bits(&self.levels[0].1, queries);
            }
        }
        total
    }

    /// The proof-of-work numerators of every level, the squeezes the
    /// reference implementation grinds.
    #[must_use]
    pub fn grind_numerators(&self, queries: usize) -> Vec<[usize; 3]> {
        self.levels
            .iter()
            .enumerate()
            .map(|(j, (_, bound, selection))| {
                let next_list = self
                    .levels
                    .get(j + 1)
                    .map_or(self.levels[0].1.list, |(_, b, _)| b.list);
                [
                    selection.threshold + 3 * bound.list,
                    bound.list + 2,
                    next_list * (queries.max(2).next_power_of_two() as f64).log2().ceil() as usize,
                ]
            })
            .collect()
    }
}
