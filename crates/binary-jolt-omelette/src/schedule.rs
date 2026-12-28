//! The fold schedule: the exact pairing-loss law and the per-stage radii.
//!
//! The paper's Section 4.4: a row-fold stage halves the height `2m -> m` by
//! uniform random pairing; if `r` positions were marked before the pairing,
//! the number `J` of pairs with both positions marked obeys the exact law
//! ```text
//!     Pr[J = u] = C(m, u) C(m - u, r - 2u) 2^(r - 2u) / C(2m, r),
//! ```
//! with an out-of-range binomial reading as zero. The stage's loss is the
//! least integer whose tail `Pr[J > loss]` stays under `2^-kappa`, and the
//! decoding radius steps down by exactly that loss. The schedule planner
//! walks the law concretely, then sizes the terminal sample from the
//! hypergeometric condition the paper states:
//! `C(m - r, q) / C(m, q) <= 2^-kappa`.

/// The Lanczos log-gamma (g = 7, nine coefficients), the standard
/// approximation, ample precision for the schedule's binomials.
fn ln_gamma(z: f64) -> f64 {
    const G: f64 = 7.0;
    const COEF: [f64; 9] = [
        0.99999999999980993,
        676.5203681218851,
        -1259.1392167224028,
        771.32342877765313,
        -176.61502916214059,
        12.507343278686905,
        -0.13857109526572012,
        9.9843695780195716e-6,
        1.5056327351493116e-7,
    ];
    if z < 0.5 {
        // Reflection is never needed here: the schedule only asks for
        // factorials of positive integers.
        return f64::NAN;
    }
    let z = z - 1.0;
    let mut a = COEF[0];
    let t = z + G + 0.5;
    for (i, &c) in COEF.iter().enumerate().skip(1) {
        a += c / (z + i as f64);
    }
    0.5 * (2.0 * std::f64::consts::PI).ln() + (z + 0.5) * t.ln() - t + a.ln()
}

/// `ln C(n, k)` in log space.
fn ln_binom(n: usize, k: usize) -> f64 {
    if k > n {
        return f64::NEG_INFINITY;
    }
    ln_gamma(n as f64 + 1.0) - ln_gamma(k as f64 + 1.0) - ln_gamma((n - k) as f64 + 1.0)
}

/// The exact law of `J`, the number of double-marked pairs, at a stage
/// halving `2m` positions with `r` of them marked.
pub fn pair_law(m: usize, r: usize, u: usize) -> f64 {
    let numerator_a = ln_binom(m, u);
    let spread = r as isize - 2 * u as isize;
    if spread < 0 || spread as usize > m - u {
        return 0.0;
    }
    let spread = spread as usize;
    let numerator_b = ln_binom(m - u, spread) + spread as f64 * std::f64::consts::LN_2;
    let denominator = ln_binom(2 * m, r);
    (numerator_a + numerator_b - denominator).exp()
}

/// The least `loss` with `Pr[J > loss] <= 2^-kappa`: walk the support from
/// the top, accumulating the tail, and stop one above the level that still
/// fits under the target.
fn stage_loss(m: usize, r: usize, kappa: u32) -> usize {
    let top = r / 2;
    let target = 2.0_f64.powi(-(kappa as i32));
    // The suffix tail(L) = sum_{u > L} Pr[J = u], built downward from the
    // empty tail at L = top.
    let mut suffix = 0.0_f64;
    let mut loss = top;
    for l in (0..top).rev() {
        suffix += pair_law(m, r, l + 1);
        if suffix > target {
            break;
        }
        loss = l;
    }
    loss
}

/// One stage of the fold schedule.
#[derive(Clone, Copy, Debug)]
pub struct Stage {
    /// The height after this stage's fold.
    pub m: usize,
    /// The decoding radius after this stage.
    pub r: usize,
    /// The moments carried per half entering the stage: `p_j = 2 r_j`.
    pub p: usize,
    /// The moments after the stage's extension: `t_j = 4 r_{j+1}`, `t_l = p_l`.
    pub t: usize,
    /// The stage's loss under the exact law.
    pub loss: usize,
}

/// The full schedule of one reduction call.
#[derive(Clone, Debug)]
pub struct Schedule {
    /// The decoding radius entering the call.
    pub radius: usize,
    /// The moments of each column in the sketch: `2R`.
    pub sketch_moments: usize,
    /// The row-fold stages, in order.
    pub stages: Vec<Stage>,
    /// The terminal height after all stages.
    pub terminal_height: usize,
    /// The terminal decoding radius.
    pub terminal_radius: usize,
    /// The terminal moments held: `t_l = p_l`.
    pub terminal_moments: usize,
    /// The sampled positions at the terminal.
    pub sample_q: usize,
}

impl Schedule {
    /// Plan the schedule for a call starting at `m0` groups with a sketch
    /// radius `radius`, `stages_l` row folds and local error `kappa`. The
    /// radii are capped against the halving heights so every moment count
    /// fits the column it describes.
    pub fn plan(m0: usize, radius: usize, stages_l: usize, kappa: u32) -> Schedule {
        // The sketch fits the entering height.
        let radius = radius.min(m0 / 2).max(1);
        let mut stages = Vec::with_capacity(stages_l);
        let mut m_prev = m0;
        let mut r = radius;
        for _ in 0..stages_l {
            let next_m = m_prev / 2;
            let loss = stage_loss(next_m, r, kappa);
            let mut next_r = r.saturating_sub(loss).max(1);
            // The moments carried must fit the stage's own height.
            next_r = next_r.min(next_m / 2).max(1);
            next_r = next_r.min(r.max(1));
            stages.push(Stage {
                m: next_m,
                r: next_r,
                p: 2 * next_r,
                t: 0,
                loss,
            });
            m_prev = next_m;
            r = next_r;
        }
        // The extension targets: t_j = 4 r_{j+1} for j < l, t_l = p_l, both
        // capped by the stage's own height.
        for j in 0..stages.len() {
            let t = if j + 1 < stages.len() {
                4 * stages[j + 1].r
            } else {
                stages[j].p
            };
            stages[j].t = t.max(stages[j].p).min(stages[j].m);
        }
        let terminal_radius = stages.last().map(|s| s.r).unwrap_or(radius);
        let terminal_moments = stages.last().map(|s| s.p).unwrap_or(2 * radius);
        let terminal_height = m_prev;
        let sample_q = sample_size(terminal_height, terminal_radius, kappa);
        Schedule {
            radius,
            sketch_moments: 2 * radius,
            stages,
            terminal_height,
            terminal_radius,
            terminal_moments,
            sample_q,
        }
    }

    /// The fraction of the call's groups the next call keeps by sampling
    /// alone, closure aside.
    pub fn keep_fraction(&self, m0: usize) -> f64 {
        if m0 == 0 {
            return 0.0;
        }
        (self.sample_q * (1_usize << self.stages.len().min(20))) as f64 / m0 as f64
    }
}

/// The least `q` with `C(m - r, q) / C(m, q) <= 2^-kappa`: the probability
/// that a uniform sample of `q` positions misses all `r` marked ones.
pub fn sample_size(m: usize, r: usize, kappa: u32) -> usize {
    if r == 0 || m == 0 {
        return 1;
    }
    let target = 2.0_f64.powi(-(kappa as i32));
    // The escape probability after sampling q of m positions, in log space:
    // prod_{i < q} (m - r - i) / (m - i).
    let mut log_prob = 0.0_f64;
    for q in 1..=m.min(r * 400 + 4) {
        log_prob += ((m - r) as f64 - (q - 1) as f64).ln() - (m as f64 - (q - 1) as f64).ln();
        if log_prob.exp() <= target {
            return q;
        }
        if m - r <= q {
            // The sample covers every unmarked position: escape is void.
            return q;
        }
    }
    m
}

/// The planner: choose the stage count and the sketch radius so the
/// sampled follow-up keeps at most `1 / keep_denominator` of the call's
/// groups (Lemma 4.7's shape with the sixteenth as the benchmark setting),
/// walking radii upward from the local error's floor. A table too small to
/// carry the radius the keep demands at `stages_l` folds is planned with
/// fewer folds — the terminal grows until it fits — and the smallest tables
/// fall through to the direct call in the driver.
pub fn plan_for(m0: usize, stages_l: usize, kappa: u32, keep_denominator: usize) -> Schedule {
    let target = 1.0 / keep_denominator.max(1) as f64;
    for l in (1..=stages_l).rev() {
        let mut radius = (kappa as usize).max(8);
        loop {
            let schedule = Schedule::plan(m0, radius, l, kappa);
            if schedule.keep_fraction(m0) <= target {
                return schedule;
            }
            if radius > m0 / 2 {
                break;
            }
            radius += 8;
        }
    }
    // No fold count fits: the least-degenerate fallback.
    Schedule::plan(m0, (kappa as usize).max(8), stages_l, kappa)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The exact law against brute force over all markings and all perfect
    /// matchings at `m = 4` (8 positions, 105 matchings).
    #[test]
    fn pair_law_matches_enumeration() {
        let m = 4_usize;
        let total = 2 * m;
        let matchings = perfect_matchings(total);
        for r in 1..=total {
            let mut counts = vec![0_usize; m + 1];
            let mut cases = 0_usize;
            for marks in combinations_of(total, r) {
                let marked: Vec<bool> = (0..total).map(|i| marks.contains(&i)).collect();
                for matching in &matchings {
                    let mut j = 0;
                    for &(a, b) in matching {
                        if marked[a] && marked[b] {
                            j += 1;
                        }
                    }
                    counts[j.min(m)] += 1;
                    cases += 1;
                }
            }
            for u in 0..=r / 2 {
                let expected = counts[u] as f64 / cases as f64;
                let law = pair_law(m, r, u);
                assert!(
                    (expected - law).abs() < 1e-12,
                    "r={r} u={u}: enum={expected:.9} law={law:.9}"
                );
            }
            let sum: f64 = (0..=r / 2).map(|u| pair_law(m, r, u)).sum();
            assert!((sum - 1.0).abs() < 1e-12, "r={r} sum={sum}");
        }
    }

    /// Enumerate all perfect matchings of `2n` positions.
    fn perfect_matchings(n: usize) -> Vec<Vec<(usize, usize)>> {
        let mut out = Vec::new();
        let mut remaining: Vec<usize> = (0..n).collect();
        let mut current = Vec::new();
        go(&mut remaining, &mut current, &mut out);
        out
    }

    fn go(remaining: &mut Vec<usize>, current: &mut Vec<(usize, usize)>, out: &mut Vec<Vec<(usize, usize)>>) {
        if remaining.is_empty() {
            out.push(current.clone());
            return;
        }
        let a = remaining[0];
        for idx in 1..remaining.len() {
            let b = remaining[idx];
            let rest: Vec<usize> = remaining
                .iter()
                .enumerate()
                .filter(|(i, _)| *i != 0 && *i != idx)
                .map(|(_, v)| *v)
                .collect();
            let mut rest = rest;
            current.push((a, b));
            go(&mut rest, current, out);
            current.pop();
        }
    }

    /// All `C(n, r)` index subsets, small `n` only.
    fn combinations_of(n: usize, r: usize) -> Vec<Vec<usize>> {
        let mut out = Vec::new();
        if r > n {
            return out;
        }
        let mut items: Vec<usize> = (0..r).collect();
        loop {
            out.push(items.clone());
            // Advance to the next combination in lexicographic order.
            let mut i = r as isize - 1;
            loop {
                if i < 0 {
                    return out;
                }
                let limit = n - 1 - (r - 1 - i as usize);
                if items[i as usize] < limit {
                    items[i as usize] += 1;
                    for j in (i as usize) + 1..r {
                        items[j] = items[j - 1] + 1;
                    }
                    break;
                }
                i -= 1;
            }
        }
    }

    #[test]
    fn combinations_helper_counts_correctly() {
        assert_eq!(combinations_of(8, 3).len(), 56);
        assert_eq!(combinations_of(8, 0).len(), 1);
        assert_eq!(combinations_of(8, 8).len(), 1);
        assert_eq!(combinations_of(8, 9).len(), 0);
    }

    #[test]
    fn schedule_shape_is_monotone() {
        let plan = plan_for(1 << 16, 4, 24, 16);
        for window in plan.stages.windows(2) {
            assert!(window[0].r >= window[1].r, "radii step down");
            assert_eq!(window[0].m, 2 * window[1].m, "heights halve");
        }
        assert!(plan.sample_q >= 1);
        assert!(plan.terminal_moments >= 2);
    }

    #[test]
    fn sample_size_meets_the_bound() {
        let (m, r, kappa) = (1 << 14_usize, 512_usize, 24_u32);
        let q = sample_size(m, r, kappa);
        let mut log_prob = 0.0;
        for i in 0..q {
            log_prob += ((m - r) as f64 - i as f64).ln() - (m as f64 - i as f64).ln();
        }
        assert!(
            log_prob.exp() <= 2.0_f64.powi(-(kappa as i32)),
            "q={q} leaves escape probability {}",
            log_prob.exp()
        );
    }
}
