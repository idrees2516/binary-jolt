//! One WHIR level: its fold rounds, position count, bytes and grinding, and the candidate
//! levels the search chooses from.

use binary_jolt_verifier::grinding::policy::DEFAULT_MAX_BITS;
use binary_jolt_verifier::whir::lanes::{prefix_fits, LaneRows};
use binary_jolt_verifier::whir::params::LevelKind;
use std::sync::{Arc, OnceLock};

use num::bigint::BigUint;
use num::Integer;

use crate::bounds::{affine_mca, affine_mca_at, isqrt, johnson};
use crate::cost::{query_bytes, query_count, Seconds, Wire, MAX_BITS};
use crate::exact::{bits_for, Bytes, Dyadic, FIELD_BITS};

/// The kinds a level may take.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Kinds {
    JohnsonExact,
    /// A fixed kind for the snapshot commitment regime.
    Only(LevelKind),
    Static0,
}

impl Kinds {
    fn kinds(&self) -> &[LevelKind] {
        match self {
            Kinds::JohnsonExact => &[LevelKind::Johnson, LevelKind::Exact],
            Kinds::Only(kind) => std::slice::from_ref(kind),
            Kinds::Static0 => &[LevelKind::Static0],
        }
    }
}

/// A witness `(m, D, B)` of Theorem 4.10: interpolation parameters and the free
/// intermediate threshold.
pub type Witness = (u64, u64, u64);

/// The lanes of a private (zero-knowledge) level: per lane the `K` main rows, `carry`
/// carried fields spread over `A_used` rows from row `K`, `p` mask rows at `M`, and `r`
/// seed rows at `B`, so each lane holds `D = B + r` coefficients. The last level also
/// draws the affine base pair.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Lanes {
    pub carry: u64,
    pub a_used: u64,
    pub m: u64,
    pub p: u64,
    pub b: u64,
    pub r: u64,
    pub len: u64,
    pub last: bool,
    /// The base pair's grinding bits and Theorem 4.10 witness, on the last level only.
    pub base: Option<(u32, Witness)>,
}

impl Lanes {
    /// The verifier's layout law ([`LaneRows::new`]) of `2^k` lanes of `2^c` rows with `q`
    /// position draws, or `None` outside `3 <= k <= min(8, K)` and `2 <= c <= 32` or when an
    /// extent overflows.
    pub fn new(k: u32, c: u32, carry: u64, q: u64, last: bool) -> Option<Self> {
        if !(3..=8).contains(&k) || !(2..=32).contains(&c) || u64::from(k) > 1_u64 << c {
            return None;
        }
        let size = |x: u64| usize::try_from(x).ok();
        let rows = LaneRows::new(k as usize, c as usize, size(carry)?, size(q)?, last)?;
        let wide = |x: usize| u64::try_from(x).ok();
        Some(Self {
            carry,
            a_used: wide(rows.a_used)?,
            m: wide(rows.m)?,
            p: wide(rows.p)?,
            b: wide(rows.b)?,
            r: wide(rows.r)?,
            len: wide(rows.coefficients)?,
            last,
            base: None,
        })
    }

    /// Whether these lanes are the layout of their carry at `(k, c, q)`.
    fn laid_out(&self, k: u32, c: u32, q: u64) -> bool {
        Lanes::new(k, c, self.carry, q, self.last).is_some_and(|mut lanes| {
            lanes.base = self.base;
            lanes == *self
        })
    }
}

/// The recorded decisions of one level.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Level {
    pub kind: LevelKind,
    pub k: u32,
    pub c: u32,
    pub d: u32,
    /// Starting agreement of a Johnson level.
    pub a0: Option<u64>,
    pub gq: u32,
    pub q: u64,
    pub all: bool,
    pub gf: Vec<u32>,
    /// Theorem 4.10 witness of each Johnson fold round.
    pub mca: Vec<Witness>,
    /// The lanes of a private level; a clear level has none.
    pub lanes: Option<Lanes>,
}

impl Level {
    pub fn n(&self) -> u64 {
        1 << self.d
    }

    pub fn big_k(&self) -> u64 {
        1 << self.c
    }

    /// `D`: the coefficients of each lane, `K` on a clear level.
    pub fn length(&self) -> u64 {
        self.lanes.as_ref().map_or(self.big_k(), |lanes| lanes.len)
    }

    /// `N`: the length of the sampled prefix, the main rows and the carried fields.
    pub fn prefix(&self) -> u64 {
        (1_u64 << (self.k + self.c)) + self.lanes.as_ref().map_or(0, |lanes| lanes.carry)
    }

    /// `E = D - K`: the coefficients a private level carries into the next.
    pub fn extra(&self) -> u64 {
        self.length() - self.big_k()
    }

    /// The grinding bits of the level's fold and base sites.
    pub fn sites(&self) -> impl Iterator<Item = u32> + '_ {
        let base = self.lanes.as_ref().and_then(|lanes| lanes.base);
        self.gf.iter().copied().chain(base.map(|base| base.0))
    }

    /// The grinding bits of the level's fold, position and base sites.
    pub fn bits(&self) -> u64 {
        self.sites().chain([self.gq]).map(u64::from).sum()
    }

    pub fn wire(&self) -> Wire {
        Wire::of(self.lanes.is_some())
    }

    /// The level's numeric record fields in record order, the tie rule of private rows.
    pub fn fields(&self) -> Vec<u64> {
        let mut out = vec![self.k, self.c, self.d]
            .into_iter()
            .map(u64::from)
            .collect::<Vec<_>>();
        if let Some(z) = &self.lanes {
            out.extend([z.carry, z.a_used, z.m, z.p, z.b, z.r, z.len]);
        }
        out.push(self.q);
        out.extend(self.a0);
        let base = self.lanes.as_ref().and_then(|z| z.base);
        let witnesses = self.mca.iter().chain(base.as_ref().map(|base| &base.1));
        out.extend(witnesses.flat_map(|&(m, big_d, b)| [m, big_d, b]));
        out.extend(self.sites().chain([self.gq]).map(u64::from));
        out
    }

    /// Checks that the level's sizes are defined (`0 < c < d <= 32`, `k <= 8`, one fold
    /// bit per lane), that every grinding site is priced (`gq` and each fold bit at most
    /// `MAX_BITS`), that `Q` is the domain size `n` when the level opens every position
    /// and in `1..n` otherwise (the ledgers' only query bound), that `A0 < n`, and that it
    /// records exactly the state its kind carries: a Johnson level samples positions and
    /// has `A0` and one witness per round, and an exact level opens every position. A
    /// private level's lanes must be the layout of their carry at its `Q`. Every other
    /// level computation assumes this.
    pub fn well_formed(&self) -> Result<(), String> {
        let k = self.k as usize;
        if !(self.k <= 8 && 0 < self.c && self.c < self.d && self.d <= 32 && self.gf.len() == k) {
            return Err(format!("level shape {self:?}"));
        }
        if self.gq > MAX_BITS || self.gf.iter().any(|&g| g > MAX_BITS) {
            return Err(format!("grinding bits above {MAX_BITS} at {self:?}"));
        }
        let n = self.n();
        if !(if self.all {
            self.q == n
        } else {
            0 < self.q && self.q < n
        }) {
            return Err(format!("query count of {self:?}"));
        }
        if self.a0.is_some_and(|a0| a0 >= n) {
            return Err(format!("A0 out of range at {self:?}"));
        }
        if let Some(lanes) = &self.lanes {
            if !lanes.laid_out(self.k, self.c, self.q) {
                return Err(format!("private lanes of {self:?}"));
            }
        }
        let (a0, mca) = (self.a0.is_some(), self.mca.len());
        let state = match self.kind {
            LevelKind::Johnson => a0 && !self.all && mca == k,
            LevelKind::Exact => !a0 && self.all && mca == 0,
            LevelKind::Static0 => !a0 && mca == 0,
        };
        if state {
            Ok(())
        } else {
            Err(format!("{} level state {self:?}", self.kind.name()))
        }
    }

    /// The largest agreement of a word the positions phase must reject.
    pub fn far_agreement(&self) -> Option<u64> {
        far_agreement(self.kind, self.k, self.c, self.a0, self.lanes.as_ref())
    }

    /// `ell_i`: the tuples of degree at most `D + k - 1` with agreement at least `A0` with
    /// the level's word; their projected messages are the level's candidates.
    #[expect(
        clippy::expect_used,
        reason = "a Johnson level records A0 with A0^2 > n (D + k - 1)"
    )]
    pub fn entry_list(&self) -> u64 {
        match self.kind {
            LevelKind::Johnson => johnson(
                self.n(),
                final_degree(self.k, self.length()),
                self.a0.expect("Johnson A0"),
            )
            .expect("A0^2 > n (D + k - 1)"),
            _ => 1,
        }
    }
}

/// A level with its bytes and grinding, without its entry phases.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Body {
    pub level: Level,
    pub seconds: Seconds,
    pub qbytes: u64,
    pub bytes: Bytes,
}

/// One fold round: its exact error, grinding bits and interpolation witness.
#[derive(Clone, Debug)]
pub struct FoldRow {
    pub error: Dyadic,
    pub bits: u32,
    pub witness: Option<Witness>,
}

/// The degree bound of a Johnson level's folds and lists: `D + k - 1` for lanes of `D`
/// coefficients.
pub fn final_degree(k: u32, length: u64) -> u64 {
    length + u64::from(k) - 1
}

/// The fold rounds of a level with lanes of `length` coefficients. Round `j` draws
/// `(a_j, b_j)`. Every round of a Johnson level is analysed at the level's final degree
/// `D + k - 1`, and round `j`'s candidates have agreement `A0 + j + 1`. With
/// `witnesses = None` a Johnson round searches for its witness; otherwise round `j` uses
/// `witnesses[j]`.
pub fn fold_rows(
    k: u32,
    length: u64,
    d: u32,
    a0: Option<u64>,
    kind: LevelKind,
    witnesses: Option<&[Witness]>,
) -> Option<Vec<FoldRow>> {
    let n = 1_u64 << d;
    let mut rows = Vec::with_capacity(k as usize);
    for j in 0..u64::from(k) {
        let (error, witness) = match kind {
            LevelKind::Johnson => {
                let (degree, agree) = (final_degree(k, length), a0? + j + 1);
                let mca = match witnesses {
                    None => affine_mca(n, degree, agree),
                    Some(w) => {
                        let (m, big_d, b) = *w.get(j as usize)?;
                        affine_mca_at(n, degree, agree, m, big_d, b)
                    }
                }?;
                let parent = johnson(n, degree, agree - 1)?;
                (
                    affine_error(&mca.error, parent),
                    Some((mca.m, mca.big_d, mca.b)),
                )
            }
            // Exact and static fold rounds: the scalar fold (b = 0); max(2 residual, 1 bad a) = 2.
            LevelKind::Exact | LevelKind::Static0 => (Dyadic::units(2u32), None),
        };
        let bits = bits_for(&error);
        if bits > MAX_BITS {
            return None;
        }
        rows.push(FoldRow {
            error,
            bits,
            witness,
        });
    }
    Some(rows)
}

/// The affine base check of a last private level with lanes of `length` coefficients:
/// Theorem 4.10 at degree `D` and agreement `A0 + k + 1` with the residuals of an ordinary
/// level, conditioned on the allowed pairs `U_star`.
pub fn base_row(k: u32, length: u64, d: u32, a0: u64, witness: Option<Witness>) -> Option<FoldRow> {
    let (n, agree) = (1_u64 << d, a0 + u64::from(k) + 1);
    let mca = match witness {
        None => affine_mca(n, length, agree),
        Some((m, big_d, b)) => affine_mca_at(n, length, agree, m, big_d, b),
    }?;
    let list = johnson(n, length, agree - 1)?;
    let error = affine_error(&mca.error, list);
    // Scale by q^2 / |U_star|, rounded up.
    let q = BigUint::from(1_u8) << FIELD_BITS;
    let support = (&q - 1_u8) * (&q - 1_u8 - base_forbidden(k, length, d));
    let scaled = (error.num() * &q * &q).div_ceil(&support);
    let error = Dyadic::new(scaled, error.exp());
    let bits = bits_for(&error);
    (bits <= MAX_BITS).then_some(FoldRow {
        error,
        bits,
        witness: Some((mca.m, mca.big_d, mca.b)),
    })
}

/// An affine round's error: `mca` plus `1 + 2 list` units for the exceptional line
/// `1 + a = 0` and the residuals of a list of `list` elements.
fn affine_error(mca: &Dyadic, list: u64) -> Dyadic {
    mca + &Dyadic::units(1 + 2 * list)
}

/// `X`: `|U_star| >= (q - 1)(q - 1 - X)` for `b != 0`, `a != 1` and `a / b` outside a union
/// of at most `X = 2^ceil(log2 D) + n + k` points.
pub fn base_forbidden(k: u32, length: u64, d: u32) -> u64 {
    length.next_power_of_two() + (1 << d) + u64::from(k)
}

fn far_agreement(
    kind: LevelKind,
    k: u32,
    c: u32,
    a0: Option<u64>,
    lanes: Option<&Lanes>,
) -> Option<u64> {
    match kind {
        LevelKind::Johnson => {
            Some(a0? + u64::from(k) - 1 + u64::from(lanes.is_some_and(|z| z.last)))
        }
        // The scalar fold keeps degree below K.
        LevelKind::Static0 => Some((1 << c) - 1),
        LevelKind::Exact => None,
    }
}

/// A level's bytes and grinding, or `None` when a hypothesis or a site bound fails.
/// `rows` are the level's fold rounds from [`fold_rows`]. A private level must draw the
/// `Q` its lanes were laid out for; it sends one mask claim, and the last one also prices
/// its base pair at its recorded witness or a searched one and sends
/// `m*, mu_star, e_star, h_star` in place of the `K`-field final message.
#[expect(
    clippy::too_many_arguments,
    reason = "the recorded decisions of a level"
)]
fn body_from_rows(
    k: u32,
    c: u32,
    d: u32,
    a0: Option<u64>,
    kind: LevelKind,
    gq: u32,
    rows: &[FoldRow],
    mut lanes: Option<Lanes>,
) -> Option<Body> {
    let n = 1_u64 << d;
    let (q, all, gq) = if kind == LevelKind::Exact {
        if n >= 1 << 32 {
            return None;
        }
        (n, true, 0)
    } else {
        let q = query_count(d, far_agreement(kind, k, c, a0, lanes.as_ref())?, gq);
        if q >= n && kind == LevelKind::Static0 {
            // Small static domains: open every position.
            (n, true, 0)
        } else if q >= n {
            return None;
        } else {
            (q, false, gq)
        }
    };
    let wire = Wire::of(lanes.is_some());
    let qbytes = query_bytes(d, k, q, all);
    let mut seconds = rows
        .iter()
        .map(|r| Seconds::grinding(r.bits))
        .sum::<Seconds>()
        + Seconds::grinding(gq);
    let mut nonces = rows.iter().map(|r| wire.nonce(r.bits)).sum::<Bytes>() + wire.nonce(gq);
    // An affine fold round sends two extra elements (e_0, e_1) and one overflow coefficient.
    let mut extra = if kind == LevelKind::Johnson {
        48 * u64::from(k)
    } else {
        0
    };
    if let Some(lanes) = lanes.as_mut() {
        if !lanes.laid_out(k, c, q) {
            return None;
        }
        extra += 16;
        if lanes.last {
            let row = base_row(k, lanes.len, d, a0?, lanes.base.map(|base| base.1))?;
            extra += 16 * (lanes.len - (1 << c) + 3);
            seconds += Seconds::grinding(row.bits);
            nonces += wire.nonce(row.bits);
            lanes.base = Some((row.bits, row.witness?));
        }
    }
    Some(Body {
        level: Level {
            kind,
            k,
            c,
            d,
            a0,
            gq,
            q,
            all,
            gf: rows.iter().map(|r| r.bits).collect(),
            mca: rows.iter().filter_map(|r| r.witness).collect(),
            lanes,
        },
        seconds,
        qbytes,
        bytes: wire.path(d, k, q, all) + Bytes::whole(extra) + nonces,
    })
}

/// A Johnson fold round and the overflow need the folded degree `D + k - 1` below `n - 1`,
/// the overflow shortcut `X_{K+t} = W_c X_t` needs every overflow offset `t < k` below
/// `K`, and the sample evaluator takes the flat indices below `N = l K + carry`.
fn johnson_shape(k: u32, c: u32, d: u32, length: u64, carry: u64) -> bool {
    let (n, big_k) = (1_u64 << d, 1_u64 << c);
    length + u64::from(k) < n
        && u64::from(k) <= big_k
        && usize::try_from(carry).is_ok_and(|carry| prefix_fits(k as usize, c as usize, carry))
}

/// The level of recorded decisions, rebuilt with its recorded interpolation witnesses.
#[expect(
    clippy::too_many_arguments,
    reason = "the recorded decisions of a level"
)]
pub fn level_body(
    k: u32,
    c: u32,
    d: u32,
    a0: Option<u64>,
    kind: LevelKind,
    gq: u32,
    witnesses: Option<&[Witness]>,
    lanes: Option<Lanes>,
) -> Option<Body> {
    let (length, carry) = lanes
        .as_ref()
        .map_or((1 << c, 0), |lanes| (lanes.len, lanes.carry));
    if kind == LevelKind::Johnson && !johnson_shape(k, c, d, length, carry) {
        return None;
    }
    let rows = fold_rows(k, length, d, a0, kind, witnesses)?;
    body_from_rows(k, c, d, a0, kind, gq, &rows, lanes)
}

/// The private levels at `A0 = isqrt(n (D + k)) + lift`: every simultaneous solution of
/// the layout (`Q` sets the seed rows and so `D`), `A0` and the position count at the far
/// agreement with `Q* <= Q <= 2 Q*`, where `Q*` is the least one. The count is
/// nondecreasing in `Q`, so iterating it from `Q = 1` either reaches `Q*` or leaves the
/// domain, which shows that no solution exists.
fn private_levels(
    k: u32,
    c: u32,
    d: u32,
    (carry, last): (u64, bool),
    lift: u64,
    gq: u32,
) -> Vec<Body> {
    let n = 1_u64 << d;
    let count = |q: u64| {
        let lanes = Lanes::new(k, c, carry, q, last)?;
        let a0 = grid_a0(n, lanes.len, k, lift)?;
        let far = far_agreement(LevelKind::Johnson, k, c, Some(a0), Some(&lanes))?;
        (far + 1 < n).then(|| (query_count(d, far, gq), lanes, a0))
    };
    let mut q = 1;
    loop {
        match count(q) {
            Some((next, ..)) if next > q => q = next,
            Some(_) => break,
            None => return Vec::new(),
        }
    }
    let (mut out, top) = (Vec::new(), 2 * q);
    while q <= top {
        let Some((next, lanes, a0)) = count(q) else {
            break;
        };
        if next == q {
            out.extend(level_body(
                k,
                c,
                d,
                Some(a0),
                LevelKind::Johnson,
                gq,
                None,
                Some(lanes),
            ));
        }
        q = next.max(q + 1);
    }
    out
}

/// `A0 = isqrt(n (D + k)) + lift` of the agreement grid.
fn grid_a0(n: u64, length: u64, k: u32, lift: u64) -> Option<u64> {
    let length = u128::from(length.checked_add(u64::from(k))?);
    (isqrt(u128::from(n) * length) as u64).checked_add(lift)
}

/// The agreement grid `eta`: `i/3200 (i < 8)`, `i/400 (i <= 40)`, `i/100 (11 <= i <= 20)`,
/// ascending.
fn etas() -> &'static [(u64, u64)] {
    static ETAS: OnceLock<Vec<(u64, u64)>> = OnceLock::new();
    ETAS.get_or_init(|| {
        let mut out: Vec<(u64, u64)> = (1..8)
            .map(|i| (i, 3200))
            .chain((1..=40).map(|i| (i, 400)))
            .chain((11..=20).map(|i| (i, 100)))
            .collect();
        out.sort_by(|a, b| (a.0 * b.1).cmp(&(b.0 * a.1)));
        out.dedup_by(|a, b| a.0 * b.1 == b.0 * a.1);
        out
    })
}

/// Every candidate level of geometry `(k, c, d)` with kinds `kinds`, in the ledger's order.
/// `private` gives the carried fields and whether the level is last for a private level,
/// which is always Johnson.
pub fn level_options(
    k: u32,
    c: u32,
    d: u32,
    kinds: Kinds,
    private: Option<(u64, bool)>,
) -> Vec<Arc<Body>> {
    let n = 1_u64 << d;
    let mut out = Vec::new();
    for &kind in kinds.kinds() {
        match kind {
            LevelKind::Exact => out.extend(level_body(k, c, d, None, kind, 0, None, None)),
            LevelKind::Static0 => {
                for gq in 0..=DEFAULT_MAX_BITS {
                    out.extend(level_body(k, c, d, None, kind, gq, None, None));
                }
            }
            LevelKind::Johnson => {
                if private.is_none() && !johnson_shape(k, c, d, 1 << c, 0) {
                    continue;
                }
                let mut seen = Vec::new();
                for &(num, den) in etas() {
                    let lift =
                        1.max((u128::from(num) * u128::from(n)).div_ceil(u128::from(den)) as u64);
                    if let Some(private) = private {
                        for gq in 0..=DEFAULT_MAX_BITS {
                            for body in private_levels(k, c, d, private, lift, gq) {
                                let key = (body.level.a0, body.level.q, gq);
                                if !seen.contains(&key) {
                                    seen.push(key);
                                    out.push(body);
                                }
                            }
                        }
                        continue;
                    }
                    let Some(a0) = grid_a0(n, 1 << c, k, lift) else {
                        continue;
                    };
                    if seen.contains(&(Some(a0), 0, 0)) || a0 + u64::from(k) >= n {
                        continue;
                    }
                    seen.push((Some(a0), 0, 0));
                    let Some(rows) = fold_rows(k, 1 << c, d, Some(a0), kind, None) else {
                        continue;
                    };
                    for gq in 0..=DEFAULT_MAX_BITS {
                        out.extend(body_from_rows(k, c, d, Some(a0), kind, gq, &rows, None));
                    }
                }
            }
        }
    }
    out.into_iter().map(Arc::new).collect()
}

#[cfg(test)]
#[expect(clippy::unwrap_used, reason = "tests")]
mod tests {
    use super::{base_row, Lanes, Level, LevelKind};

    // keep: (c) the lane layout reproduces the recertification controls of specs/zk-whir.md
    #[test]
    fn lanes_match_the_recertification_controls() {
        // (k, c, carry, Q, last) and the control's (p, r, E): log T = 20 ordinary and with
        // 8,192 carried fields, and the last levels at 22 and 24.
        let controls = [
            ((5, 16, 922, 228, false), (16, 240, 496)),
            ((5, 11, 496, 59, false), (16, 64, 192)),
            ((3, 8, 192, 54, true), (32, 60, 124)),
            ((5, 16, 8192, 230, false), (16, 240, 752)),
            ((5, 11, 752, 59, false), (16, 64, 192)),
            ((4, 9, 192, 41, true), (32, 48, 112)),
            ((4, 7, 108, 34, true), (32, 40, 104)),
        ];
        for ((k, c, carry, q, last), expected) in controls {
            let lanes = Lanes::new(k, c, carry, q, last).unwrap();
            assert_eq!((lanes.p, lanes.r, lanes.len - (1 << c)), expected);
        }
    }

    // keep: (c) the base case reproduces the base bits of the control table of specs/zk-whir.md
    #[test]
    fn base_bits_match_the_controls() {
        // (k, D, d, A0) of the last control level at log T = 20, 22 and 24.
        let controls = [(3, 380, 13, 1853), (4, 624, 15, 4700), (4, 232, 15, 3026)];
        let bits = controls.map(|(k, big_d, d, a0)| base_row(k, big_d, d, a0, None).unwrap().bits);
        assert_eq!(bits, [7, 8, 8]);
    }

    // keep: (e) a forged carry whose layout overflows u64 is refused in release builds
    #[test]
    fn forged_carries_are_refused() {
        let level = |lanes: Lanes| Level {
            kind: LevelKind::Johnson,
            k: 5,
            c: 16,
            d: 17,
            a0: Some(93240),
            gq: 0,
            q: 228,
            all: false,
            gf: vec![0; 5],
            mca: vec![(0, 0, 0); 5],
            lanes: Some(lanes),
        };
        let honest = Lanes::new(5, 16, 922, 228, false).unwrap();
        assert!(level(honest.clone()).well_formed().is_ok());
        let wrapped = Lanes {
            carry: u64::MAX - 1,
            a_used: 0,
            m: 1 << 16,
            ..honest
        };
        let empty = Lanes::new(5, 16, 0, 228, false).unwrap();
        for forged in [
            wrapped,
            Lanes {
                carry: u64::MAX,
                ..empty
            },
        ] {
            assert!(level(forged).well_formed().is_err());
        }
    }
}
