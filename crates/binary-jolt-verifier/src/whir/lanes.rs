//! Lane dimensions of a level's code and the layout law of a private code
//! (`specs/zk-whir.md`, "Lane geometry and encoding").

use super::code::Domain;
use super::error::{try_vec, WhirError, WhirPart};
use super::mask::MaskWeight;
use super::params::{shrinks, Level, LevelKind, Queries};
use crate::grinding::GrindBits;
use binary_jolt_arith::layout::{chunk_counts, MAX_LOG_K_BYTECODE, MAX_LOG_K_RAM};

/// What each level's lanes hold besides their messages, and on which domain.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Lanes {
    /// Each lane holds its `2^c` message coefficients, on the clear domain.
    #[default]
    Clear,
    /// A synthetic code for encoder and opening fixtures: lanes on the shifted
    /// domain without the layout law.
    #[cfg(any(test, feature = "test-utils"))]
    Shifted,
    /// A private code: level 0's lanes carry `carry` public fields after their
    /// main rows, and every level's `D` follows from the layout law. `entry`
    /// is the difficulty of level 0's entry site, after its mask claim, `base`
    /// that of the last level's base site, and `finalizer` those of level 0's
    /// finalizer sites.
    Private {
        carry: usize,
        entry: Option<GrindBits>,
        base: Option<GrindBits>,
        finalizer: FinalizerSites,
    },
}

/// The difficulties of a private level 0's finalizer sites before the bridge
/// (`specs/zk-whir.md`, "Opening event order", steps 1 and 2): the point of
/// the padding run in whole cells and of the run in one cell's bits, the
/// joint weights and `δ`. A zero-bit site carries no nonce.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct FinalizerSites {
    pub cells: Option<GrindBits>,
    pub bits: Option<GrindBits>,
    pub joint: Option<GrindBits>,
    pub delta: Option<GrindBits>,
}

impl FinalizerSites {
    /// The difficulty of the site of `run`'s point.
    pub fn padding(&self, run: &PaddingRun) -> Option<GrindBits> {
        if run.bits {
            self.bits
        } else {
            self.cells
        }
    }
}

/// The bytecode exponent `n_bc` at which the private trace rows price the shape stream:
/// every admitted `n_bc` fills the same shape cells with the same padding sites, and
/// `n_bc = 1` leaves the longest padding-bit run.
pub const PRICED_BYTECODE_EXPONENT: usize = 1;

/// The fields of the private packing message: `U_0, …, U_127` and `A`.
pub const PACKING_FIELDS: usize = 129;

/// A nonempty padding run of a one-sheet private trace (`specs/zk-whir.md`, "Physical
/// padding"): `len` whole cells from cell `start`, or, when `bits`, `len` bits of one
/// cell from the absolute bit `start`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PaddingRun {
    pub bits: bool,
    pub start: u64,
    pub len: u64,
}

impl PaddingRun {
    /// `h = ceil(log2 len)`, the draws of the run's point. A run of one takes none.
    pub fn draws(&self) -> u32 {
        self.len.saturating_sub(1).bit_width()
    }
}

/// The nonempty padding runs of a one-sheet private trace of `2^t` cycles at a level 0
/// of `mu` variables whose shape stream of `stream_bits` bits starts at cell `2^mu`, in
/// increasing bit address: the whole cells `[C, 2^mu)` after the clear prefix of
/// `C = 2^(t + 1)` cells, then the unused high bits of the stream's last cell.
pub fn padding_runs(t: u32, mu: u32, stream_bits: u64) -> Option<Vec<PaddingRun>> {
    let (clear, main) = (1u64.checked_shl(t.checked_add(1)?)?, 1u64.checked_shl(mu)?);
    let cells = PaddingRun {
        bits: false,
        start: clear,
        len: main.checked_sub(clear)?,
    };
    let bits = PaddingRun {
        bits: true,
        start: main.checked_mul(128)?.checked_add(stream_bits)?,
        len: (128 - stream_bits % 128) % 128,
    };
    let runs = [cells, bits].into_iter().filter(|run| run.len > 0);
    Some(runs.collect())
}

impl Lanes {
    pub fn domain(self) -> Domain {
        match self {
            Lanes::Clear => Domain::Clear,
            #[cfg(any(test, feature = "test-utils"))]
            Lanes::Shifted => Domain::Shifted,
            Lanes::Private { .. } => Domain::Shifted,
        }
    }
}

/// The rows of one private lane: the `K` main rows, `carry` fields spread
/// over the `A_used` rows from row `K`, `p` mask rows at `M` and `r` seed rows
/// at `B`, so the lane holds `D = B + r` coefficients.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LaneRows {
    pub a_used: usize,
    pub m: usize,
    pub p: usize,
    pub b: usize,
    pub r: usize,
    /// `D`.
    pub coefficients: usize,
}

impl LaneRows {
    /// The layout law of `2^k` lanes of `2^c` main rows with `q` position
    /// draws: `A_used = ⌈(carry + 2)/l⌉`, `r = up(q + [last] + k,
    /// pow2ceil(k))`, and the mask block and seed start of an ordinary or a
    /// last level. `None` when an extent overflows.
    pub fn new(k: usize, c: usize, carry: usize, q: usize, last: bool) -> Option<Self> {
        let l = 1usize.checked_shl(u32::try_from(k).ok()?)?;
        let a_used = carry.checked_add(2)?.div_ceil(l);
        let main = 1usize
            .checked_shl(u32::try_from(c).ok()?)?
            .checked_add(a_used)?;
        let r = q
            .checked_add(usize::from(last))?
            .checked_add(k)?
            .checked_next_multiple_of(k.checked_next_power_of_two()?)?;
        let rk = r.checked_add(k)?;
        let (m, p, b) = if last {
            let h = rk
                .max(k.checked_add(2)?.checked_mul(4)?)
                .checked_next_power_of_two()?;
            let b = main.checked_add(h / 2)?.checked_next_multiple_of(h)?;
            (b.checked_sub(h / 2)?, h / 2, b)
        } else {
            let p = k
                .checked_add(1)?
                .checked_mul(2)?
                .checked_next_power_of_two()?;
            let m = main.checked_next_multiple_of(p.checked_mul(2)?)?;
            let b = m
                .checked_add(p)?
                .checked_next_multiple_of(rk.checked_next_power_of_two()?)?;
            (m, p, b)
        };
        Some(Self {
            a_used,
            m,
            p,
            b,
            r,
            coefficients: b.checked_add(r)?,
        })
    }
}

/// `μ` of the version-1 private single trace at `log_T`: the `t_enc + 1` variables of
/// the cutoff `t_enc = max(log_T, 16)` (`specs/zk-whir.md`, "Version 1 trace cutoff").
pub const fn private_trace_mu(log_T: u32) -> u32 {
    if log_T > 16 {
        log_T + 1
    } else {
        17
    }
}

/// The pads and intermediate slots `G + I` of the public RV64I front's plan at `log_T`
/// and the given bytecode and RAM exponents, or `None` when no chunk layout admits the
/// pair (`specs/zk-whir.md`, "Ordinary layout").
pub fn front_pads(log_T: u32, log_K_bytecode: usize, log_K_ram: usize) -> Option<u64> {
    let (d_bytecode, d_ram) = chunk_counts(log_K_bytecode, log_K_ram)?;
    let wide = |x: usize| u64::try_from(x).ok();
    let (b, a) = (wide(log_K_bytecode)?, wide(log_K_ram)?);
    let (d_b, d_a) = (wide(d_bytecode)?, wide(d_ram)?);
    let degree = 3.max(d_b + 1).max(d_a + 1);
    let pads = (15 + degree) * u64::from(log_T) + 3 * a + 5 * b + 410;
    Some(pads + 17 + b.saturating_sub(2) + 5 * d_b.saturating_sub(2) + 2 * d_a.saturating_sub(2))
}

/// `W`, the shape bits of a public Single without advice or reserved classes: the
/// endpoint `f, h` of `64 + n_bc` bits and the halt-stall column `p` of `2^log_T` bits
/// (`specs/zk-whir.md`, "Ordinary layout"). Its integer stream is empty.
pub fn single_shape_bits(log_T: u32, n_bc: usize) -> Option<u64> {
    1u64.checked_shl(log_T)?
        .checked_add(64)?
        .checked_add(u64::try_from(n_bc).ok()?)
}

/// The public fields a version-1 public private single carries at level 0: the shape
/// cells of its `shape_bits` shape bits, the [`front_pads`] at the largest bytecode and
/// RAM exponents that descriptor validation admits, an assumed allowance of 70 residual
/// cells and the 129 bridge fields (`specs/zk-whir.md`, "Ordinary layout"). A smaller
/// program zero-fills the pads it does not use.
pub fn private_carry(log_T: u32, shape_bits: u64) -> Option<u64> {
    let pads = front_pads(log_T, MAX_LOG_K_BYTECODE, MAX_LOG_K_RAM)?;
    shape_bits.div_ceil(128).checked_add(pads + 70 + 129)
}

/// [`private_carry`] at the [`single_shape_bits`] of a public RV64I trace with bytecode
/// exponent [`PRICED_BYTECODE_EXPONENT`].
pub fn private_trace_carry(log_T: u32) -> Option<u64> {
    private_carry(log_T, single_shape_bits(log_T, PRICED_BYTECODE_EXPONENT)?)
}

/// `pow2ceil(D)`: the span a transform zero-extends a lane of `D`
/// coefficients to, or `None` when it overflows.
pub fn transform_span(coefficients: usize) -> Option<usize> {
    coefficients.checked_next_power_of_two()
}

/// Whether the sampled flat indices `t < N = l·K + carry` fit the sample
/// evaluator's 33 variables.
pub fn prefix_fits(k: usize, c: usize, carry: usize) -> bool {
    sampled_prefix(k, c, carry).is_some()
}

/// `N = l·K + carry` of a level whose samples weigh the flat coefficients
/// `t < N`, at most `2^33`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SamplePrefix(u64);

impl SamplePrefix {
    /// `N`.
    pub fn get(self) -> u64 {
        self.0
    }
}

/// `N = l·K + carry` when it fits the sample evaluator's 33 variables.
fn sampled_prefix(k: usize, c: usize, carry: usize) -> Option<SamplePrefix> {
    let sampled = k
        .checked_add(c)
        .and_then(|bits| u32::try_from(bits).ok())
        .and_then(|bits| 1u64.checked_shl(bits))?;
    sampled
        .checked_add(u64::try_from(carry).ok()?)
        .filter(|&prefix| prefix <= 1 << 33)
        .map(SamplePrefix)
}

/// One private level's code: `l = 2^k` lanes of `D` coefficients each, of
/// which the first `K = 2^c` are the message, evaluated at the `n = 2^d`
/// points of the shifted domain.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LaneDimensions {
    message: usize,
    carry: usize,
    prefix: SamplePrefix,
    rows: LaneRows,
    values: usize,
    span_log: usize,
    mask: MaskWeight,
}

impl LaneDimensions {
    /// Every level's dimensions under a level-0 `carry`, each later level
    /// carrying the previous level's `E`, after the layout checks. Level 0
    /// keeps the initial lane cap, and each later level continues the chain
    /// `c_i + k_i = c_(i−1)` and shrinks.
    pub(crate) fn private(levels: &[Level], carry: usize) -> Result<Vec<Self>, WhirError> {
        let mut out = try_vec(WhirPart::Levels, levels.len())?;
        Self::chain(levels, carry, |lanes| out.push(lanes))?;
        Ok(out)
    }

    /// Level `i`'s dimensions in [`Self::private`]'s checked chain, without
    /// allocating.
    pub(crate) fn private_level(
        levels: &[Level],
        carry: usize,
        i: usize,
    ) -> Result<Self, WhirError> {
        let mut found = None;
        let mut j = 0;
        Self::chain(levels, carry, |lanes| {
            if j == i {
                found = Some(lanes);
            }
            j += 1;
        })?;
        found.ok_or(WhirError::InvalidSchedule { level: i })
    }

    /// Visits every level's dimensions in order after its layout checks.
    fn chain(levels: &[Level], carry: usize, mut visit: impl FnMut(Self)) -> Result<(), WhirError> {
        if levels.is_empty() {
            return Err(WhirError::InvalidSchedule { level: 0 });
        }
        let mut carry = carry;
        let mut previous: Option<&Level> = None;
        for (i, level) in levels.iter().enumerate() {
            let follows = previous.map_or(level.initial_lanes().is_ok(), |prev| {
                shrinks((prev.d, prev.k), (level.d, level.k))
                    && level.c.checked_add(level.k) == Some(prev.c)
            });
            let lanes = follows
                .then(|| Self::laid_out(level, carry, i + 1 == levels.len()))
                .flatten()
                .ok_or(WhirError::InvalidSchedule { level: i })?;
            carry = lanes.extra();
            previous = Some(level);
            visit(lanes);
        }
        Ok(())
    }

    /// The level's [`LaneRows`] when it folds `3 ≤ k ≤ min(8, K)` variables
    /// with `c ≥ 2` at a Johnson level, samples `0 < Q < n` positions, and
    /// `D + k < n`, with `pow2ceil(k)` dividing `D` and the prefix bound
    /// ([`prefix_fits`]). `D < n` makes the transform span fit `n`.
    fn laid_out(level: &Level, carry: usize, last: bool) -> Option<Self> {
        let (k, c, d) = (level.k, level.c, level.d);
        let Queries::Count(q) = level.queries else {
            return None;
        };
        let rows = LaneRows::new(k, c, carry, usize::try_from(q).ok()?, last)?;
        let coefficients = rows.coefficients;
        let n = u32::try_from(d).ok().and_then(|d| 1u64.checked_shl(d))?;
        let fits = (3..=8).contains(&k)
            && c >= 2
            && k <= 1 << c.min(3)
            && level.kind == LevelKind::Johnson
            && 0 < q
            && u64::from(q) < n
            && d <= 32
            && u64::try_from(coefficients).is_ok_and(|len| len.saturating_add(k as u64) < n)
            && coefficients.is_multiple_of(k.next_power_of_two());
        fits.then_some(Self {
            message: 1usize.checked_shl(u32::try_from(c).ok()?)?,
            carry,
            prefix: sampled_prefix(k, c, carry)?,
            rows,
            values: 1usize
                .checked_shl(u32::try_from(k).ok()?)?
                .checked_mul(coefficients)?,
            span_log: transform_span(coefficients)?.ilog2() as usize,
            mask: MaskWeight::new(k, rows.m, rows.p, last)?,
        })
    }

    /// The public fields after the main rows: level 0's carry, then the
    /// previous level's `E`.
    pub fn carry(&self) -> usize {
        self.carry
    }

    /// `N = l·K + carry`: the flat coefficients the level's samples weigh.
    pub fn prefix(&self) -> SamplePrefix {
        self.prefix
    }

    /// `D`.
    pub fn coefficients(&self) -> usize {
        self.rows.coefficients
    }

    /// The level's row layout.
    pub fn rows(&self) -> LaneRows {
        self.rows
    }

    /// `l·D`, the level's coefficients over all its lanes.
    pub fn values(&self) -> usize {
        self.values
    }

    /// `E = D − K`, the coefficients past the message in each lane.
    pub fn extra(&self) -> usize {
        self.coefficients().saturating_sub(self.message)
    }

    /// The weight `ω` of the level's mask claim.
    pub fn mask(&self) -> &MaskWeight {
        &self.mask
    }

    /// `log2 pow2ceil(D)`, the transform span of the level's lanes.
    pub fn transform_log(&self) -> usize {
        self.span_log
    }
}
