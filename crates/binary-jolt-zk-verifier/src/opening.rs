//! The finalizer and the packing reduction of a private trace opening
//! (`specs/zk-whir.md`, "Checked equations and packing" and "Opening event
//! order", steps 1 and 2), the one program of the prover and the verifier.
//!
//! [`submit`] turns the residual's [`Opening`], whose stage obligations each
//! name their trace read, and the physical padding of level 0 into one ordered
//! list of equations `⟨R, bits⟩ + ⟨N, cells⟩ = target`, binds the targets and
//! draws one weight per equation. [`Joint::pack`] binds the packing messages
//! and draws `δ`, [`Packing::bind`] binds the square response, and
//! [`Packed::claim`] gives the weight vector on level 0 and the target `σ`
//! that the private opening proves from `η`. Each positive finalizer site
//! takes its nonce from the caller just before its draw.

#![expect(
    non_snake_case,
    reason = "protocol dimensions retain their mathematical names"
)]

use crate::residual::{Equation, Opening};
use binary_jolt_verifier::advice::MIN_LOG_WORDS;
use binary_jolt_verifier::domain::TraceRead;
use binary_jolt_verifier::error::BinaryJoltVerifierError;
use binary_jolt_verifier::grinding::GrindBits;
use binary_jolt_verifier::points::eq_index;
use binary_jolt_verifier::statement::PointerCells;
use binary_jolt_verifier::transcript::{absorb_new, absorb_tag, SessionTranscript};
use binary_jolt_verifier::whir::lanes::{
    advice_padding_runs, classes_start, padding_runs, single_shape_bits, FinalizerSites, PaddingRun,
};
use binary_jolt_verifier::whir::params::Schedule;
use binary_jolt_zk_common::residual::eq_table;
use binary_jolt_zk_common::rows::ObligationId;
use binary_jolt_zk_common::{AffineRow, PadIndex, ResidualVar, F128};
use std::sync::Arc;
use thiserror::Error;

#[cfg(test)]
#[expect(
    clippy::unwrap_used,
    clippy::indexing_slicing,
    reason = "a panic fails the test"
)]
mod tests;

const BITS: usize = 128;
const ZERO: F128 = F128::from_raw(0);
const ONE: F128 = F128::from_raw(1);

/// The bridge cells `t_1, …, t_127, r_b, b_b = r_b²` of a packing source.
pub const BRIDGE_CELLS: usize = BITS + 1;

#[derive(Debug, Error)]
pub enum OpeningError {
    #[error("the opening's equations differ from the plan's obligations and the residual suffix")]
    Order,
    #[error("a read has {0} column coordinates or weights, not 8 or 256")]
    Column(usize),
    #[error("a read has a {0}-variable row point, off the clear span or its static face")]
    Row(usize),
    #[error("a finalizer nonce misses its site's difficulty")]
    Grind,
    #[error("an equation names {0:?}, which is not a pad or a residual cell")]
    Coordinate(ResidualVar),
    #[error("a committed key's static table has {0} variables, below a join's 5")]
    StaticWidth(usize),
    #[error("the trace's level 0 folds {0} variables, not the static table's 3")]
    TraceWidth(usize),
    #[error("the private coordinates overrun the trace schedule")]
    Layout,
    #[error("level 0 carries {needed} fields, and the trace schedule carries {carry}")]
    Carry { needed: usize, carry: usize },
    #[error("packing message {0} has nonzero trace")]
    Trace(usize),
    #[error(transparent)]
    Transcript(#[from] BinaryJoltVerifierError),
}

/// The bits of the shape stream of a Single at `log_T` whose bytecode has
/// exponent `n_bc` and whose genesis has advice capacity `A` bytes: the
/// [`single_shape_bits`], then on an advised genesis the prefix column `z` of
/// `A` bits after the Classes range.
fn shape_bits(log_T: u32, n_bc: usize, A: u64) -> Option<u64> {
    single_shape_bits(log_T, n_bc)?.checked_add(A)
}

/// The cells of the shape stream of [`shape_bits`] followed by `integer` pad
/// bits (`specs/zk-whir.md`, "Public layout and one offset function").
pub fn shape_cells(log_T: u32, n_bc: usize, A: u64, integer: u64) -> Option<usize> {
    let bits = shape_bits(log_T, n_bc, A)?.checked_add(integer)?;
    usize::try_from(bits.div_ceil(BITS as u64)).ok()
}

/// Where level 0 of a private trace holds what the opening weighs: `main`
/// cells, of which the clear trace of `2^t` cycles on each of its `2^sheets`
/// sheets fills the first `2^(t + sheets + 1)`, then the carried fields, which
/// are the shape cells of `shape_bits` bits whose Classes range starts at bit
/// `classes` and the `integer` pad bits after them, the
/// `private` pads and residual cells from `pads` on, and the bridge, all below
/// `prefix`; the `statics` cells of a joined static table after `prefix`; the
/// cells of an advised genesis's advice source of `advice` bytes after those;
/// and the finalizer's sites.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Coordinates {
    t: u32,
    sheets: u32,
    main: usize,
    shape_bits: u64,
    classes: u64,
    integer: u64,
    pads: usize,
    private: usize,
    prefix: usize,
    statics: usize,
    advice: u64,
    sites: FinalizerSites,
}

impl Coordinates {
    /// The coordinates of a Single at `log_T` on `2^sheets` committed sheets,
    /// with bytecode exponent `n_bc` and advice capacity `A` bytes on
    /// `schedule`, followed by `integer` pad bits, whose stages and residual
    /// take `private` pads and cells.
    pub fn new(
        schedule: &Schedule,
        (log_T, sheets, n_bc, A, integer): (u32, u32, usize, u64, u64),
        private: usize,
    ) -> Result<Self, OpeningError> {
        let lanes = schedule.private_level(0).ok().flatten();
        let lanes = lanes.ok_or(OpeningError::Layout)?;
        let sites = schedule.finalizer_sites().ok_or(OpeningError::Layout)?;
        let bits = |n: u32| 1usize.checked_shl(n);
        let main = lanes.main();
        let shape = shape_cells(log_T, n_bc, A, integer).ok_or(OpeningError::Layout)?;
        let needed = (shape.checked_add(private))
            .and_then(|cells| cells.checked_add(BRIDGE_CELLS))
            .ok_or(OpeningError::Layout)?;
        let carry = lanes.carry();
        if needed > carry {
            return Err(OpeningError::Carry { needed, carry });
        }
        let at = (|| {
            let at = Self {
                t: log_T,
                sheets,
                main,
                shape_bits: shape_bits(log_T, n_bc, A)?,
                classes: classes_start(log_T, n_bc)?,
                integer,
                pads: main.checked_add(shape)?,
                private,
                prefix: usize::try_from(lanes.prefix().get()).ok()?,
                statics: 0,
                advice: A,
                sites,
            };
            let clear = bits(log_T.checked_add(sheets)?.checked_add(1)?)?;
            let fits = A.div_ceil(16) <= at.advice_cells() as u64;
            (clear <= main && fits).then_some(at)
        })();
        at.ok_or(OpeningError::Layout)
    }

    /// The same coordinates with a static table of `cells` cells joined after
    /// the trace's weighed coefficients.
    pub fn with_statics(self, cells: usize) -> Self {
        Self {
            statics: cells,
            ..self
        }
    }

    /// The trace's weighed coefficients `N`, after which a joined static
    /// table's cells start.
    pub fn prefix(&self) -> usize {
        self.prefix
    }

    fn bridge(&self) -> usize {
        self.pads + self.private
    }

    /// The cells of the advice source, which a joined claim weighs after the static table's.
    fn advice_cells(&self) -> usize {
        if self.advice == 0 {
            0
        } else {
            1 << Schedule::ADVICE_MU
        }
    }

    /// The padding runs of level 0 and then of an advice source, each with the cell at
    /// which its source starts in the joint weights and its site's difficulty.
    fn padding(&self) -> Result<Vec<(usize, PaddingRun, Option<GrindBits>)>, OpeningError> {
        let mu = self.main.trailing_zeros();
        let bits = self.shape_bits.checked_add(self.integer);
        let trace = bits.and_then(|bits| padding_runs(self.t + self.sheets, mu, bits));
        let trace = trace.ok_or(OpeningError::Layout)?;
        let advice = match self.advice {
            0 => Some(Vec::new()),
            A => advice_padding_runs(A),
        };
        let advice = advice.ok_or(OpeningError::Layout)?;
        let trace = trace
            .into_iter()
            .map(|run| (0, run, self.sites.padding(&run, false)));
        let start = self.prefix + self.statics;
        let advice = advice
            .into_iter()
            .map(|run| (start, run, self.sites.padding(&run, true)));
        Ok(trace.chain(advice).collect())
    }

    /// The square response `A = r_b + Σ_k δ_k t_k` of the bridge in level
    /// 0's `values`.
    pub fn response(&self, values: &[F128], delta: &[F128; BITS]) -> F128 {
        let (t, r_b) = bridge(values.get(self.bridge()..).unwrap_or_default());
        r_b + t.iter().zip(delta).map(|(t, d)| *t * *d).sum::<F128>()
    }

    /// The native terms and target of `row`, an affine row `b + ⟨a, p⟩ = 0`
    /// on the pads and residual cells.
    fn native(&self, row: &AffineRow<F128>) -> Result<Form, OpeningError> {
        let native = row
            .terms
            .iter()
            .map(|&(variable, coefficient)| match variable {
                ResidualVar::Pad(PadIndex(pad)) if pad < self.private => {
                    Ok((self.pads + pad, coefficient))
                }
                ResidualVar::Pad(_) | ResidualVar::Witness(_) => {
                    Err(OpeningError::Coordinate(variable))
                }
            });
        Ok(Form {
            native: native.collect::<Result<_, _>>()?,
            target: row.constant,
            ..Form::default()
        })
    }

    /// The level-0 bit of bit `start` of the Classes range, whose `len` bits
    /// from there lie in the shape stream before the advice.
    fn classes_bit(&self, start: u64, len: u64) -> Option<u64> {
        let first = self.classes.checked_add(start)?;
        if first.checked_add(len)? > self.shape_bits.checked_sub(self.advice)? {
            return None;
        }
        first.checked_add((self.main as u64).checked_mul(BITS as u64)?)
    }

    /// The bit terms and streams of `read` on the clear span, the shape stream
    /// or a static face, and the public constant that its substitutions move to the
    /// target.
    fn read(&self, read: &TraceRead) -> Result<Form, OpeningError> {
        let bits = |bits| Form {
            bits,
            ..Form::default()
        };
        let stream = |stream| Form {
            streams: vec![stream],
            ..Form::default()
        };
        let fits = |point: &[F128], len: u64| {
            let size = u32::try_from(point.len())
                .ok()
                .and_then(|n| 1u64.checked_shl(n));
            size.is_some_and(|size| len <= size)
        };
        match read {
            TraceRead::Columns {
                row_point,
                column_point,
            } => Ok(bits(vec![tensor(
                Self::span(row_point, self.t + self.sheets)?,
                column_point,
            )?])),
            TraceRead::Increment { point } => {
                let rows = eq_table(Self::span(point, self.t)?);
                let mut weights = [ZERO; BITS];
                let low = weights.iter_mut().take(64).enumerate();
                low.for_each(|(b, bit)| *bit = F128::from_raw(1 << b));
                let cells = rows.into_iter().flat_map(|w| [w, ZERO]).collect();
                Ok(bits(vec![(0, cells, weights)]))
            }
            // Single's coordinates hold the one cycle column `p`.
            TraceRead::Cycle {
                column: 0,
                point,
                shift,
            } => {
                let rows = 1u64.checked_shl(self.t);
                let first = rows.and_then(|rows| self.classes.checked_sub(rows));
                let (terms, target) = self.run(Self::span(point, self.t)?, first, *shift, ONE)?;
                Ok(Form {
                    target,
                    ..bits(terms)
                })
            }
            TraceRead::Prefix { point, shift } => {
                if 1u64.checked_shl(point.len() as u32) != Some(self.advice) {
                    return Err(OpeningError::Row(point.len()));
                }
                let first = self.shape_bits.checked_sub(self.advice);
                let (terms, target) = self.run(point, first, *shift, ZERO)?;
                Ok(Form {
                    target,
                    ..bits(terms)
                })
            }
            TraceRead::Advice {
                row_point,
                column_point,
            } => {
                // A row holds 32 advice bytes, and the reduction's rows span at least
                // `2^MIN_LOG_WORDS` words.
                let bytes = 1u64.checked_shl(row_point.len() as u32 + 5);
                if bytes != Some(self.advice.max(8 << MIN_LOG_WORDS)) {
                    return Err(OpeningError::Row(row_point.len()));
                }
                let (_, cells, weights) = tensor(row_point, column_point)?;
                Ok(bits(vec![(self.prefix + self.statics, cells, weights)]))
            }
            TraceRead::AdviceBytes { point } => {
                if 1u64.checked_shl(point.len() as u32) != Some(self.advice) {
                    return Err(OpeningError::Row(point.len()));
                }
                // Byte `16·cell + q` holds bits `8q..8q + 8` of its cell on the raw basis; a
                // capacity below 16 bytes fills part of one cell.
                let (low, high) = point.split_at(point.len().min(4));
                let mut low = low.to_vec();
                low.resize(4, ZERO);
                let mut weights = [ZERO; BITS];
                for (q, weight) in eq_table(&low).into_iter().enumerate() {
                    let byte = weights.iter_mut().skip(8 * q).take(8).enumerate();
                    byte.for_each(|(b, bit)| *bit = weight * F128::from_raw(1 << b));
                }
                let start = self.prefix + self.statics;
                Ok(bits(vec![(start, eq_table(high), weights)]))
            }
            TraceRead::Cycle { .. } => Err(OpeningError::Layout),
            TraceRead::Activity { runs } => {
                let run = |(start, point, scale): &(u64, Vec<F128>, F128)| {
                    let len = u32::try_from(point.len())
                        .ok()
                        .and_then(|n| 1u64.checked_shl(n));
                    Some(Stream::Run {
                        first: self.classes_bit(*start, len?)?,
                        len: len?,
                        point: point.clone(),
                        scale: *scale,
                    })
                };
                let streams = runs.iter().map(run).collect::<Option<_>>();
                Ok(Form {
                    streams: streams.ok_or(OpeningError::Layout)?,
                    ..Form::default()
                })
            }
            TraceRead::Classes {
                start,
                len,
                point,
                shift,
                breaks,
            } => {
                let Some(first) = self.classes_bit(*start, *len) else {
                    return Err(OpeningError::Layout);
                };
                if !fits(point, *len) {
                    return Err(OpeningError::Layout);
                }
                let mut streams = vec![Stream::Run {
                    first: first + u64::from(*shift),
                    len: len.saturating_sub(u64::from(*shift)),
                    point: point.clone(),
                    scale: ONE,
                }];
                // A shifted read drops the bit at each break by adding it again.
                for &at in breaks.iter().filter(|_| *shift) {
                    let before = at.checked_sub(1).filter(|_| at < *len);
                    let before = before.and_then(|before| usize::try_from(before).ok());
                    let before = before.ok_or(OpeningError::Layout)?;
                    let scale = eq_index(point, before).map_err(|_| OpeningError::Layout)?;
                    let point = Vec::new();
                    streams.push(Stream::Run {
                        first: first + at,
                        len: 1,
                        point,
                        scale,
                    });
                }
                Ok(Form {
                    streams,
                    ..Form::default()
                })
            }
            TraceRead::Pointer {
                cells,
                len,
                point,
                bit,
                shift,
            } => {
                let rows = 1u64.checked_shl(self.t + self.sheets);
                let rows = rows.ok_or(OpeningError::Layout)?;
                if *bit >= 64 || !fits(point, *len) || !cells.covers(*len, (2 * BITS, rows)) {
                    return Err(OpeningError::Layout);
                }
                let mut scales = vec![ZERO; *bit + 1];
                scales.iter_mut().skip(*bit).for_each(|scale| *scale = ONE);
                Ok(stream(Stream::Pointer {
                    cells: Arc::clone(cells),
                    len: *len,
                    point: point.clone(),
                    shift: *shift,
                    scales,
                }))
            }
            TraceRead::Integer { weights } => {
                if weights.len() as u64 != self.integer {
                    return Err(OpeningError::Layout);
                }
                let first = (self.main as u64).checked_mul(BITS as u64);
                let first = first.and_then(|main| main.checked_add(self.shape_bits));
                let first = first.ok_or(OpeningError::Layout)?;
                Ok(stream(Stream::Dense {
                    first,
                    weights: weights.clone(),
                }))
            }
            TraceRead::Face {
                start,
                row_point,
                weights,
            } => {
                let cells = u32::try_from(row_point.len() + 1).ok();
                let cells = cells.and_then(|n| 1usize.checked_shl(n));
                let first = start
                    .checked_mul(2)
                    .and_then(|c| c.checked_add(self.prefix));
                let end = first
                    .zip(cells)
                    .and_then(|(first, cells)| first.checked_add(cells));
                let inside = end.is_some_and(|end| end <= self.prefix + self.statics);
                let first = first.filter(|_| inside);
                let first = first.ok_or(OpeningError::Row(row_point.len()))?;
                let rows = eq_table(row_point);
                // Half `h` of a row holds columns `128h..128h + 128`.
                let half = |h: usize, pair: [F128; 2]| {
                    let bits = weights
                        .get(h * BITS..)
                        .and_then(|w| w.first_chunk().copied());
                    let cells = rows.iter().flat_map(|&w| pair.map(|p| p * w));
                    Some((first, cells.collect(), bits?))
                };
                let halves = half(0, [ONE, ZERO]).zip(half(1, [ZERO, ONE]));
                let halves = halves.filter(|_| weights.len() == 2 * BITS);
                let (low, high) = halves.ok_or(OpeningError::Column(weights.len()))?;
                Ok(bits(vec![low, high]))
            }
        }
    }

    fn span(point: &[F128], log_rows: u32) -> Result<&[F128], OpeningError> {
        let rows = point.len();
        if u32::try_from(rows).ok() != Some(log_rows) {
            return Err(OpeningError::Row(rows));
        }
        Ok(point)
    }

    /// The read `Σ_i eq(r, i) c_(i + shift)` of a shape stream column `c` of
    /// `2^|r|` bits from bit `first`, with `c` past its end equal to `past`:
    /// the stall column `p`, past which `p_T = 1`, or the prefix column `z`,
    /// past which `z_A = 0`. The weight `eq(r_lo, i_lo)·eq(r_hi, i_hi)` of a
    /// stream run splits into two rank-one terms at the cell boundary; a
    /// shifted read cancels the bit past `c` and moves `eq(r, last)·past` to
    /// the target.
    fn run(
        &self,
        point: &[F128],
        first: Option<u64>,
        shift: bool,
        past: F128,
    ) -> Result<(Vec<Bits>, F128), OpeningError> {
        let (low, high) = point.split_at(point.len().min(7));
        let mut low = low.to_vec();
        low.resize(7, ZERO);
        let low = eq_table(&low);
        let cells = eq_table(high);
        let rows = 1u64.checked_shl(point.len() as u32);
        let rows = rows.ok_or(OpeningError::Layout)?;
        let first = first.ok_or(OpeningError::Layout)? + u64::from(shift);
        let at = |bit: u64| {
            let cell = usize::try_from(bit / BITS as u64).ok();
            let cell = cell.and_then(|cell| self.main.checked_add(cell));
            Ok::<_, OpeningError>((
                cell.ok_or(OpeningError::Layout)?,
                (bit % BITS as u64) as usize,
            ))
        };
        let (start, u) = at(first)?;
        let (mut a, mut b) = ([ZERO; BITS], [ZERO; BITS]);
        for (j, &weight) in low.iter().enumerate() {
            let bit = if u + j < BITS {
                a.get_mut(u + j)
            } else {
                b.get_mut(u + j - BITS)
            };
            if let Some(bit) = bit {
                *bit = weight;
            }
        }
        let mut terms = vec![(start, cells.clone(), a)];
        if b.iter().any(|&weight| weight != ZERO) {
            terms.push((start + 1, cells, b));
        }
        if !shift {
            return Ok((terms, ZERO));
        }
        let last: F128 = point.iter().product();
        let (cell, bit) = at(first + rows - 1)?;
        let mut bits = [ZERO; BITS];
        if let Some(bit) = bits.get_mut(bit) {
            *bit = ONE;
        }
        terms.push((cell, vec![last], bits));
        Ok((terms, last * past))
    }
}

/// A bit term of rank one: weight `cells[x]·bits[j]` on bit `j` of cell
/// `start + x`.
type Bits = (usize, Vec<F128>, [F128; BITS]);

/// A [`Bits`] term with its term `Ψ[m][k] = Σ_j d_k(β_m bits[j]) α_j` of
/// the packing messages.
struct Term {
    start: usize,
    cells: Vec<F128>,
    psi: Vec<[F128; BITS]>,
}

#[derive(Default)]
struct Form {
    bits: Vec<Bits>,
    streams: Vec<Stream>,
    native: Vec<(usize, F128)>,
    target: F128,
}

/// A read of single trace bits whose weights the opening regenerates at
/// each use, so that its memory stays linear in the touched cells.
#[derive(Clone)]
enum Stream {
    /// Level-0 bits `first + i` for `i < len`, of weight `scale·eq(point, i)`.
    Run {
        first: u64,
        len: u64,
        point: Vec<F128>,
        scale: F128,
    },
    /// The indicators of ranks `shift..len` of `cells`: those of rank `r`
    /// weigh `eq(point, r − shift)` times the sum of `scales[h]` over the
    /// pointer bits `h` that they set.
    Pointer {
        cells: Arc<PointerCells>,
        len: u64,
        point: Vec<F128>,
        shift: bool,
        scales: Vec<F128>,
    },
    /// Level-0 bits `first + i` of weight `weights[i]`.
    Dense { first: u64, weights: Vec<F128> },
}

impl Stream {
    fn scaled(mut self, lambda: F128) -> Self {
        match &mut self {
            Self::Run { scale, .. } => *scale *= lambda,
            Self::Pointer { scales, .. }
            | Self::Dense {
                weights: scales, ..
            } => {
                for s in scales.iter_mut() {
                    *s *= lambda;
                }
            }
        }
        self
    }

    /// Adds `other`'s scales when both read the same indicators at the same
    /// point; otherwise returns `other`.
    fn merge(&mut self, other: Self) -> Option<Self> {
        let (
            Self::Pointer {
                cells,
                len,
                point,
                shift,
                scales,
            },
            Self::Pointer {
                cells: c,
                len: l,
                point: p,
                shift: s,
                scales: more,
            },
        ) = (&mut *self, &other)
        else {
            return Some(other);
        };
        if !(Arc::ptr_eq(cells, c) && len == l && point == p && shift == s) {
            return Some(other);
        }
        if scales.len() < more.len() {
            scales.resize(more.len(), ZERO);
        }
        scales.iter_mut().zip(more).for_each(|(s, m)| *s += *m);
        None
    }

    /// Calls `f` with the level-0 cell, the bit in it and the weight of each
    /// weighted bit.
    fn visit(&self, mut f: impl FnMut(usize, usize, F128)) {
        let mut at = |bit: u64, weight| {
            if let Ok(cell) = usize::try_from(bit / BITS as u64) {
                f(cell, (bit % BITS as u64) as usize, weight);
            }
        };
        match self {
            Self::Run {
                first,
                len,
                point,
                scale,
            } => {
                for (i, weight) in (0..*len).zip(eq_table(point)) {
                    at(first + i, *scale * weight);
                }
            }
            Self::Dense { first, weights } => {
                for (bit, weight) in (*first..).zip(weights) {
                    at(bit, *weight);
                }
            }
            Self::Pointer {
                cells,
                len,
                point,
                shift,
                scales,
            } => {
                let shift = u64::from(*shift);
                for (rank, eq) in (shift..*len).zip(eq_table(point)) {
                    let _ = cells.indicators(rank, |mask, (column, row)| {
                        let mut weight = ZERO;
                        for_bits(F128::from_raw(mask.into()), |h| {
                            weight += scales.get(h).copied().unwrap_or(ZERO);
                        });
                        at(2 * BITS as u64 * row + column as u64, eq * weight);
                    });
                }
            }
        }
    }
}

/// The equations after the joint draw: the packed terms, the dense native
/// weights on level 0 and the combined target `Ŷ`.
pub struct Joint {
    at: Coordinates,
    basis: Basis,
    packed: Vec<Term>,
    streams: Vec<Stream>,
    /// The native weights from each slice's first cell: the trace prefix, and the
    /// advice cells after the static table, empty without advice.
    native: [(usize, Vec<F128>); 2],
    target: F128,
}

/// The finalizer (`specs/zk-whir.md`, "Opening event order", step 1). Before
/// any draw it checks that the residual's `opening` lists the `planned`
/// obligations and then the residual suffix, each obligation's read against
/// the clear span and every native term against the private coordinates. It then draws each padding run's point, binds every target
/// under `Tag(opening)` and draws one joint weight per equation, in list
/// order. `nonce` gives the nonce of each positive site.
pub fn submit<T: SessionTranscript, E: From<OpeningError>>(
    opening: Opening,
    planned: &[ObligationId],
    at: Coordinates,
    transcript: &mut T,
    mut nonce: impl FnMut(&T, GrindBits) -> Result<Option<u64>, E>,
) -> Result<Joint, E> {
    let Opening {
        obligations,
        equations,
    } = opening;
    let suffix = equations.iter().map(|(equation, _)| *equation);
    if !obligations.iter().map(|(id, ..)| id).eq(planned) || !suffix.eq(Equation::SUFFIX) {
        return Err(OpeningError::Order.into());
    }
    let mut list = Vec::new();
    for (_, row, read) in &obligations {
        let native = at.native(row)?;
        let form = at.read(read)?;
        list.push(Form {
            native: native.native,
            target: native.target + form.target,
            ..form
        });
    }
    for (_, row) in &equations {
        list.push(at.native(row)?);
    }
    for (offset, run, site) in at.padding()? {
        let h = run.draws();
        grind(transcript, site.filter(|_| h > 0), &mut nonce)?;
        let point = draws(transcript, h as usize)?;
        let len = usize::try_from(run.len).map_err(|_| OpeningError::Layout)?;
        let start = usize::try_from(run.start).map_err(|_| OpeningError::Layout)?;
        let weights = eq_table(&point).into_iter().take(len);
        let mut form = Form::default();
        if run.bits {
            let (cell, first) = (offset + start / BITS, start % BITS);
            let mut bits = [ZERO; BITS];
            let high = bits.iter_mut().skip(first);
            high.zip(weights).for_each(|(bit, weight)| *bit = weight);
            form.bits = vec![(cell, vec![ONE], bits)];
        } else {
            form.native = (offset + start..).zip(weights).collect();
        }
        list.push(form);
    }
    absorb_tag(transcript, "opening");
    let targets: Vec<F128> = list.iter().map(|e| e.target).collect();
    transcript.append_values(&targets);
    grind(transcript, at.sites.joint, &mut nonce)?;
    let lambda = draws(transcript, list.len())?;
    Ok(Joint::new(at, list, &lambda))
}

/// Checks the nonce that `nonce` gives at a positive `site` on `transcript`.
fn grind<T: SessionTranscript, E: From<OpeningError>>(
    transcript: &mut T,
    site: Option<GrindBits>,
    nonce: &mut impl FnMut(&T, GrindBits) -> Result<Option<u64>, E>,
) -> Result<(), E> {
    let Some(bits) = site else {
        return Ok(());
    };
    let nonce = nonce(transcript, bits)?;
    let checked = transcript.check_public_grind(bits.get().into(), nonce);
    Ok(checked.map_err(|_| OpeningError::Grind)?)
}

/// The bit weight of the columns read at `row_point` and `column` (`specs/zk-whir.md`,
/// "Bit weights"): `eq(v, i) eq(c[0:7], j)` times `1 + c_7` on cell `2i` and `c_7` on
/// cell `2i + 1`.
fn tensor(row_point: &[F128], column: &[F128]) -> Result<Bits, OpeningError> {
    let (Some((&high, low)), 8) = (column.split_last(), column.len()) else {
        return Err(OpeningError::Column(column.len()));
    };
    let mut bits = [ZERO; BITS];
    bits.iter_mut()
        .zip(eq_table(low))
        .for_each(|(bit, weight)| *bit = weight);
    let halves = eq_table(row_point).into_iter();
    let cells = halves.flat_map(|w| [w * (ONE + high), w * high]).collect();
    Ok((0, cells, bits))
}

impl Joint {
    fn new(at: Coordinates, equations: Vec<Form>, lambda: &[F128]) -> Self {
        let basis = Basis::new();
        let advice = (at.prefix + at.statics, vec![ZERO; at.advice_cells()]);
        let mut native = [(0, vec![ZERO; at.prefix]), advice];
        let (mut packed, mut streams, mut target) = (Vec::new(), Vec::<Stream>::new(), ZERO);
        for (equation, &lambda) in equations.into_iter().zip(lambda) {
            target += lambda * equation.target;
            for (x, coefficient) in equation.native {
                let slice = native.iter_mut().rev().find(|(start, _)| x >= *start);
                let weight = slice.and_then(|(start, weights)| weights.get_mut(x - *start));
                if let Some(weight) = weight {
                    *weight += lambda * coefficient;
                }
            }
            for (start, cells, bits) in equation.bits {
                packed.push(Term {
                    start,
                    cells: cells.into_iter().map(|a| lambda * a).collect(),
                    psi: basis.psi(&bits),
                });
            }
            for stream in equation.streams {
                let stream = stream.scaled(lambda);
                let rest = streams
                    .iter_mut()
                    .try_fold(stream, |stream, s| s.merge(stream));
                streams.extend(rest);
            }
        }
        Self {
            at,
            basis,
            packed,
            streams,
            native,
            target,
        }
    }

    /// The number of native weights: the trace prefix, and the advice cells on an
    /// advised genesis.
    #[cfg(feature = "test-utils")]
    pub fn native_len(&self) -> usize {
        self.native.iter().map(|(_, native)| native.len()).sum()
    }

    /// The prover's packing messages `U_k = Σ_i Q[i,k] X_i + α_k p_Y + ρ c_k
    /// + t_k² + t_k` on level 0's `values`.
    pub fn messages(&self, values: &[F128]) -> [F128; BITS] {
        let mut u = [ZERO; BITS];
        for term in &self.packed {
            let mut sums = [ZERO; BITS];
            let cells = term.cells.iter().zip(values.iter().skip(term.start));
            for (&a, &x) in cells {
                for_bits(a, |m| sums.get_mut(m).into_iter().for_each(|s| *s += x));
            }
            for (row, sum) in term.psi.iter().zip(sums) {
                u.iter_mut().zip(row).for_each(|(u, psi)| *u += *psi * sum);
            }
        }
        let mut sums = vec![[ZERO; BITS]; BITS];
        for stream in &self.streams {
            stream.visit(|cell, j, weight| {
                let x = values.get(cell).copied().unwrap_or(ZERO);
                if let Some(row) = sums.get_mut(j) {
                    for_bits(weight, |k| row.get_mut(k).into_iter().for_each(|s| *s += x));
                }
            });
        }
        for (row, alpha) in sums.iter().zip(&self.basis.dual) {
            u.iter_mut().zip(row).for_each(|(u, s)| *u += *alpha * *s);
        }
        let slices = self.native.iter();
        let p_Y: F128 = slices
            .flat_map(|(start, native)| native.iter().zip(values.iter().skip(*start)))
            .map(|(n, x)| *n * *x)
            .sum();
        let (t, _) = bridge(values.get(self.at.bridge()..).unwrap_or_default());
        let rho = self.basis.dual[0];
        for (k, ((u, alpha), t)) in u.iter_mut().zip(&self.basis.dual).zip(t).enumerate() {
            *u += *alpha * p_Y + square(t) + t;
            if self.target.to_raw() >> k & 1 == 1 {
                *u += rho;
            }
        }
        u
    }

    /// Binds `u`, checks that every message has zero trace, then draws `δ`
    /// after the nonce that `nonce` gives at a positive `δ` site.
    pub fn pack<T: SessionTranscript, E: From<OpeningError>>(
        self,
        u: [F128; BITS],
        transcript: &mut T,
        mut nonce: impl FnMut(&T, GrindBits) -> Result<Option<u64>, E>,
    ) -> Result<Packing, E> {
        absorb_new(transcript, "pack-u", u);
        if let Some(k) = u.iter().position(|&u| self.basis.trace(u)) {
            return Err(OpeningError::Trace(k).into());
        }
        grind(transcript, self.at.sites.delta, &mut nonce)?;
        let delta: [F128; BITS] = draws(transcript, BITS)?
            .try_into()
            .map_err(|_| OpeningError::Layout)?;
        Ok(Packing {
            joint: self,
            u,
            delta,
        })
    }
}

/// The bound packing messages and `δ`.
pub struct Packing {
    joint: Joint,
    u: [F128; BITS],
    delta: [F128; BITS],
}

impl Packing {
    pub fn delta(&self) -> &[F128; BITS] {
        &self.delta
    }

    /// Binds the square response `a`.
    pub fn bind<T: SessionTranscript>(self, a: F128, transcript: &mut T) -> Packed {
        absorb_new(transcript, "pack-a", [a]);
        Packed { packing: self, a }
    }
}

/// The bound packing messages, `δ` and the square response `A`.
pub struct Packed {
    packing: Packing,
    a: F128,
}

impl Packed {
    /// The target `σ` and the weights of `Σ_k γ_k (U_k + ρ c_k) + A² + η A`,
    /// the second packing equation plus `η` times the first: on level 0, then
    /// on a joined static table, then on an advice source.
    pub fn claim(&self, eta: F128) -> (F128, Vec<Vec<F128>>) {
        let Packing { joint, u, delta } = &self.packing;
        let Joint {
            at,
            basis,
            packed,
            streams,
            ..
        } = joint;
        let gamma = delta.map(square);
        let mut w = vec![ZERO; at.prefix + at.statics + at.advice_cells()];
        for term in packed {
            let phi = term
                .psi
                .iter()
                .map(|row| dot(row, &gamma))
                .collect::<Vec<_>>();
            for (&a, w) in term.cells.iter().zip(w.iter_mut().skip(term.start)) {
                for_bits(a, |m| *w += phi.get(m).copied().unwrap_or(ZERO));
            }
        }
        for stream in streams {
            stream.visit(|cell, j, weight| {
                let mut sum = ZERO;
                for_bits(weight, |m| sum += gamma.get(m).copied().unwrap_or(ZERO));
                if let (Some(w), Some(alpha)) = (w.get_mut(cell), basis.dual.get(j)) {
                    *w += *alpha * sum;
                }
            });
        }
        let g = dot(&gamma, &basis.dual);
        for (start, native) in &joint.native {
            let native = w.iter_mut().skip(*start).zip(native);
            native.for_each(|(w, n)| *w += g * *n);
        }
        let (gamma_0, delta_0) = (gamma[0], delta[0]);
        let bridge = w.iter_mut().skip(at.bridge());
        let pairs = gamma.iter().zip(delta).enumerate().skip(1);
        let terms = pairs.map(|(k, (&g, &d))| {
            let beta = F128::from_raw(1 << k);
            g + gamma_0 * beta + eta * (d + delta_0 * beta)
        });
        for (w, term) in bridge.zip(terms.chain([eta, ONE])) {
            *w += term;
        }
        let (rho, c) = (basis.dual[0], joint.target.to_raw());
        let sums = u
            .iter()
            .enumerate()
            .map(|(k, &u)| u + if c >> k & 1 == 1 { rho } else { ZERO });
        let sigma = gamma.iter().zip(sums).map(|(g, s)| *g * s).sum::<F128>();
        let mut statics = w.split_off(at.prefix);
        let advice = statics.split_off(at.statics);
        let joined = [statics, advice].into_iter().filter(|w| !w.is_empty());
        let weights = [w].into_iter().chain(joined).collect();
        (sigma + square(self.a) + eta * self.a, weights)
    }
}

/// `t_0 = Σ_(j>0) β_j t_j, t_1, …, t_127` and `r_b` from the bridge cells
/// `t_1, …, t_127, r_b, b_b`.
fn bridge(cells: &[F128]) -> ([F128; BITS], F128) {
    let mut t = [ZERO; BITS];
    let mut cells = cells.iter().copied();
    for slot in t.iter_mut().skip(1) {
        *slot = cells.next().unwrap_or(ZERO);
    }
    let raw = |j: usize| F128::from_raw(1 << j);
    let t_0 = t.iter().enumerate().skip(1).map(|(j, t)| raw(j) * *t).sum();
    t[0] = t_0;
    (t, cells.next().unwrap_or(ZERO))
}

fn draws<T: SessionTranscript>(transcript: &mut T, n: usize) -> Result<Vec<F128>, OpeningError> {
    let draw = |_| {
        transcript
            .challenge()
            .map_err(BinaryJoltVerifierError::from)
    };
    (0..n)
        .map(draw)
        .collect::<Result<_, _>>()
        .map_err(OpeningError::from)
}

fn square(x: F128) -> F128 {
    x * x
}

fn dot(x: &[F128], y: &[F128]) -> F128 {
    x.iter().zip(y).map(|(x, y)| *x * *y).sum()
}

/// Calls `f` with each set bit of `x`'s raw word.
fn for_bits(x: F128, mut f: impl FnMut(usize)) {
    let mut raw = x.to_raw();
    while raw != 0 {
        f(raw.trailing_zeros() as usize);
        raw &= raw - 1;
    }
}

/// The absolute trace `Tr` on the raw basis `β_j = from_raw(1 << j)`, as the
/// mask of the `j` with `Tr(β_j) = 1`, and the dual basis `α_j` with
/// `Tr(α_j β_h) = [j = h]`. `d_j` is bit `j` of the raw word, and `ρ = α_0`.
struct Basis {
    trace: u128,
    dual: [F128; BITS],
}

impl Basis {
    fn new() -> Self {
        let beta = |j: usize| F128::from_raw(1 << j);
        let absolute = |x: F128| {
            (1..BITS)
                .fold((x, x), |(y, s), _| (square(y), s + square(y)))
                .1
        };
        let trace = (0..BITS).fold(0, |mask, j| {
            mask | u128::from(absolute(beta(j)) == ONE) << j
        });
        let parity = |x: F128| u128::from((x.to_raw() & trace).count_ones() & 1);
        let mut rows: [(u128, u128); BITS] = std::array::from_fn(|j| {
            let row = (0..BITS).fold(0, |row, h| row | parity(beta(j) * beta(h)) << h);
            (row, 1 << j)
        });
        for column in 0..BITS {
            let bit = 1 << column;
            let pivot = (column..BITS).find(|&r| rows.get(r).is_some_and(|row| row.0 & bit != 0));
            if let Some(pivot) = pivot {
                rows.swap(column, pivot);
            }
            let Some(&(pivot, inverse)) = rows.get(column) else {
                continue;
            };
            for (r, row) in rows.iter_mut().enumerate() {
                if r != column && row.0 & bit != 0 {
                    *row = (row.0 ^ pivot, row.1 ^ inverse);
                }
            }
        }
        Self {
            trace,
            dual: rows.map(|(_, inverse)| F128::from_raw(inverse)),
        }
    }

    fn trace(&self, x: F128) -> bool {
        (x.to_raw() & self.trace).count_ones() & 1 == 1
    }

    /// `Ψ[m][k] = Σ_j d_k(β_m bits[j]) α_j` for every `m` and `k`.
    fn psi(&self, bits: &[F128; BITS]) -> Vec<[F128; BITS]> {
        let row = |m: usize| {
            let mut row = [ZERO; BITS];
            for (&bit, &alpha) in bits.iter().zip(&self.dual) {
                let product = F128::from_raw(1 << m) * bit;
                for_bits(product, |k| {
                    row.get_mut(k).into_iter().for_each(|r| *r += alpha);
                });
            }
            row
        };
        (0..BITS).map(row).collect()
    }
}
