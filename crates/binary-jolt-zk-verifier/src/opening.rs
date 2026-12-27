//! The finalizer and the packing reduction of a private trace opening
//! (`specs/zk-whir.md`, "Checked equations and packing" and "Opening event
//! order", steps 1 and 2), the one program of the prover and the verifier.
//!
//! [`submit`] turns the residual's [`Opening`], with the trace read of each
//! stage obligation, and the physical padding of level 0 into one ordered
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
use binary_jolt_verifier::error::BinaryJoltVerifierError;
use binary_jolt_verifier::grinding::GrindBits;
use binary_jolt_verifier::transcript::{absorb_new, absorb_tag, SessionTranscript};
use binary_jolt_verifier::whir::lanes::{
    padding_runs, single_shape_bits, FinalizerSites, PaddingRun,
};
use binary_jolt_verifier::whir::params::Schedule;
use binary_jolt_zk_common::residual::eq_table;
use binary_jolt_zk_common::rows::ObligationId;
use binary_jolt_zk_common::{AffineRow, PadIndex, ResidualVar, F128};
use thiserror::Error;

const BITS: usize = 128;
const ZERO: F128 = F128::from_raw(0);
const ONE: F128 = F128::from_raw(1);

/// The bridge cells `t_1, …, t_127, r_b, b_b = r_b²` of a packing source.
pub const BRIDGE_CELLS: usize = BITS + 1;

#[derive(Debug, Error)]
pub enum OpeningError {
    #[error("the opening's equations differ from the plan's obligations and the residual suffix")]
    Order,
    #[error("the stages oblige {obligations} claims and the opening has {reads} trace reads")]
    Reads { obligations: usize, reads: usize },
    #[error("a trace read has a {0}-variable column point")]
    Column(usize),
    #[error("a trace read has a {0}-variable row point, off the clear span")]
    Row(usize),
    #[error("a finalizer nonce misses its site's difficulty")]
    Grind,
    #[error("an equation names {0:?}, which is not a pad or a residual cell")]
    Coordinate(ResidualVar),
    #[error("the private coordinates overrun the trace schedule")]
    Layout,
    #[error("packing message {0} has nonzero trace")]
    Trace(usize),
    #[error(transparent)]
    Transcript(#[from] BinaryJoltVerifierError),
}

/// The cells of the shape stream of a Single at `log_T` whose bytecode has
/// exponent `n_bc`.
pub fn shape_cells(log_T: u32, n_bc: usize) -> Option<usize> {
    let bits = single_shape_bits(log_T, n_bc)?;
    usize::try_from(bits.div_ceil(BITS as u64)).ok()
}

/// Where level 0 of a private trace holds what the opening weighs: `main`
/// cells, of which the clear trace of `2^t` cycles fills the first
/// `2^(t + 1)`, then the carried fields, which are the shape cells of
/// `shape_bits` bits, the `private` pads and residual cells from `pads` on,
/// and the bridge, all below `prefix`; and the finalizer's sites.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Coordinates {
    t: u32,
    main: usize,
    shape_bits: u64,
    pads: usize,
    private: usize,
    prefix: usize,
    sites: FinalizerSites,
}

impl Coordinates {
    /// The coordinates of a Single at `log_T` with bytecode exponent `n_bc`
    /// on `schedule`, whose stages and residual take `private` pads and cells.
    pub fn new(
        schedule: &Schedule,
        (log_T, n_bc): (u32, usize),
        private: usize,
    ) -> Result<Self, OpeningError> {
        let level = schedule.levels().first().ok_or(OpeningError::Layout)?;
        let lanes = schedule.private_level(0).ok().flatten();
        let lanes = lanes.ok_or(OpeningError::Layout)?;
        let sites = schedule.finalizer_sites().ok_or(OpeningError::Layout)?;
        let bits = |n: u32| 1usize.checked_shl(n);
        let at = (|| {
            let main = bits(u32::try_from(level.k.checked_add(level.c)?).ok()?)?;
            let pads = main.checked_add(shape_cells(log_T, n_bc)?)?;
            let end = pads.checked_add(private)?.checked_add(BRIDGE_CELLS)?;
            let at = Self {
                t: log_T,
                main,
                shape_bits: single_shape_bits(log_T, n_bc)?,
                pads,
                private,
                prefix: usize::try_from(lanes.prefix().get()).ok()?,
                sites,
            };
            let clear = bits(log_T.checked_add(1)?)?;
            (clear <= main && end <= main.checked_add(lanes.carry())?).then_some(at)
        })();
        at.ok_or(OpeningError::Layout)
    }

    /// The main cells, which the opening weighs by their multilinear extension.
    pub fn main(&self) -> usize {
        self.main
    }

    fn bridge(&self) -> usize {
        self.pads + self.private
    }

    fn padding(&self) -> Result<Vec<PaddingRun>, OpeningError> {
        let mu = self.main.trailing_zeros();
        padding_runs(self.t, mu, self.shape_bits).ok_or(OpeningError::Layout)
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
            bits: None,
            native: native.collect::<Result<_, _>>()?,
            target: row.constant,
        })
    }
}

/// The trace read of a stage obligation: the trace's tensor evaluation at
/// `row_point` and `column_point`.
#[derive(Clone, Copy, Debug)]
pub struct TraceRead<'a> {
    pub row_point: &'a [F128],
    pub column_point: &'a [F128],
}

/// A bit term of rank one: weight `cells[x]·bits[j]` on bit `j` of cell
/// `start + x`, with the term `Ψ[m][k] = Σ_j d_k(β_m bits[j]) α_j` of the
/// packing messages.
struct Term {
    start: usize,
    cells: Vec<F128>,
    psi: Vec<[F128; BITS]>,
}

struct Form {
    bits: Option<(usize, Vec<F128>, [F128; BITS])>,
    native: Vec<(usize, F128)>,
    target: F128,
}

/// The equations after the joint draw: the packed terms, the dense native
/// weights on level 0 and the combined target `Ŷ`.
pub struct Joint {
    at: Coordinates,
    basis: Basis,
    packed: Vec<Term>,
    native: Vec<F128>,
    target: F128,
}

/// The finalizer (`specs/zk-whir.md`, "Opening event order", step 1). Before
/// any draw it checks that the residual's `opening` lists the `planned`
/// obligations and then the residual suffix, each obligation against its
/// read on the clear span and every native term against the private
/// coordinates. It then draws each padding run's point, binds every target
/// under `Tag(opening)` and draws one joint weight per equation, in list
/// order. `nonce` gives the nonce of each positive site.
pub fn submit<T: SessionTranscript, E: From<OpeningError>>(
    opening: Opening,
    planned: &[ObligationId],
    reads: &[TraceRead<'_>],
    at: Coordinates,
    transcript: &mut T,
    mut nonce: impl FnMut(&T, GrindBits) -> Result<Option<u64>, E>,
) -> Result<Joint, E> {
    let Opening {
        obligations,
        equations,
    } = opening;
    let suffix = equations.iter().map(|(equation, _)| *equation);
    if !obligations.iter().map(|(id, _)| id).eq(planned) || !suffix.eq(Equation::SUFFIX) {
        return Err(OpeningError::Order.into());
    }
    let (obligations_len, reads_len) = (obligations.len(), reads.len());
    if obligations_len != reads_len {
        return Err(OpeningError::Reads {
            obligations: obligations_len,
            reads: reads_len,
        }
        .into());
    }
    let mut list = Vec::new();
    for ((_, row), read) in obligations.iter().zip(reads) {
        let mut form = at.native(row)?;
        form.bits = Some(tensor(read, at.t)?);
        list.push(form);
    }
    for (_, row) in &equations {
        list.push(at.native(row)?);
    }
    for run in at.padding()? {
        let h = run.draws();
        let site = at.sites.padding(&run).filter(|_| h > 0);
        grind(transcript, site, &mut nonce)?;
        let point = draws(transcript, h as usize)?;
        let len = usize::try_from(run.len).map_err(|_| OpeningError::Layout)?;
        let start = usize::try_from(run.start).map_err(|_| OpeningError::Layout)?;
        let weights = eq_table(&point).into_iter().take(len);
        let mut form = Form {
            bits: None,
            native: Vec::new(),
            target: ZERO,
        };
        if run.bits {
            let (cell, first) = (start / BITS, start % BITS);
            let mut bits = [ZERO; BITS];
            let high = bits.iter_mut().skip(first);
            high.zip(weights).for_each(|(bit, weight)| *bit = weight);
            form.bits = Some((cell, vec![ONE], bits));
        } else {
            form.native = (start..).zip(weights).collect();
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

/// The bit weight of `read` (`specs/zk-whir.md`, "Bit weights"):
/// `eq(v, i) eq(c[0:7], j)` times `1 + c_7` on cell `2i` and `c_7` on
/// cell `2i + 1`. The row point spans the clear trace of `2^t` cycles, so its
/// cells are the clear cells.
fn tensor(read: &TraceRead<'_>, t: u32) -> Result<(usize, Vec<F128>, [F128; BITS]), OpeningError> {
    let column = read.column_point;
    let (Some((&high, low)), 8) = (column.split_last(), column.len()) else {
        return Err(OpeningError::Column(column.len()));
    };
    let rows = read.row_point.len();
    if u32::try_from(rows).ok() != Some(t) {
        return Err(OpeningError::Row(rows));
    }
    let mut bits = [ZERO; BITS];
    bits.iter_mut()
        .zip(eq_table(low))
        .for_each(|(bit, weight)| *bit = weight);
    let halves = eq_table(read.row_point).into_iter();
    let cells = halves.flat_map(|w| [w * (ONE + high), w * high]).collect();
    Ok((0, cells, bits))
}

impl Joint {
    fn new(at: Coordinates, equations: Vec<Form>, lambda: &[F128]) -> Self {
        let basis = Basis::new();
        let mut native = vec![ZERO; at.prefix];
        let (mut packed, mut target) = (Vec::new(), ZERO);
        for (equation, &lambda) in equations.into_iter().zip(lambda) {
            target += lambda * equation.target;
            for (x, coefficient) in equation.native {
                if let Some(weight) = native.get_mut(x) {
                    *weight += lambda * coefficient;
                }
            }
            if let Some((start, cells, bits)) = equation.bits {
                packed.push(Term {
                    start,
                    cells: cells.into_iter().map(|a| lambda * a).collect(),
                    psi: basis.psi(&bits),
                });
            }
        }
        Self {
            at,
            basis,
            packed,
            native,
            target,
        }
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
        let p_Y: F128 = self.native.iter().zip(values).map(|(n, x)| *n * *x).sum();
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
    /// The target `σ` and the weights on level 0 of `Σ_k γ_k (U_k + ρ c_k) +
    /// A² + η A`, the second packing equation plus `η` times the first.
    pub fn claim(&self, eta: F128) -> (F128, Vec<F128>) {
        let Packing { joint, u, delta } = &self.packing;
        let Joint {
            at, basis, packed, ..
        } = joint;
        let gamma = delta.map(square);
        let mut w = vec![ZERO; at.prefix];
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
        let g = dot(&gamma, &basis.dual);
        let native = w.iter_mut().zip(&joint.native);
        native.for_each(|(w, n)| *w += g * *n);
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
        (sigma + square(self.a) + eta * self.a, w)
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
