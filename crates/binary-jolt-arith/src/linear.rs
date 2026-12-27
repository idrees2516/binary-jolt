//! Linear equations over committed coefficients, which an opening proves
//! together with its evaluation claims. An equation states
//! `Σ_terms Σ_i w_i·f[i] = target` for the coefficients `f` of declared
//! commitments. Weights are structured so that a verifier evaluates their
//! multilinear extension at a point in time linear in the description, and
//! a prover streams the same coefficients. Indices and points are
//! least-significant-bit first.

use jolt_field::{One, Zero, F128};
use thiserror::Error;

/// The root that a commitment phase authenticated.
pub type Root = [u8; 32];

/// The coefficient space of a commitment: `2^log_len` coefficients, encoded
/// at evaluation offset `offset`. The clear encoder has offset zero.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Domain {
    pub log_len: usize,
    pub offset: F128,
}

impl Domain {
    pub fn clear(log_len: usize) -> Self {
        Self {
            log_len,
            offset: F128::zero(),
        }
    }
}

/// A commitment that terms may read, declared once per request.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Declared {
    pub root: Root,
    pub domain: Domain,
}

/// The coefficients a term reads and their public weights.
#[derive(Clone, Copy, Debug)]
#[non_exhaustive]
pub enum Coefficients<'a> {
    /// Weight `weights[i]` on coefficient `start + i`.
    Dense { start: usize, weights: &'a [F128] },
    /// Weight `w` on coefficient `i` for each `(i, w)`, in strictly
    /// increasing index order.
    Sparse { entries: &'a [(usize, F128)] },
    /// Weight `scale·eq(point, i)` on coefficient `start + i` for
    /// `i < 2^point.len()`. `start` is a multiple of `2^point.len()`.
    Tensor {
        start: usize,
        point: &'a [F128],
        scale: F128,
    },
}

#[derive(Clone, Copy, Debug)]
pub struct Term<'a> {
    pub root: Root,
    pub domain: Domain,
    pub coefficients: Coefficients<'a>,
}

/// One equation. The target is a value of the caller's domain; an opening
/// takes field targets.
#[derive(Clone, Copy, Debug)]
pub struct LinearEquation<'a, V = F128> {
    pub target: V,
    pub terms: &'a [Term<'a>],
}

/// The ordered equations of one opening and the commitments they read. An
/// opening does not bind the terms: the caller must derive every term, with
/// its order, layout, start, indices, weights, point and scale, from data the
/// transcript binds before the opening.
#[derive(Debug)]
pub struct LinearEquations<'a, V = F128> {
    pub declared: &'a [Declared],
    pub equations: &'a [LinearEquation<'a, V>],
}

impl<V> Clone for LinearEquations<'_, V> {
    fn clone(&self) -> Self {
        *self
    }
}
impl<V> Copy for LinearEquations<'_, V> {}

/// Where a term sits in the list.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TermAt {
    pub equation: usize,
    pub term: usize,
}

/// A request that a scheme cannot prove yet.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum Unsupported {
    /// The scheme proves no equation.
    Scheme,
    /// Terms read more than one commitment, which needs a joint opening.
    JointOpening,
    /// A declared domain is not the commitment's clear domain.
    Domain,
    /// The trace and static join of a committed program.
    StaticJoin,
    /// A backend that folds level 0 on its device.
    Device,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Error)]
#[non_exhaustive]
pub enum EquationError {
    #[error("declared commitment {declared} has more coefficient variables than an index holds")]
    DomainTooLarge { declared: usize },
    #[error("the request declares commitments but states no equation")]
    NoEquations,
    #[error("declared commitment {declared} repeats an earlier root")]
    DuplicateRoot { declared: usize },
    #[error("declared commitment {declared} is not a commitment of this opening")]
    ForeignRoot { declared: usize },
    #[error("declared commitment {declared} differs from the commitment's dimensions")]
    CommitmentDomain { declared: usize },
    #[error("term {0:?} reads an undeclared root")]
    UnknownRoot(TermAt),
    #[error("term {0:?} names a domain other than its commitment's")]
    DomainMismatch(TermAt),
    #[error("term {0:?} has a tensor point longer than its domain")]
    Dimension(TermAt),
    #[error("term {0:?} reads a coefficient outside its domain or out of order")]
    OutsideLayout(TermAt),
    #[error("the request exceeds its work bound of {bound}")]
    WorkExceeded { bound: usize },
    #[error("expected {expected} batching coefficients or point coordinates, got {actual}")]
    Length { expected: usize, actual: usize },
    #[error("unsupported linear request: {0:?}")]
    Unsupported(Unsupported),
}

impl<'a, V> LinearEquations<'a, V> {
    /// The list of today's openings.
    pub const fn empty() -> Self {
        Self {
            declared: &[],
            equations: &[],
        }
    }

    pub fn is_empty(&self) -> bool {
        self.declared.is_empty() && self.equations.is_empty()
    }

    /// Checks every root, domain and index. Each step is charged against
    /// `bound` before it runs: `d²` for `d` declarations, one per equation,
    /// and per term one, `d` for its root search and its weights' cost. That
    /// cost also bounds [`CheckedEquations::weight`] and
    /// [`CheckedEquations::add_weights`] on the term, so `bound` caps the
    /// evaluation of an accepted list too. Declarations without equations are
    /// rejected, so every scheme treats only the empty list as today's.
    pub fn check(self, bound: usize) -> Result<CheckedEquations<'a, V>, EquationError> {
        let declared = self.declared.len();
        if declared > 0 && self.equations.is_empty() {
            return Err(EquationError::NoEquations);
        }
        let mut budget = Budget { left: bound, bound };
        budget.charge(declared.checked_mul(declared))?;
        budget.charge(Some(self.equations.len()))?;
        for (index, entry) in self.declared.iter().enumerate() {
            if entry.domain.len().is_none() {
                return Err(EquationError::DomainTooLarge { declared: index });
            }
            if self
                .declared
                .iter()
                .take(index)
                .any(|earlier| earlier.root == entry.root)
            {
                return Err(EquationError::DuplicateRoot { declared: index });
            }
        }
        for (equation, item) in self.equations.iter().enumerate() {
            for (term, read) in item.terms.iter().enumerate() {
                let at = TermAt { equation, term };
                budget.charge(
                    read.coefficients
                        .cost(read.domain.log_len)
                        .and_then(|cost| cost.checked_add(declared))
                        .and_then(|cost| cost.checked_add(1)),
                )?;
                let entry = self
                    .declared
                    .iter()
                    .find(|entry| entry.root == read.root)
                    .ok_or(EquationError::UnknownRoot(at))?;
                if entry.domain != read.domain {
                    return Err(EquationError::DomainMismatch(at));
                }
                read.coefficients.check(read.domain, at)?;
            }
        }
        Ok(CheckedEquations { list: self })
    }
}

struct Budget {
    left: usize,
    bound: usize,
}

impl Budget {
    fn charge(&mut self, cost: Option<usize>) -> Result<(), EquationError> {
        self.left = cost
            .and_then(|cost| self.left.checked_sub(cost))
            .ok_or(EquationError::WorkExceeded { bound: self.bound })?;
        Ok(())
    }
}

impl Domain {
    fn len(self) -> Option<usize> {
        u32::try_from(self.log_len)
            .ok()
            .and_then(|log_len| 1usize.checked_shl(log_len))
    }
}

impl Coefficients<'_> {
    /// Work units of evaluating the weights at a point of `log_len`
    /// coordinates or of streaming them, which bound the iterations up to a
    /// constant factor: `log_len + 1` per explicit weight, whose evaluation
    /// scans the point, so `n` explicit weights cost O(n·log_len), and
    /// `(k + 1)·2^k + log_len + 1` for a tensor block of `k` coordinates.
    fn cost(&self, log_len: usize) -> Option<usize> {
        let coordinates = log_len.checked_add(1)?;
        match *self {
            Self::Dense { weights, .. } => weights.len().checked_mul(coordinates),
            Self::Sparse { entries } => entries.len().checked_mul(coordinates),
            Self::Tensor { point, .. } => {
                let block = 1usize.checked_shl(u32::try_from(point.len()).ok()?)?;
                block
                    .checked_mul(point.len().checked_add(1)?)?
                    .checked_add(coordinates)
            }
        }
    }

    fn check(&self, domain: Domain, at: TermAt) -> Result<(), EquationError> {
        let outside = EquationError::OutsideLayout(at);
        let len = domain.len().ok_or(outside)?;
        match *self {
            Self::Dense { start, weights } => {
                let end = start.checked_add(weights.len()).ok_or(outside)?;
                (end <= len).then_some(()).ok_or(outside)
            }
            Self::Sparse { entries } => {
                let mut next = 0;
                for &(index, _) in entries {
                    if index < next || index >= len {
                        return Err(outside);
                    }
                    next = index + 1;
                }
                Ok(())
            }
            Self::Tensor { start, point, .. } => {
                if point.len() > domain.log_len {
                    return Err(EquationError::Dimension(at));
                }
                let block = 1usize << point.len();
                let end = start.checked_add(block).ok_or(outside)?;
                (start.is_multiple_of(block) && end <= len)
                    .then_some(())
                    .ok_or(outside)
            }
        }
    }

    /// The multilinear extension of the weights at `point`, one coordinate
    /// per domain variable.
    fn evaluate(&self, point: &[F128]) -> F128 {
        match *self {
            Self::Dense { start, weights } => weights
                .iter()
                .enumerate()
                .map(|(i, &weight)| weight * eq_index(point, start + i))
                .sum(),
            Self::Sparse { entries } => entries
                .iter()
                .map(|&(index, weight)| weight * eq_index(point, index))
                .sum(),
            Self::Tensor {
                start,
                point: block,
                scale,
            } => {
                let Some((low, high)) = point.split_at_checked(block.len()) else {
                    return F128::zero();
                };
                let inner: F128 = block
                    .iter()
                    .zip(low)
                    .map(|(&a, &b)| a * b + (F128::one() + a) * (F128::one() + b))
                    .product();
                scale * inner * eq_index(high, start >> block.len())
            }
        }
    }

    /// Calls `add(index, weight)` for every weight in increasing index order.
    fn for_each(&self, mut add: impl FnMut(usize, F128)) {
        match *self {
            Self::Dense { start, weights } => {
                for (i, &weight) in weights.iter().enumerate() {
                    add(start + i, weight);
                }
            }
            Self::Sparse { entries } => {
                for &(index, weight) in entries {
                    add(index, weight);
                }
            }
            Self::Tensor {
                start,
                point,
                scale,
            } => {
                for i in 0..1usize << point.len() {
                    add(start + i, scale * eq_index(point, i));
                }
            }
        }
    }
}

/// `eq(point, index)` over the low `point.len()` bits of `index`.
fn eq_index(point: &[F128], index: usize) -> F128 {
    point
        .iter()
        .enumerate()
        .map(|(bit, &r)| {
            if (index >> bit) & 1 == 1 {
                r
            } else {
                F128::one() + r
            }
        })
        .product()
}

/// A list whose roots, domains, indices and work [`LinearEquations::check`]
/// accepted.
#[derive(Debug)]
pub struct CheckedEquations<'a, V = F128> {
    list: LinearEquations<'a, V>,
}

impl<V> Clone for CheckedEquations<'_, V> {
    fn clone(&self) -> Self {
        *self
    }
}
impl<V> Copy for CheckedEquations<'_, V> {}

impl<V> CheckedEquations<'_, V> {
    /// Accepts a list whose declarations name at most the one commitment
    /// `root` with domain `domain`.
    pub fn single(&self, root: Root, domain: Domain) -> Result<(), EquationError> {
        match self.list.declared {
            [entry] if entry.root != root => Err(EquationError::ForeignRoot { declared: 0 }),
            [entry] if entry.domain.offset != domain.offset => {
                Err(EquationError::Unsupported(Unsupported::Domain))
            }
            [entry] if entry.domain != domain => {
                Err(EquationError::CommitmentDomain { declared: 0 })
            }
            [] | [_] => Ok(()),
            [_, _, ..] => Err(EquationError::Unsupported(Unsupported::JointOpening)),
        }
    }

    /// `Σ_e coefficients[e]·Σ_t ŵ_t(point)` over the terms on `root`.
    pub fn weight(
        &self,
        root: Root,
        coefficients: &[F128],
        point: &[F128],
    ) -> Result<F128, EquationError> {
        self.check_coefficients(coefficients)?;
        let mut sum = F128::zero();
        for (equation, &coefficient) in self.list.equations.iter().zip(coefficients) {
            for term in equation.terms.iter().filter(|term| term.root == root) {
                if point.len() != term.domain.log_len {
                    return Err(EquationError::Length {
                        expected: term.domain.log_len,
                        actual: point.len(),
                    });
                }
                sum += coefficient * term.coefficients.evaluate(point);
            }
        }
        Ok(sum)
    }

    /// Adds `coefficients[e]·w` to `weights[i]` for every weight `w` on
    /// coefficient `i` of `root`.
    pub fn add_weights(
        &self,
        root: Root,
        coefficients: &[F128],
        weights: &mut [F128],
    ) -> Result<(), EquationError> {
        self.check_coefficients(coefficients)?;
        for (equation, &coefficient) in self.list.equations.iter().zip(coefficients) {
            for term in equation.terms.iter().filter(|term| term.root == root) {
                let expected = term.domain.len().unwrap_or(usize::MAX);
                if weights.len() != expected {
                    return Err(EquationError::Length {
                        expected,
                        actual: weights.len(),
                    });
                }
                term.coefficients.for_each(|index, weight| {
                    if let Some(slot) = weights.get_mut(index) {
                        *slot += coefficient * weight;
                    }
                });
            }
        }
        Ok(())
    }

    fn check_coefficients(&self, coefficients: &[F128]) -> Result<(), EquationError> {
        if coefficients.len() != self.list.equations.len() {
            return Err(EquationError::Length {
                expected: self.list.equations.len(),
                actual: coefficients.len(),
            });
        }
        Ok(())
    }
}

impl CheckedEquations<'_> {
    /// `Σ_e coefficients[e]·target_e`.
    pub fn target(&self, coefficients: &[F128]) -> Result<F128, EquationError> {
        self.check_coefficients(coefficients)?;
        Ok(self
            .list
            .equations
            .iter()
            .zip(coefficients)
            .map(|(equation, &coefficient)| coefficient * equation.target)
            .sum())
    }
}

#[cfg(test)]
mod tests;
