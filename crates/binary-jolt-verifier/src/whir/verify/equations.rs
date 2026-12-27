//! The WHIR gate for linear requests. The specs batch equations with joint
//! weights that the ZK finalizer draws once, after the targets are bound under
//! the opening tag at submission. This scheme has no finalizer yet, so it
//! checks a non-empty list and rejects it before any transcript event.

use super::super::{merkle::Digest, params::Schedule};
use super::WhirVerifierState;
use crate::commitment::LinearOpeningRequest;
use crate::error::BinaryJoltVerifierError;
use binary_jolt_arith::linear::{
    CheckedEquations, Domain, EquationError, LinearEquations, Unsupported,
};

impl Schedule {
    /// Checks a linear request against the one commitment `root` that this
    /// schedule opens. The work bound is `(μ + 1)·2^μ`, the cost of
    /// evaluating one dense weight over all `2^μ` committed coefficients;
    /// the admitted row's exponent fixes `μ`. `None` is the empty list.
    pub fn check_equations<'a>(
        &self,
        list: LinearEquations<'a>,
        root: Digest,
    ) -> Result<Option<CheckedEquations<'a>>, EquationError> {
        if list.is_empty() {
            return Ok(None);
        }
        let mu = self.mu();
        let bound = u32::try_from(mu)
            .ok()
            .and_then(|shift| 1usize.checked_shl(shift))
            .and_then(|len| len.checked_mul(mu + 1))
            .unwrap_or(usize::MAX);
        let checked = list.check(bound)?;
        checked.single(root, Domain::clear(mu))?;
        Ok(Some(checked))
    }

    /// Accepts only the empty list: a committed program's request is
    /// [`Unsupported::StaticJoin`], and a list that passes
    /// [`Self::check_equations`] is [`Unsupported::Scheme`]. It takes no
    /// transcript, so both sides reject before any event.
    pub fn clear_equations(
        &self,
        list: LinearEquations<'_>,
        root: Digest,
        statics: bool,
    ) -> Result<(), EquationError> {
        if list.is_empty() {
            return Ok(());
        }
        if statics {
            return Err(EquationError::Unsupported(Unsupported::StaticJoin));
        }
        let _checked = self.check_equations(list, root)?;
        Err(EquationError::Unsupported(Unsupported::Scheme))
    }
}

impl WhirVerifierState {
    pub(super) fn clear_equations(
        &self,
        linear: &LinearOpeningRequest<'_>,
    ) -> Result<(), BinaryJoltVerifierError> {
        let statics = linear.request.statics.is_some();
        self.context
            .schedule()
            .clear_equations(linear.equations, self.root, statics)
            .map_err(|error| BinaryJoltVerifierError::Opening(Box::new(error)))
    }
}
