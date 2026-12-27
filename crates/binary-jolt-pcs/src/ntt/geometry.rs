//! Dimensions of a position-major additive code.

use crate::commit::power;
#[cfg(doc)]
use binary_jolt_verifier::whir::code::Domain;
use binary_jolt_verifier::whir::{
    error::{checked_product, WhirError, WhirPart},
    field::{OpeningElement, OpeningField},
    lanes::transform_span,
    params::MAX_DOMAIN_VARIABLES,
};
use std::marker::PhantomData;

/// Each lane has a logical prefix followed by extra coefficients in the same
/// additive basis. The transform zero-extends each lane to its span and
/// evaluates it at every code position of the encoder's [`Domain`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct EncoderGeometry<F = OpeningElement> {
    logical_positions: usize,
    extra_positions: usize,
    transform_span: usize,
    code_positions: usize,
    lanes: usize,
    field: PhantomData<F>,
}

impl<F: OpeningField> EncoderGeometry<F> {
    /// All positions are per lane. The lane count and code size must be powers
    /// of two. The coefficient count need only fit in the code domain.
    pub fn new(
        logical_positions: usize,
        extra_positions: usize,
        lanes: usize,
        code_positions: usize,
    ) -> Result<Self, WhirError> {
        if logical_positions == 0 {
            return Err(WhirError::Shape {
                part: WhirPart::FinalValues,
                expected: 1,
                actual: 0,
            });
        }
        Self::check_power_of_two(lanes)?;
        Self::check_power_of_two(code_positions)?;
        let d = code_positions.ilog2() as usize;
        let limit = MAX_DOMAIN_VARIABLES.min(F::BINARY_BITS);
        if d > limit {
            return Err(WhirError::Shape {
                part: WhirPart::Levels,
                expected: limit,
                actual: d,
            });
        }
        let transform_span = logical_positions
            .checked_add(extra_positions)
            .and_then(transform_span)
            .ok_or(WhirError::LengthOverflow {
                part: WhirPart::FinalValues,
            })?;
        if transform_span > code_positions {
            return Err(WhirError::Shape {
                part: WhirPart::FinalValues,
                expected: code_positions,
                actual: transform_span,
            });
        }
        let _message_len = checked_product(WhirPart::FinalValues, &[logical_positions, lanes])?;
        let _code_len = checked_product(WhirPart::Leaves, &[code_positions, lanes])?;
        Ok(Self {
            logical_positions,
            extra_positions,
            transform_span,
            code_positions,
            lanes,
            field: PhantomData,
        })
    }

    fn check_power_of_two(size: usize) -> Result<(), WhirError> {
        if !size.is_power_of_two() {
            return Err(WhirError::Shape {
                part: WhirPart::Leaves,
                expected: size.checked_next_power_of_two().unwrap_or(usize::MAX),
                actual: size,
            });
        }
        Ok(())
    }

    pub(crate) fn clear(c: usize, d: usize, lanes: usize) -> Result<Self, WhirError> {
        // The clear constructor reports invalid lanes before a shift overflow on 32-bit hosts.
        Self::check_power_of_two(lanes)?;
        Self::new(
            power(WhirPart::Leaves, c)?,
            0,
            lanes,
            power(WhirPart::Leaves, d)?,
        )
    }

    pub fn logical_positions(&self) -> usize {
        self.logical_positions
    }

    pub fn extra_positions(&self) -> usize {
        self.extra_positions
    }

    /// Number of coefficients per lane before transform padding.
    pub fn coefficient_positions(&self) -> usize {
        self.logical_positions + self.extra_positions
    }

    pub fn transform_span(&self) -> usize {
        self.transform_span
    }

    pub fn code_positions(&self) -> usize {
        self.code_positions
    }

    pub fn lanes(&self) -> usize {
        self.lanes
    }

    pub(crate) fn transform_log(&self) -> usize {
        self.transform_span.ilog2() as usize
    }

    pub(crate) fn code_log(&self) -> usize {
        self.code_positions.ilog2() as usize
    }

    pub(super) fn cosets(&self) -> usize {
        self.code_positions / self.transform_span
    }

    pub(crate) fn code_len(&self) -> usize {
        self.code_positions * self.lanes
    }
}
