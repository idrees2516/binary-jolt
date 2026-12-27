//! The port part of the router prefix exit. The cycle join takes the residual
//! with the old-word contribution and each provider's increment removed.

use crate::error::ProofDecodeError;
use jolt_field::F128;
use jolt_transcript::ClaimDomain;

#[cfg(test)]
mod tests;

/// A virtual old-word claim can require memory without a post-state target.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct ExitShape {
    pub memory: bool,
    pub increments: usize,
}
impl ExitShape {
    /// The fields of the exit: `c_native`, then `c_mem` and the increments
    /// when memory is present. Only metadata saturates; the reads do not.
    pub fn width(self) -> usize {
        if self.memory {
            self.increments.saturating_add(2)
        } else {
            1
        }
    }
}

impl From<usize> for ExitShape {
    fn from(increments: usize) -> Self {
        Self {
            memory: increments != 0,
            increments,
        }
    }
}

/// The memory target and one increment target per post-state provider.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct PortExit<V = F128> {
    pub memory: Option<V>,
    /// Ported Xbigint classes in class order, then Keccak short and sponge if present.
    pub deltas: Vec<V>,
}

/// Field count after `c_native`: `c_mem` and one increment per provider.
pub(crate) fn field_count(providers: usize) -> usize {
    usize::from(providers > 0) + providers
}

impl PortExit {
    pub fn from_fields(
        providers: impl Into<ExitShape>,
        fields: Vec<F128>,
    ) -> Result<Self, ProofDecodeError> {
        let mut fields = fields.into_iter();
        let exit = Self {
            memory: fields.next(),
            deltas: fields.collect(),
        };
        exit.check_shape(providers.into())?;
        Ok(exit)
    }

    fn check_shape(&self, shape: ExitShape) -> Result<(), ProofDecodeError> {
        if self.memory.is_some() != shape.memory
            || self.deltas.len() != shape.increments
            || (!shape.memory && shape.increments != 0)
        {
            return Err(ProofDecodeError::ProofShape);
        }
        Ok(())
    }
}

impl<V> PortExit<V> {
    /// The cycle join's input, `c_trace = c_gather + c_mem + Σ_P c_{Δ,P}`.
    pub(crate) fn trace<D: ClaimDomain<F128, Value = V>>(&self, domain: &D, gather: V) -> V {
        (self.memory.iter())
            .chain(&self.deltas)
            .fold(gather, |trace, part| domain.add(&trace, part))
    }
}
