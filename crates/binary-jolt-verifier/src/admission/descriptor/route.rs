#[cfg(any(test, feature = "test-utils"))]
use super::component_map::{carry_mode, covers, joins, keccak_rows};
#[cfg(any(test, feature = "test-utils"))]
use super::contains;
use super::{rows, ContinuationScope, DescriptorFields, RegistrationDescriptor, ZK_BACKEND};
#[cfg(any(test, feature = "test-utils"))]
use crate::admission::AdmissionError;
#[cfg(any(test, feature = "test-utils"))]
use crate::bitz::plan::{zk_schedule, BitzVersion, IntegerShape, ZkInputs, ZkSchedule};
#[cfg(any(test, feature = "test-utils"))]
use crate::whir::lanes::PRICED_ADVICE_BYTES;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Route {
    Single,
    AdvisedChunks,
    AdvisedSingle,
    SingleAdvice,
    #[cfg(any(test, feature = "test-utils"))]
    TestChunks,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum RecordForm {
    Empty,
    Exact,
    Declared,
}

impl DescriptorFields {
    pub(super) fn record_form(&self) -> RecordForm {
        if self.record_domains.is_empty() {
            return RecordForm::Empty;
        }
        let Some(trace_max) = self.sizes.trace_bits.checked_ilog2() else {
            return RecordForm::Declared;
        };
        let trace_max = trace_max as u8;
        if self
            .record_domains
            .iter()
            .all(|domain| rows::record_domain(domain.key, trace_max).as_ref() == Ok(domain))
        {
            RecordForm::Exact
        } else {
            RecordForm::Declared
        }
    }

    pub(super) fn classify_route(&self) -> Option<Route> {
        // Only the experimental policy routes a ZK row, through its schedule.
        if self.commitment_backend == ZK_BACKEND {
            return None;
        }
        match self.continuation_scope {
            ContinuationScope::SingleOnly => Some(Route::Single),
            #[cfg(any(test, feature = "test-utils"))]
            ContinuationScope::TestChunks => Some(Route::TestChunks),
            ContinuationScope::Advised => (self.program_modes == 2
                && self.configuration.zicclsm()
                && self.record_form() == RecordForm::Exact)
                .then_some(Route::AdvisedChunks),
            ContinuationScope::SingleAdvised => {
                if self.program_modes != 2 {
                    return None;
                }
                if self.configuration.xbigint() && self.record_form() == RecordForm::Exact {
                    Some(Route::AdvisedSingle)
                } else {
                    Some(Route::SingleAdvice)
                }
            }
        }
    }

    /// Whether the row is a committed ZK row, whose trace opens joined with the static
    /// table.
    pub(super) fn joins_static(&self) -> bool {
        self.commitment_backend == ZK_BACKEND && self.program_modes & 2 != 0
    }

    /// The route of a single ZK row of the scheduled set whose trace exponents all have a
    /// checked schedule row: Single, or, outside BitZ (no M or Xbigint), the advice route of
    /// a committed program whose advice cap the trace rows price. With M or Xbigint each
    /// proof's BitZ schedule comes from [`RegistrationDescriptor::bitz_zk_schedule`].
    #[cfg(any(test, feature = "test-utils"))]
    pub(super) fn scheduled_zk_route(&self) -> Result<Option<Route>, AdmissionError> {
        let Ok(set) = u8::try_from(self.parameter_set) else {
            return Ok(None);
        };
        let bitz = self.bitz();
        let route = match (self.continuation_scope, self.program_modes) {
            (ContinuationScope::SingleOnly, 1 | 2) => Route::Single,
            (ContinuationScope::SingleAdvised, 2) if !bitz => Route::SingleAdvice,
            _ => return Ok(None),
        };
        if self.commitment_backend != ZK_BACKEND {
            return Ok(None);
        }
        let cap = self.statement_caps.advice_bytes_max;
        if route == Route::SingleAdvice && cap > PRICED_ADVICE_BYTES {
            let limit = PRICED_ADVICE_BYTES;
            return Err(AdmissionError::AdviceUnpriced { cap, limit });
        }
        let trace_bits = self.sizes.trace_bits;
        let mode = carry_mode(route, self.program_modes, bitz);
        let keccak = keccak_rows(self.configuration);
        let joined = !self.joins_static() || joins((mode, keccak), trace_bits);
        let covered = covers((mode, 0, keccak), set, self.hash_suite, trace_bits)?;
        Ok((covered && joined).then_some(route))
    }
}

impl RegistrationDescriptor {
    pub fn route(&self) -> Option<Route> {
        self.route
    }

    /// Advised continuations check the aggregate record budget before schedule selection.
    pub fn uses_joint_continuation_budget(&self) -> bool {
        self.route == Some(Route::AdvisedChunks)
    }

    /// Selects the committed Single route with advised Xbigint record domains.
    pub fn is_advised_single(&self) -> bool {
        self.route == Some(Route::AdvisedSingle)
    }

    pub fn requires_advice_envelope(&self) -> bool {
        self.uses_joint_continuation_budget() || self.is_advised_single()
    }

    pub fn supports_single_advice(&self) -> bool {
        match self.route {
            Some(Route::AdvisedChunks | Route::AdvisedSingle | Route::SingleAdvice) => true,
            Some(Route::Single) => {
                self.fields.program_modes == 2 && self.fields.configuration.xbigint()
            }
            #[cfg(any(test, feature = "test-utils"))]
            Some(Route::TestChunks) => false,
            None => false,
        }
    }

    pub fn permits_chunk_roles(&self) -> bool {
        self.fields.permits_chunk_roles()
    }

    pub fn is_zero_knowledge(&self) -> bool {
        self.fields.commitment_backend == ZK_BACKEND
    }

    /// The BitZ schedule of one proof of this admitted ZK row at a trace exponent it admits:
    /// the row's record law on `shape`, then [`zk_schedule`] under the provisional inputs.
    /// `None` without records.
    #[cfg(any(test, feature = "test-utils"))]
    pub fn bitz_zk_schedule(
        &self,
        shape: &IntegerShape,
    ) -> Result<Option<ZkSchedule>, AdmissionError> {
        let log_T = usize::from(shape.log_T);
        let scheduled =
            self.route == Some(Route::Single) && contains(self.fields.sizes.trace_bits, log_T);
        if !self.is_zero_knowledge() || !scheduled {
            return Err(AdmissionError::RouteUndefined);
        }
        self.validate_reserved_counts(&shape.counts, shape.log_T)?;
        let version = if self.fields.configuration.xbigint() {
            BitzVersion::XBIGINT
        } else {
            BitzVersion::DEFAULT
        };
        Ok(zk_schedule(
            shape,
            &version,
            &ZkInputs::provisional(&version),
        )?)
    }
}

impl DescriptorFields {
    /// Whether the configuration has M or Xbigint, whose integer arithmetic takes BitZ.
    pub(super) fn bitz(&self) -> bool {
        self.configuration.m() || self.configuration.xbigint()
    }

    pub(super) fn permits_chunk_roles(&self) -> bool {
        match self.continuation_scope {
            #[cfg(any(test, feature = "test-utils"))]
            ContinuationScope::TestChunks => true,
            ContinuationScope::Advised => true,
            // The M and Xbigint chunk exception belongs to clear rows only.
            ContinuationScope::SingleOnly => self.commitment_backend != ZK_BACKEND && self.bitz(),
            ContinuationScope::SingleAdvised => false,
        }
    }
}
