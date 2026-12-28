#[cfg(any(test, feature = "test-utils"))]
use super::component_map::{covers, ComponentMapError};
use super::{rows, ContinuationScope, DescriptorFields, RegistrationDescriptor, ZK_BACKEND};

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

    /// The Single route of a single ZK row of the scheduled set outside BitZ (no M or
    /// Xbigint) whose trace exponents all have a checked schedule row.
    #[cfg(any(test, feature = "test-utils"))]
    pub(super) fn scheduled_zk_route(&self) -> Result<Option<Route>, ComponentMapError> {
        let Ok(set) = u8::try_from(self.parameter_set) else {
            return Ok(None);
        };
        if self.commitment_backend != ZK_BACKEND
            || self.continuation_scope != ContinuationScope::SingleOnly
            || !matches!(self.program_modes, 1 | 2)
            || self.configuration.m()
            || self.configuration.xbigint()
        {
            return Ok(None);
        }
        Ok(covers(set, self.hash_suite, self.sizes.trace_bits)?.then_some(Route::Single))
    }
}

impl RegistrationDescriptor {
    #[cfg(feature = "test-utils")]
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

    pub(crate) fn is_zero_knowledge(&self) -> bool {
        self.fields.commitment_backend == ZK_BACKEND
    }
}

impl DescriptorFields {
    pub(super) fn permits_chunk_roles(&self) -> bool {
        match self.continuation_scope {
            #[cfg(any(test, feature = "test-utils"))]
            ContinuationScope::TestChunks => true,
            ContinuationScope::Advised => true,
            // The M and Xbigint chunk exception belongs to clear rows only.
            ContinuationScope::SingleOnly => {
                self.commitment_backend != ZK_BACKEND
                    && (self.configuration.m() || self.configuration.xbigint())
            }
            ContinuationScope::SingleAdvised => false,
        }
    }
}
