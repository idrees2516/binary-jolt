//! K retains the prepared Z receipt and the two ranked sources through regeneration.
use std::rc::Rc;

use super::{Identity, KeccakGkrError, Plan, Source, BAD};
pub use crate::device::schedule::ram::ports::history::HistoryIdentity;
use crate::device::DeviceTable;

#[derive(Clone)]
pub struct History {
    pub(super) identity: Identity,
    pub(super) source: [Source; 2],
    pub(super) counts: [u32; 2],
    pub(super) counters: [[u16; 2]; 2],
    capacity: [u32; 2],
    pub(super) lowest: u64,
    pub(super) trace_bits: u32,
    pub(super) ram_bits: u32,
    pub(super) fault: u64,
    pub(super) completion: u64,
    pub(super) invocation: u64,
    leases: Option<Rc<Leases>>,
}

struct Leases {
    expected: HistoryIdentity,
    bits: [u32; 2],
    invocation: DeviceTable<u64>,
    failure: DeviceTable<u32>,
    _completion: DeviceTable<u64>,
}

impl Plan {
    pub fn with_history(mut self, expected: HistoryIdentity) -> Result<Self, KeccakGkrError> {
        expected.check().map_err(|_| BAD)?;
        if self.expected_history.is_some()
            || self.identity.statement != expected.statement
            || self.identity.generation != expected.generation
            || self.identity.cut != expected.cut
            || self.identity.suite != u64::from(expected.suite.id())
            || self.layout.lowest_address() != expected.lowest_address
            || self.layout.log_K_ram() != expected.address_bits as usize
        {
            return Err(BAD);
        }
        self.expected_history = Some(expected);
        Ok(self)
    }
}

impl History {
    pub(super) fn validate(&self, plan: &Plan) -> Result<(), KeccakGkrError> {
        if self.identity != plan.identity
            || self.capacity != plan.live
            || self
                .counts
                .into_iter()
                .zip(plan.live)
                .any(|(n, cap)| n > cap)
            || !(1..=26).contains(&self.trace_bits)
            || !(1..=25).contains(&self.ram_bits)
            || u64::from(self.counts[0]) + u64::from(self.counts[1]) > 1u64 << self.trace_bits
        {
            return Err(BAD);
        }
        match self.leases.as_deref() {
            Some(l)
                if plan.placement.is_some()
                    && Some(l.expected) == plan.expected_history
                    && l.bits == plan.bits =>
            {
                Ok(())
            }
            #[cfg(test)]
            None => Ok(()),
            _ => Err(BAD),
        }
    }

    pub(super) fn check_stream(&self, stream: u64) -> Result<(), KeccakGkrError> {
        match self.leases.as_deref() {
            Some(l) if stream == l.invocation.ctx.device().compute.addr() as u64 => Ok(()),
            #[cfg(test)]
            None => Ok(()),
            _ => Err(BAD),
        }
    }

    pub(super) fn fault_bytes(&self) -> usize {
        self.leases.as_ref().map_or(3, |l| l.failure.len()) * size_of::<u32>()
    }
}

#[cfg(all(test, feature = "test-utils"))]
mod tests;
