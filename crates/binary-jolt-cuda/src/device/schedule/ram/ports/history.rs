//! Immutable family-ranked RAM inputs shared by replay, Keccak and Read.

use binary_jolt_prover::state::ProofScope;
use binary_jolt_verifier::HashSuite;

use super::{invalid, ScheduleError};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct HistoryIdentity {
    pub proof: ProofScope,
    pub cut: u64,
    pub generation: u64,
    pub statement: [u8; 32],
    pub program: [u8; 32],
    pub descriptor: [u8; 32],
    pub suite: HashSuite,
    pub incoming: [u8; 32],
    pub lowest_address: u64,
    pub address_bits: u32,
    pub log_t: u32,
}

impl HistoryIdentity {
    pub fn check(&self) -> Result<(), ScheduleError> {
        if !(1..=26).contains(&self.log_t)
            || !(1..=25).contains(&self.address_bits)
            || !self.lowest_address.is_multiple_of(8)
            || self
                .lowest_address
                .checked_add((8u64 << self.address_bits) - 1)
                .is_none()
        {
            return Err(invalid());
        }
        Ok(())
    }
}
