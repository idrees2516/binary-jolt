//! Immutable family-ranked RAM inputs shared by replay, Keccak and Read.

pub use binary_jolt_arith::keccak::KeccakPartition;
use binary_jolt_isa::{KeccakCall, PortCall};
use binary_jolt_prover::state::ProofScope;
use binary_jolt_verifier::HashSuite;

use super::{invalid, ScheduleError};

/// Completion stamp written by the device replay scatter into word 2 of the receipt.
pub const REPLAY_COMPLETE: u64 = 0x5a32_444f_4e45;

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

/// Record offsets are in ISA port order. A KeccakF record reserves the
/// same message slots as KeccakFXor so both can share one ranked stream.
pub trait KeccakPartitionExt: Sized {
    fn old_words(self) -> usize;
    fn delta_words(self) -> usize;
    fn stride(self) -> usize;
    fn offsets(
        self,
        call: KeccakCall,
        port: usize,
        lane: usize,
    ) -> Result<(usize, Option<usize>), ScheduleError>;
}

impl KeccakPartitionExt for KeccakPartition {
    fn old_words(self) -> usize {
        self.ports().map(|p| p.words).sum()
    }

    fn delta_words(self) -> usize {
        self.writer().map_or(0, |(_, p)| p.words)
    }

    fn stride(self) -> usize {
        self.old_words() + self.delta_words()
    }

    fn offsets(
        self,
        call: KeccakCall,
        port: usize,
        lane: usize,
    ) -> Result<(usize, Option<usize>), ScheduleError> {
        if Self::of(call) != self {
            return Err(invalid());
        }
        let mut old = 0;
        let mut delta = self.old_words();
        for (p, spec) in PortCall::Keccak(call).ports().enumerate() {
            if p == port && lane < spec.words {
                return Ok((old + lane, spec.access.writes().then_some(delta + lane)));
            }
            old += spec.words;
            if spec.access.writes() {
                delta += spec.words;
            }
        }
        Err(invalid())
    }
}
