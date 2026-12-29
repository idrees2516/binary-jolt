//! Verifier-ordered memory member tags and memory-batch schedule validation.

use super::batch::{Batch, Step};
use super::ScheduleError;
use binary_jolt_transcript::schedule::{Failure, Op};

const MEMBERS: usize = 3;

fn invalid() -> ScheduleError {
    ScheduleError::at(0, Failure::ClaimShape)
}

#[repr(u32)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Provider {
    Ram = 1,
    Registers,
    Output,
}

/// Validates the memory-batch schedule invariants that [`Batch::declare`] does
/// not enforce: RAM/register/output provider geometry, non-empty member degrees,
/// round degree <= 4, singleton round squeezes, and `u32` index bounds.
pub(crate) fn validate(
    bits: usize,
    log_t: usize,
    order: &[Provider],
    batch: &Batch,
) -> Result<(), ScheduleError> {
    if bits > 25
        || !(1..=26).contains(&log_t)
        || !(2..=MEMBERS).contains(&order.len())
        || order.len() != batch.members.len()
        || !order.contains(&Provider::Ram)
        || !order.contains(&Provider::Registers)
        || (bits == 0 && order.contains(&Provider::Output))
        || batch.challenges.len() != bits + log_t
    {
        return Err(invalid());
    }
    let narrow = |v| u32::try_from(v).map_err(|_| invalid());
    let mut outputs = 0u32;
    for (slot, (&provider, member)) in order.iter().zip(&batch.members).enumerate() {
        if order[..slot].contains(&provider) || member.degrees.is_empty() {
            return Err(invalid());
        }
        let _ = narrow(batch.coefficients[slot])?;
        let output_count = narrow(member.outputs)?;
        outputs = outputs.checked_add(output_count).ok_or_else(invalid)?;
    }
    let ops = batch.schedule().ops();
    for (index, step) in batch.steps.iter().enumerate() {
        if let Some(Step::Round { round, degree }) = *step {
            let (squeeze, len) = ops
                .iter()
                .enumerate()
                .skip(index + 1)
                .find_map(|(sq, op)| match *op {
                    Op::Squeeze { into } if into.len != 0 => Some((sq, into.len)),
                    _ => None,
                })
                .ok_or_else(|| ScheduleError::at(index, Failure::ClaimShape))?;
            if degree > 4 || len != 1 {
                return Err(ScheduleError::at(index, Failure::ClaimShape));
            }
            let _ = narrow(index)?;
            let _ = narrow(squeeze)?;
            let _ = narrow(batch.challenges[round])?;
        }
    }
    let _ = narrow(ops.len())?;
    Ok(())
}
