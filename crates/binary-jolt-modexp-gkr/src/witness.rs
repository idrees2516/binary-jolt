//! Honest witnesses: the boundary table of a batch of modular-multiplication steps.
//!
//! One instance contributes the step's `7·limbs` words: the operands `A`, `B`,
//! `M`, the product `P`, the quotient `Q` and the remainder `R`, in the kernel's
//! multiplication layout. The caller commits the words as the bit table
//! `Q(instance, word, bit)` through the kernel's padded table.

use binary_jolt_precompile_gkr::{Boundary, HonestWitness, ProveError};
use crate::modexp::{StepTrace, BOUNDARY_WORDS, STEP_LAYOUT};

/// Generate the honest boundary for a batch of steps.
///
/// # Errors
/// Returns [`ProveError`] when a step record's width does not match the circuit.
pub fn generate_honest(steps: &[StepTrace]) -> Result<HonestWitness, ProveError> {
    let mut rows = Vec::with_capacity(steps.len());
    for step in steps {
        if step.a.len() != 8 || step.b.len() != 8 || step.m.len() != 8
            || step.p.len() != 16 || step.q.len() != 8 || step.r.len() != 8
        {
            return Err(ProveError::InputLength);
        }
        let mut row = vec![0u32; BOUNDARY_WORDS];
        row[STEP_LAYOUT.a..STEP_LAYOUT.a + 8].copy_from_slice(&step.a);
        row[STEP_LAYOUT.b..STEP_LAYOUT.b + 8].copy_from_slice(&step.b);
        row[STEP_LAYOUT.m..STEP_LAYOUT.m + 8].copy_from_slice(&step.m);
        row[STEP_LAYOUT.p..STEP_LAYOUT.p + 16].copy_from_slice(&step.p);
        row[STEP_LAYOUT.q..STEP_LAYOUT.q + 8].copy_from_slice(&step.q);
        row[STEP_LAYOUT.r..STEP_LAYOUT.r + 8].copy_from_slice(&step.r);
        rows.push(row);
    }
    Ok(HonestWitness {
        boundary: Boundary { words: rows },
    })
}
