//! Honest witnesses: the boundary table of a batch of field-multiplication steps.

use binary_jolt_precompile_gkr::{Boundary, HonestWitness, ProveError};
use crate::kzg::{StepTrace, BOUNDARY_WORDS, FIELD_LAYOUT};

/// Generate the honest boundary for a batch of field steps.
///
/// # Errors
/// Returns [`ProveError`] when a record's width does not match the circuit.
pub fn generate_honest(steps: &[StepTrace]) -> Result<HonestWitness, ProveError> {
    let mut rows = Vec::with_capacity(steps.len());
    for step in steps {
        if step.p.len() != 2 * FIELD_LAYOUT.limbs {
            return Err(ProveError::InputLength);
        }
        let mut row = vec![0u32; BOUNDARY_WORDS];
        row[FIELD_LAYOUT.a..FIELD_LAYOUT.a + 12].copy_from_slice(&step.a);
        row[FIELD_LAYOUT.b..FIELD_LAYOUT.b + 12].copy_from_slice(&step.b);
        row[FIELD_LAYOUT.m..FIELD_LAYOUT.m + 12].copy_from_slice(&step.m);
        row[FIELD_LAYOUT.p..FIELD_LAYOUT.p + 24].copy_from_slice(&step.p);
        row[FIELD_LAYOUT.q..FIELD_LAYOUT.q + 12].copy_from_slice(&step.q);
        row[FIELD_LAYOUT.r..FIELD_LAYOUT.r + 12].copy_from_slice(&step.r);
        rows.push(row);
    }
    Ok(HonestWitness {
        boundary: Boundary { words: rows },
    })
}
