//! CUDA probes used by the hardware conformance tests.

#![cfg(feature = "cuda-probe")]

use std::ffi::{c_int, c_void};
use std::io::{Error, Result};

extern "C" {
    fn bjg_test_fold(src: *const c_void, dst: *mut c_void, n: usize) -> c_int;
}

fn status(code: c_int) -> Result<()> {
    if code == 0 {
        Ok(())
    } else {
        Err(Error::other(format!("CUDA probe returned status {code}")))
    }
}

/// Runs the constant-fold regression using the production field header.
pub fn fold(input: &[u128]) -> Result<Vec<u128>> {
    let mut output = vec![0; input.len()];
    if input.is_empty() {
        return Ok(output);
    }
    // SAFETY: the host slices are disjoint and each spans input.len() u128s.
    // The probe completes both copies synchronously before returning.
    let code = unsafe {
        bjg_test_fold(
            input.as_ptr().cast(),
            output.as_mut_ptr().cast(),
            input.len(),
        )
    };
    status(code)?;
    Ok(output)
}
