#![cfg(feature = "cuda")]

use super::GpuError;

// keep: (a) a real CUDA error becomes the proof's sticky sync error
#[test]
#[ignore = "device suite: cargo nextest run --run-ignored only -p binary-jolt-cuda (5090 rental)"]
fn cuda_fault_is_sticky() -> Result<(), GpuError> {
    use crate::device::ffi::cuda_set_device;
    use crate::device::{Device, Shape};
    let device = Device::new(0, &Shape::new(0, 1, Vec::new()))?;
    let ctx = device.begin()?;
    let result = ctx.selected(|_, state| {
        // SAFETY: CUDA reports an invalid ordinal as an error status.
        state.check("cudaSetDevice", unsafe { cuda_set_device(i32::MAX) })
    });
    assert!(matches!(result, Err(GpuError::Device(_))));
    assert_eq!(ctx.sync(), result);
    Ok(())
}
