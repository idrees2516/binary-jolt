use super::{admit, fits, GpuError, OpError, Shape};
use crate::device::PlanError;
use std::error::Error;

// keep: (a) a session admits only the allocated shape, unchanged
#[test]
fn session_admits_only_the_allocated_plan() -> Result<(), Box<dyn Error>> {
    let declare = || -> Result<Shape, PlanError> {
        let mut shape = Shape::new(10, 1, Vec::new());
        let _ = shape.table::<u64>(64, 0..=2)?;
        Ok(shape)
    };
    let (mut allocated_shape, foreign) = (declare()?, declare()?);
    let allocated = fits(&allocated_shape)?;
    assert_eq!(allocated.bytes(), fits(&foreign)?.bytes());
    assert_eq!(admit(&allocated, &allocated_shape, None), Ok(()));
    assert_eq!(
        admit(&allocated, &allocated_shape, Some(&allocated)),
        Ok(())
    );
    let refused = Err(GpuError::Op(OpError::ForeignPlan));
    assert_eq!(admit(&allocated, &foreign, None), refused);
    assert_eq!(admit(&allocated, &foreign, Some(&allocated)), refused);
    let _ = allocated_shape.table::<u64>(64, 3..=3)?;
    assert_eq!(admit(&allocated, &allocated_shape, None), refused);
    assert_eq!(
        admit(&allocated, &allocated_shape, Some(&allocated)),
        refused
    );
    assert!(super::bitz::check_placement(true, true, false).is_err());
    assert!(super::bitz::check_placement(true, false, true).is_err());
    Ok(())
}

// keep: (a) after refusing a foreign shape the allocated shape opens a usable session
#[cfg(feature = "cuda")]
#[test]
#[ignore = "device suite: cargo nextest run --run-ignored only -p binary-jolt-cuda (5090 rental)"]
fn allocated_shape_opens_a_usable_session() -> Result<(), Box<dyn Error>> {
    use crate::{CudaBackend, DeviceTable};
    let mut shape = Shape::new(10, 1, Vec::new());
    let id = shape.table::<u64>(4, 0..=2)?;
    let mut foreign = Shape::new(10, 1, Vec::new());
    let _ = foreign.table::<u64>(4, 0..=2)?;
    let backend = CudaBackend::new(0, &shape)?;
    let refused = Some(GpuError::Op(OpError::ForeignPlan));
    assert_eq!(backend.session(&foreign).err(), refused);
    let session = backend.session(&shape)?;
    let table = DeviceTable::from_host(session.context(), id, &[1, 2, 3, 4])?;
    assert_eq!(table.to_host()?, [1, 2, 3, 4]);
    Ok(())
}
