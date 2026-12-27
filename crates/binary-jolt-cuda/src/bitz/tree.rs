mod workspace;

use crate::error::CudaError;
use binary_jolt_verifier::bitz::plan::Layer;
use thiserror::Error;

#[derive(Debug, Error)]
pub enum BitzTreeError {
    #[error("product layer does not match the resident bits, bases, point, or planner geometry")]
    Geometry,
    #[error(transparent)]
    Device(#[from] CudaError),
}

pub(crate) mod folded;
