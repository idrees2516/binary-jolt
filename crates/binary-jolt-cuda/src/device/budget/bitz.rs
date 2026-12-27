use binary_jolt_prover::bitz::front::PlacedGeometry;
use binary_jolt_verifier::bitz::leaves::PieceClass;

use super::Shape;
use crate::backend::bitz::{BitzError, BitzLayouts};

impl Shape {
    /// Private crate seam for placed Xbigint (X-only or mixed M+X) arithmetic
    /// and resident auxiliary WHIR declaration.
    pub(crate) fn declare_bigint_bitz(
        &mut self,
        geometry: &PlacedGeometry<'_>,
        classes: &[PieceClass],
        bytecode_rows: usize,
        resident: bool,
    ) -> Result<(), BitzError> {
        if self.bitz.is_some() {
            return Err(BitzError::Declared);
        }
        self.bitz = self.declaring(|shape| {
            BitzLayouts::declare_placed_arithmetic(
                shape,
                geometry,
                classes,
                bytecode_rows,
                resident,
            )
            .map(Some)
        })?;
        Ok(())
    }

    pub(crate) fn bitz_layouts(&self) -> Option<&BitzLayouts> {
        self.bitz.as_ref().filter(|_| self.whir.is_some())
    }
}
