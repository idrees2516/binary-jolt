//! Tensor claims for the flags and cycle reads at the common record endpoint.

use super::{error, KeccakPortLinkDraw, LinkGeometry, LinkOutput};
use crate::domain::StageDomain;
use crate::error::BinaryJoltVerifierError;
use crate::stages::link::keccak_port::{KeccakPortShape, KeccakSegment};
use crate::stages::reduce::cycles::family::TensorClaim;
use crate::stages::reduce::ports::{
    tensor_claims_with, EndpointField, PortEndpoint, SegmentRead, SegmentWeights,
};
use jolt_field::{Zero, F128};

impl KeccakPortShape {
    /// Binds each flag and cycle read to its committed record cells.
    pub(super) fn link_claims<D: StageDomain>(
        &self,
        geometry: &LinkGeometry,
        (draw, r_3): (&KeccakPortLinkDraw, &[F128]),
        point: &[F128],
        outputs: &[D::Value],
        domain: &mut D,
    ) -> Result<Vec<TensorClaim<D::Value>>, BinaryJoltVerifierError> {
        let segment = |entry| {
            self.first_segment(entry)
                .ok_or_else(|| error("an absent segment"))
        };
        let read = |segment, weights| SegmentRead { segment, weights };
        let reads = self.link_reads(draw, r_3)?;
        let layout = self.cycle_layout();
        let cycle = &geometry.port().family.segments.cycle;
        if outputs.len() != reads.len() {
            return Err(error("Keccak early output inventory").into());
        }
        let mut fields = Vec::with_capacity(outputs.len());
        let mut values = Vec::with_capacity(outputs.len());
        for ((output, value), aux) in self.link_output_iter().zip(outputs).zip(reads) {
            let (reads, value) = match (output, aux) {
                (LinkOutput::Flag(flag), _) => {
                    let mut weights = vec![F128::zero(); 2];
                    *weights
                        .get_mut(flag)
                        .ok_or_else(|| error("a flag outside the group"))? = F128::from_raw(1);
                    let weights = SegmentWeights::Columns(weights);
                    (
                        vec![read(segment(KeccakSegment::Flags)?, weights)],
                        value.clone(),
                    )
                }
                (_, None) => return Err(error("a cycle output without its read").into()),
                (
                    LinkOutput::Cycle(_) | LinkOutput::Mirror(_) | LinkOutput::Padding(_),
                    Some(aux),
                ) => {
                    let mut reads = Vec::with_capacity(cycle.blocks.len());
                    for block in &cycle.blocks {
                        let weights = cycle.block_weights(layout, block, &aux).map_err(error)?;
                        if weights.values().any(|weight| !weight.is_zero()) {
                            reads.push(read(block.segment, weights));
                        }
                    }
                    let linear = domain.add(value, &domain.constant(aux.constant()));
                    if reads.is_empty() {
                        let off = || error("a cycle read without columns off its constant").into();
                        domain.check_zero(linear).map_err(|e| D::error(e, off))?;
                        continue;
                    }
                    (reads, linear)
                }
            };
            fields.push(EndpointField {
                reads,
                functionals: Vec::new(),
                deferred: None,
            });
            values.push(value);
        }
        let endpoint = PortEndpoint {
            values,
            fields,
            record: point.to_vec(),
        };
        Ok(tensor_claims_with(geometry.port(), endpoint, false, domain).map_err(error)?)
    }
}
