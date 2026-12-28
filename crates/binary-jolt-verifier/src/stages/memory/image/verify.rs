//! Checked hand-off from the image reduction to RAM evaluation and static opening.

use super::{
    ImageInitEval, ImageInitEvalInputClaims, ImageInitEvalOutputClaims,
    MemoryImageBatchInputClaims, MemoryImageBatchInputPoints, MemoryImageBatchOutputClaims,
    MemoryImageBatchOutputPoints, MemoryImageBatchSumchecks,
};
use crate::commitment::{BitsCommitmentScheme, Face, FaceClaim};
use crate::error::BinaryJoltVerifierError;
use crate::points::PointsError;
use crate::proof::stream::ProofChannel;
#[cfg(any(test, feature = "test-utils"))]
use crate::proof::ImageBatchProof;
use crate::stages::memory::read::Output as MemoryReadBatchOutput;
use crate::stages::router::slots::Output as RouterSlotsBatchOutput;
use crate::domain::{affine, StageDomain, Sum};
use crate::ids::{OpeningId, PolynomialId, RelationId, StaticPolynomial};
#[cfg(any(test, feature = "test-utils"))]
use crate::stages::engine::Decoded;
use crate::stages::engine::{self, Batch, Checked, Evidence, Instance, Wire};
use crate::stages::wire::Part;
use crate::statement::CheckedInputs;
use binary_jolt_arith::{LOG_ROW_WORDS, SHEET_COLUMNS};
use binary_jolt_transcript::event::Action;
use jolt_field::F128;
use jolt_protocol_traits::claims::NoChallenges;
use jolt_sumcheck::BatchPrelude;
#[cfg(any(test, feature = "test-utils"))]
use jolt_transcript::ClearDomain;
use jolt_transcript::FieldTranscript;
use jolt_verifier::stages::relations::ConcreteSumcheck;
use jolt_verifier::VerifierError;

/// The checked image claim and its static face, with low-variable-first points.
pub struct Output<V = F128> {
    ram_initial_image: V,
    input_point: Vec<F128>,
    row_point: Vec<F128>,
    column_point: Vec<F128>,
    columns: Vec<V>,
}

impl<V> Output<V> {
    pub fn face_claim(&self) -> FaceClaim<'_, V> {
        FaceClaim {
            row_point: &self.row_point,
            column_point: &self.column_point,
            columns: &self.columns,
        }
    }
}

impl<V: Clone> Output<V> {
    pub(crate) fn checked_ram_initial_image(&self, point: &[F128]) -> Result<V, VerifierError> {
        if self.input_point != point {
            return Err(VerifierError::StageClaimSumcheckFailed {
                stage: "memory.value".to_owned(),
                reason: "image claim differs from the checked RAM address and bit point".to_owned(),
            });
        }
        Ok(self.ram_initial_image.clone())
    }
}

/// Instance and consumed points derived from the accepted value reductions.
pub struct Inputs {
    pub batch: MemoryImageBatchSumchecks<F128>,
    pub points: MemoryImageBatchInputPoints<F128>,
}

pub fn from_upstream<S: BitsCommitmentScheme>(
    checked: &CheckedInputs<'_, S>,
    router_slots: &RouterSlotsBatchOutput<impl Sized>,
    memory_read: &MemoryReadBatchOutput<impl Sized>,
) -> Result<Inputs, VerifierError> {
    let point = memory_read.final_point().map_err(term_error)?;
    let a = checked.log_K_ram();
    if point.len() != a + 6 {
        return Err(term_error(PointsError::Dimension {
            expected: a + 6,
            actual: point.len(),
        }));
    }
    let (a_ram, r_bit) = point.split_at(a);
    if router_slots.x.get(..6) != Some(r_bit) {
        return Err(VerifierError::StageClaimSumcheckFailed {
            stage: "memory.image".to_owned(),
            reason: "image bit point differs from the checked router bit point".to_owned(),
        });
    }
    let metadata = checked.preprocessing().program().metadata();
    let relation = ImageInitEval::new(
        a_ram.to_vec(),
        r_bit.to_vec(),
        metadata.image_start,
        metadata.geometry.log_image_words(),
    )
    .map_err(term_error)?;
    let points = MemoryImageBatchInputPoints {
        image_init_eval: relation.input_points(),
    };
    Ok(Inputs {
        batch: MemoryImageBatchSumchecks {
            image_init_eval: relation,
        },
        points,
    })
}

pub fn input_claims(ram_initial_image: F128) -> MemoryImageBatchInputClaims<F128> {
    MemoryImageBatchInputClaims {
        image_init_eval: ImageInitEvalInputClaims { ram_initial_image },
    }
}

impl<D: StageDomain> Batch<D> for Inputs {
    const STAGE: &'static str = "memory.image";
    type Inputs = D::Value;
    type Points = MemoryImageBatchOutputPoints<F128>;
    type Outputs = Vec<D::Value>;

    fn prelude(&self) -> Result<BatchPrelude<F128>, BinaryJoltVerifierError> {
        Ok(MemoryImageBatchSumchecks::geometry_for_image(
            self.batch.image_init_eval.rounds(),
        )?)
    }

    /// The supplied initial-image evaluation is the sole batch input.
    fn parts(&self) -> Result<(Part, Part), BinaryJoltVerifierError> {
        let sent = |width| Part {
            reads: vec![width],
            events: vec![(Action::Send, width)],
        };
        Ok((sent(1), sent(SHEET_COLUMNS)))
    }

    fn inputs<E: Evidence<D>>(
        &self,
        wire: &mut Wire<'_, D, E>,
    ) -> Result<(D::Value, Vec<D::Value>), BinaryJoltVerifierError> {
        let _raw = wire.read(1)?;
        let [image] = wire.decode_array()?;
        Ok((image.clone(), vec![image]))
    }

    fn points(
        &self,
        native_point: &[F128],
    ) -> Result<MemoryImageBatchOutputPoints<F128>, BinaryJoltVerifierError> {
        Ok(self.batch.derive_opening_points(native_point, &self.points)?)
    }

    fn outputs<E: Evidence<D>>(
        &self,
        wire: &mut Wire<'_, D, E>,
        _: &D::Value,
        _: &MemoryImageBatchOutputPoints<F128>,
    ) -> Result<Vec<D::Value>, BinaryJoltVerifierError> {
        let claims = MemoryImageBatchOutputClaims {
            image_init_eval: ImageInitEvalOutputClaims {
                columns: wire.read(SHEET_COLUMNS)?.to_vec(),
            },
        };
        self.batch.validate_output_claims(&claims)?;
        self.batch.validate_aliases(&claims)?;
        wire.decode(SHEET_COLUMNS)
    }

    fn native_terminal(
        &self,
        columns: &Vec<D::Value>,
        points: &MemoryImageBatchOutputPoints<F128>,
        domain: &mut D,
    ) -> Result<Vec<Sum<D::Value>>, BinaryJoltVerifierError> {
        let member = &self.batch.image_init_eval;
        let output = member
            .cached_output_expression()
            .ok_or_else(|| term_error(PointsError::MissingColumn { column: 0 }))?;
        let column = |id: &OpeningId| match *id {
            OpeningId {
                relation: RelationId::ImageInitEval,
                polynomial: PolynomialId::Static(StaticPolynomial::ImageColumn(lane)),
            } => columns.get(lane).cloned(),
            _ => None,
        };
        let leaves = member.leaves(&points.image_init_eval)?;
        let term = affine(domain, output, column, &NoChallenges::default(), leaves)?;
        Ok(vec![Sum::new(term)])
    }

    fn mismatch(&self) -> BinaryJoltVerifierError {
        VerifierError::StageClaimOutputMismatch { stage: 5 }.into()
    }
}

pub fn verify_stream<S: BitsCommitmentScheme, T: FieldTranscript<F128>, D: StageDomain>(
    checked: &CheckedInputs<'_, S>,
    channel: &mut ProofChannel<'_, T>,
    router_slots: &RouterSlotsBatchOutput<D::Value>,
    memory_read: &MemoryReadBatchOutput<D::Value>,
    domain: &mut D,
) -> Result<Output<D::Value>, BinaryJoltVerifierError> {
    let inputs = from_upstream(checked, router_slots, memory_read)?;
    let Checked {
        inputs: image,
        outputs: columns,
        points,
        ..
    } = engine::verify(Instance::new(&inputs)?, channel, domain)?;
    finish(&mut channel.transcript, image, inputs.points, columns, points)
}

#[cfg(any(test, feature = "test-utils"))]
pub fn verify<S: BitsCommitmentScheme, T: FieldTranscript<F128>>(
    checked: &CheckedInputs<'_, S>,
    proof: &ImageBatchProof,
    transcript: &mut T,
    router_slots: &RouterSlotsBatchOutput<impl Sized>,
    memory_read: &MemoryReadBatchOutput<impl Sized>,
) -> Result<Output, BinaryJoltVerifierError> {
    let inputs = from_upstream(checked, router_slots, memory_read)?;
    let columns = &proof.batch.values.0;
    inputs
        .batch
        .validate_output_claims(&MemoryImageBatchOutputClaims {
            image_init_eval: ImageInitEvalOutputClaims {
                columns: columns.clone(),
            },
        })?;
    let fields = std::iter::once(proof.ram_initial_image)
        .chain(columns.iter().copied())
        .collect();
    let mut evidence = Decoded::new("MemoryImageBatch", transcript, &proof.batch.rounds, fields);
    let Checked {
        inputs: image,
        outputs: columns,
        points,
        ..
    } = engine::verify(Instance::new(&inputs)?, &mut evidence, &mut ClearDomain)?;
    finish(transcript, image, inputs.points, columns, points)
}

/// Completes the shared column absorption boundary after the accepted sumcheck.
/// Its complete word point projects to the static row by dropping the two word selectors.
pub fn finish<T: FieldTranscript<F128>, V>(
    transcript: &mut T,
    ram_initial_image: V,
    inputs: MemoryImageBatchInputPoints<F128>,
    columns: Vec<V>,
    points: MemoryImageBatchOutputPoints<F128>,
) -> Result<Output<V>, BinaryJoltVerifierError> {
    let point = points
        .image_init_eval
        .columns
        .first()
        .ok_or_else(|| term_error(PointsError::MissingColumn { column: 0 }))?;
    let row_point = point
        .get(LOG_ROW_WORDS..)
        .ok_or_else(|| {
            term_error(PointsError::Dimension {
                expected: LOG_ROW_WORDS,
                actual: point.len(),
            })
        })?
        .to_vec();
    let column_point = crate::transcript::static_columns(transcript, Face::Image)?;
    Ok(Output {
        ram_initial_image,
        input_point: inputs.image_init_eval.ram_initial_image,
        row_point,
        column_point,
        columns,
    })
}

pub(super) fn term_error(error: PointsError) -> VerifierError {
    VerifierError::StageClaimSumcheckFailed {
        stage: "memory.image".to_owned(),
        reason: error.to_string(),
    }
}
