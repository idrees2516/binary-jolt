//! Concrete address phase of public bytecode read checking.

use crate::proof::DimensionedRelation;
use binary_jolt_arith::{Bytecode, Configuration, Grid, Layout, SHEET_COLUMNS};
use jolt_field::{JoltField, One, Zero, F128};
use jolt_protocol_traits::claims::{InputClaims, SumcheckChallenges};
use jolt_protocol_traits::expr::SymbolicSumcheck;
use jolt_transcript::{ClaimDomain, ClearDomain, FieldTranscript};
use jolt_verifier::stages::relations::ConcreteSumcheck;
use jolt_verifier::VerifierError;

use super::verify::{term_error, HaltEndpoint};
use crate::claims::bytecode_read::{
    BytecodeConsumer, BytecodeReadAddressSymbolic, FamilyOccupancy, FinalRow,
};
pub use crate::claims::bytecode_read::{
    BytecodeReadAddressChallenges, BytecodeReadAddressInputClaims, BytecodeReadAddressOutputClaims,
};
use crate::domain::{affine_with, Factor, StageDomain};
use crate::error::BinaryJoltVerifierError;
use crate::ids::{
    BytecodeAddressDerived, BytecodeChallenge, ChallengeId, DerivedId, OpeningId, FAMILY,
};
use crate::points::{self, PointsError, WordLift};
pub use crate::public::bytecode::BytecodeReadPoints;
use crate::public::bytecode::{BytecodeWeights, HaltSuccessor};
use crate::statement::check_final_pc;
use std::{collections::BTreeSet, sync::Arc};

/// Address relation over a low-variable-first bytecode index, using earlier router and state points.
#[derive(Clone)]
pub struct BytecodeReadAddress<F: JoltField> {
    symbolic: BytecodeReadAddressSymbolic,
    configuration: Configuration,
    extent: u64,
    points: BytecodeReadPoints<F>,
    lift: Arc<WordLift<F>>,
    entry_pc: F,
    final_pc: Option<F>,
    final_index: Option<usize>,
    straddle: Option<F>,
    stall: Option<(usize, F)>,
}

impl<F: JoltField> BytecodeReadAddress<F> {
    /// Constructs an address relation with the public program and, on a clear row, an
    /// aligned, in-range final PC, whose row's membership the sumcheck proves. A
    /// zero-knowledge row passes none: its endpoint lanes carry the PC and its endpoint
    /// lookup checks the row.
    pub fn new(
        pc_base: u64,
        log_K_bytecode: usize,
        points: BytecodeReadPoints<F>,
        entry_pc: u64,
        final_pc: Option<u64>,
        configuration: Configuration,
        extent: u64,
    ) -> Result<Self, BinaryJoltVerifierError> {
        Bytecode::check_aperture(pc_base, extent, log_K_bytecode, configuration)
            .map_err(PointsError::from)
            .map_err(term_error)?;
        let grid = Grid::for_configuration(pc_base, extent, configuration);
        let index = (final_pc.map(|pc| check_final_pc(&grid, log_K_bytecode, pc))).transpose()?;
        let mut relation =
            Self::for_geometry(log_K_bytecode, points, configuration).map_err(term_error)?;
        relation.extent = extent;
        relation.entry_pc = relation.lift.evaluate(entry_pc);
        relation.final_index = index;
        if let Some(final_pc) = final_pc {
            return Ok(relation.with_endpoint(final_pc));
        }
        relation.symbolic.final_row = FinalRow::Lookup;
        relation.final_pc = None;
        Ok(relation)
    }

    /// Sets the Next term's endpoint `L(final_pc)·eq(r_3, T−1)`. Of a zero-knowledge row,
    /// only the prover knows the PC.
    pub(crate) fn with_endpoint(mut self, final_pc: u64) -> Self {
        self.final_pc = Some(self.at_last(self.lift.evaluate(final_pc)));
        self
    }

    /// `value·eq(r_3, T−1)`.
    fn at_last(&self, value: F) -> F {
        (self.points.r_3.iter()).fold(value, |value, q| value * *q)
    }

    fn eq_final(&self, point: &[F]) -> Result<F, VerifierError> {
        points::eq_index(point, self.final_index()?).map_err(term_error)
    }

    fn halt_coefficient(code: u8) -> F {
        F::from_bytes_le_reduced(&HaltSuccessor::coefficient(code).to_le_bytes())
    }

    /// Keeps endpoint membership at the real text successor while correcting
    /// the public Next term at the last real row of a padded chunk.
    pub(super) fn with_cut(
        mut self,
        final_pc: u64,
        t_c: u64,
        pc_out: u64,
    ) -> Result<Self, BinaryJoltVerifierError> {
        let last = 1_u64 << self.points.r_3.len();
        if t_c == 0 || t_c >= last {
            return Err(BinaryJoltVerifierError::ContinuationStatement { check: 2 });
        }
        let endpoint = self.lift.evaluate(final_pc);
        self.final_pc = Some(
            self.at_last(endpoint)
                + points::eq_index(&self.points.r_3, (t_c - 1) as usize).map_err(term_error)?
                    * (self.lift.evaluate(pc_out) + endpoint),
        );
        Ok(self)
    }

    /// Admits the native and family consumer inventories. An empty
    /// family's lane claim is zero, and an absent memory family contributes no tag.
    pub(super) fn for_geometry(
        log_K_bytecode: usize,
        points: BytecodeReadPoints<F>,
        configuration: Configuration,
    ) -> Result<Self, PointsError> {
        if !(1..=configuration.max_log_bytecode()).contains(&log_K_bytecode) {
            return Err(PointsError::Dimension {
                expected: configuration.max_log_bytecode(),
                actual: log_K_bytecode,
            });
        }
        points.validate_for(configuration)?;
        let lift = Arc::new(WordLift::new(&points.r_bit)?);
        Ok(Self {
            symbolic: Self::symbolic_with((log_K_bytecode, configuration)),
            configuration,
            extent: 0,
            points,
            lift,
            entry_pc: F::zero(),
            final_pc: Some(F::zero()),
            final_index: None,
            straddle: None,
            stall: None,
        })
    }

    /// Aligned, in-range final index; membership is proved by the sumcheck and static opening.
    pub fn final_index(&self) -> Result<usize, VerifierError> {
        self.final_index
            .ok_or(VerifierError::StageClaimSumcheckFailed {
                stage: "BytecodeReadAddress".to_owned(),
                reason: "dimension-only relation has no final PC".to_owned(),
            })
    }

    /// Connects the advice consumer to its producer when an advice family is occupied.
    #[must_use]
    pub fn with_occupancy(mut self, occupancy: FamilyOccupancy) -> Self {
        self.symbolic.occupancy = occupancy;
        self
    }

    pub(crate) fn with_straddle(mut self, claim: F) -> Self {
        self.straddle = Some(claim);
        self.with_straddle_shape()
    }

    /// The address input supplies the straddle handle separately from the public draws.
    #[must_use]
    pub fn with_straddle_shape(mut self) -> Self {
        self.symbolic.straddle = true;
        self
    }

    /// Sets a zero-knowledge prover's final bytecode index `h` and stall read `p(r_3)`,
    /// which its input claim weighs by `ω`.
    #[must_use]
    pub fn with_stall(mut self, index: usize, read: F) -> Self {
        self.stall = Some((index, read));
        self
    }

    /// The final bytecode index that [`Self::with_stall`] set.
    pub fn stall_index(&self) -> Option<usize> {
        self.stall.map(|(index, _)| index)
    }

    pub(crate) fn with_halt_check(mut self, panic: bool) -> Self {
        self.symbolic.final_row = FinalRow::Halt(panic);
        self
    }

    /// The panic bit whose halt the address sumcheck authenticates at the final
    /// PC, or `None` when it checks only validity or nothing.
    pub fn halt(&self) -> Option<bool> {
        match self.symbolic.final_row {
            FinalRow::Halt(panic) => Some(panic),
            FinalRow::Valid | FinalRow::Lookup => None,
        }
    }

    /// Whether the address claim checks the final row.
    pub fn checks_final_row(&self) -> bool {
        self.symbolic.checks_final_row()
    }

    /// Returns the earlier low-variable-first points used by public bytecode folds.
    pub fn public_points(&self) -> &BytecodeReadPoints<F> {
        &self.points
    }
    /// Prepares challenge-weighted public folds at this relation's checked low-variable-first points, sharing its bit-weight table.
    /// The coefficients must be this batch's draws; point or table allocation failures return `PointsError`.
    pub fn public_weights(
        &self,
        coefficients: &BytecodeReadAddressChallenges<F>,
    ) -> Result<BytecodeWeights<F>, PointsError> {
        let family = BytecodeConsumer::present(self.configuration, self.symbolic.occupancy)
            .into_iter()
            .filter(|(_, claim)| *claim != BytecodeConsumer::Exit);
        if coefficients.exit.is_some() != self.configuration.ap()
            || !family.eq(coefficients
                .family
                .iter()
                .map(|&(coefficient, claim, _)| (coefficient, claim)))
        {
            return Err(PointsError::BytecodeConfiguration {
                configuration: self.configuration,
            });
        }
        BytecodeWeights::with_lift(
            self.configuration,
            self.extent,
            &self.points,
            coefficients,
            coefficients.consumers(),
            self.symbolic.occupancy.pair,
            Arc::clone(&self.lift),
        )
    }

    /// Consumed word, selector and update points have low-variable-first fixed coordinates followed by their upstream cycle point.
    pub fn input_points(&self) -> BytecodeReadAddressInputClaims<Vec<F>> {
        let mut points = self.points.input_points(self.configuration);
        let occupancy = self.symbolic.occupancy;
        if occupancy.advice {
            points.advice = Some(self.points.r_3.clone());
        }
        if occupancy.pair {
            let read = points::reflect_register(&self.points.a_reg, &self.points.r_4);
            points.pair = Some(self.points.r_4.clone());
            points.rs1_reflected = Some(points::reflect_register(
                self.points
                    .a_reg
                    .get(..Configuration::RV64I.log_register_count())
                    .unwrap_or_default(),
                &self.points.r_4,
            ));
            points.rs2_reflected = Some(read.clone());
            points.rd_read_reflected = Some(read);
            points.rd_write_reflected = Some(points::reflect_register(
                &self.points.a_reg,
                &self.points.r_5,
            ));
        }
        points
    }
}

impl BytecodeReadAddress<F128> {
    pub(super) fn straddle(&self) -> Option<&F128> {
        self.straddle.as_ref()
    }

    /// The input claim. A zero-knowledge row passes its `endpoint`, exactly when the relation
    /// has no public one, and the final PC term is `L(f)·eq(r_3, T−1)` of its private bits `f`.
    /// The stall term `ω·p(r_3)` takes `p` from the endpoint, or from the prover's
    /// [`Self::with_stall`].
    pub(crate) fn input_in<D: StageDomain>(
        &self,
        domain: &D,
        values: &BytecodeReadAddressInputClaims<D::Value>,
        straddle: Option<&D::Value>,
        endpoint: Option<&HaltEndpoint<D::Value>>,
        challenges: &BytecodeReadAddressChallenges<F128>,
    ) -> Result<D::Value, VerifierError> {
        let missing = |id| VerifierError::MissingStageClaimDerived {
            id: DerivedId::BytecodeReadAddress(id).into(),
        };
        if self.symbolic.straddle != straddle.is_some() {
            return Err(missing(BytecodeAddressDerived::StraddleFold));
        }
        if self.final_pc.is_some() == endpoint.is_some() {
            return Err(missing(BytecodeAddressDerived::FinalPc));
        }
        let final_pc = endpoint.map(|endpoint| {
            let bits = endpoint.f.iter().zip(self.lift.weights());
            let lift = bits.fold(domain.constant(F128::zero()), |sum, (bit, &w)| {
                domain.add_scaled(&sum, bit, w)
            });
            domain.scale(&lift, self.at_last(F128::one()))
        });
        let input = affine_with(
            domain,
            &self.symbolic.input_expression(),
            |id| values.resolve_cell(id),
            challenges,
            |id| {
                if *id == DerivedId::BytecodeReadAddress(BytecodeAddressDerived::StraddleFold) {
                    return straddle
                        .zip(challenges.straddle)
                        .map(|(value, weight)| Factor::Private(domain.scale(value, weight)))
                        .ok_or(VerifierError::MissingStageClaimDerived { id: (*id).into() });
                }
                let final_id = DerivedId::BytecodeReadAddress(BytecodeAddressDerived::FinalPc);
                if let Some(value) = final_pc.as_ref().filter(|_| *id == final_id) {
                    return Ok(Factor::Private(value.clone()));
                }
                self.derive_input_term(id, challenges).map(Factor::Public)
            },
        )?;
        let stall = match (endpoint, self.stall) {
            (Some(endpoint), None) => Some(endpoint.p.clone()),
            (None, Some((_, read))) => Some(domain.constant(read)),
            (None, None) => None,
            (Some(_), Some(_)) => return Err(missing(BytecodeAddressDerived::FinalPc)),
        };
        match (stall, challenges.stall) {
            (Some(read), Some(weight)) => Ok(domain.add_scaled(&input, &read, weight)),
            (None, None) => Ok(input),
            _ => Err(missing(BytecodeAddressDerived::FinalPc)),
        }
    }
}

impl<F: JoltField> BytecodeReadAddress<F> {
    pub(crate) fn expected_in<D: ClaimDomain<F>>(
        &self,
        domain: &D,
        address: &D::Value,
        columns: &[D::Value],
        point: &[F],
        challenges: &BytecodeReadAddressChallenges<F>,
    ) -> Result<D::Value, VerifierError> {
        if !self.checks_final_row() {
            return Ok(address.clone());
        }
        let id = ChallengeId::BytecodeReadAddress(BytecodeChallenge::Kappa);
        let kappa = challenges
            .resolve_challenge(&id)
            .ok_or(VerifierError::MissingStageClaimChallenge { id: id.into() })?;
        let eq_final = self.eq_final(point)?;
        let membership =
            self.symbolic
                .membership(domain.constant(F::zero()), |sum, lane, code| {
                    let value =
                        columns
                            .get(lane)
                            .ok_or_else(|| VerifierError::MissingOpeningClaim {
                                id: BytecodeReadAddressOutputClaims::<F>::column_id(lane).into(),
                            })?;
                    Ok::<_, VerifierError>(if code == 0 {
                        domain.add(&sum, value)
                    } else {
                        domain.add(&sum, &domain.scale(value, Self::halt_coefficient(code)))
                    })
                })?;
        Ok(domain.add(address, &domain.scale(&membership, kappa * eq_final)))
    }
}

impl<F: JoltField> ConcreteSumcheck<F> for BytecodeReadAddress<F> {
    fn instance_point_offset(&self, batch_num_vars: usize) -> Result<usize, VerifierError> {
        Self::point_offset(self.rounds(), batch_num_vars)
    }

    type Symbolic = BytecodeReadAddressSymbolic;
    const EXTERNAL_ID_FAMILY: Option<&'static str> = Some(FAMILY);
    fn symbolic(&self) -> &Self::Symbolic {
        &self.symbolic
    }
    /// Draws the seventeen native coefficients, then the consumer coefficients
    /// in tag order, then the straddle coefficients if the batch has straddle claims,
    /// then `ω` on a zero-knowledge row.
    fn draw_challenges<T: FieldTranscript<F>>(
        &self,
        transcript: &mut T,
    ) -> Result<BytecodeReadAddressChallenges<F>, VerifierError> {
        let native = (0..17)
            .map(|_| transcript.challenge())
            .collect::<Result<Vec<_>, _>>()?;
        let mut challenges =
            BytecodeReadAddressChallenges::from_transcript_values(native.into_iter())?;
        for (coefficient, claim) in
            BytecodeConsumer::present(self.configuration, self.symbolic.occupancy)
        {
            let value = transcript.challenge()?;
            if claim == BytecodeConsumer::Exit {
                challenges.exit = Some(value);
            } else {
                challenges.family.push((coefficient, claim, value));
            }
        }
        challenges.straddle = self
            .symbolic
            .straddle
            .then(|| transcript.challenge())
            .transpose()?;
        challenges.stall = (!self.checks_final_row())
            .then(|| transcript.challenge())
            .transpose()?;
        Ok(challenges)
    }

    /// The input expression's value plus, on a zero-knowledge row, `ω·p(r_3)`.
    fn input_claim(
        &self,
        values: &BytecodeReadAddressInputClaims<F>,
        challenges: &BytecodeReadAddressChallenges<F>,
    ) -> Result<F, VerifierError> {
        let input = self.symbolic.input_expression::<F>().try_evaluate(
            |id| {
                (values.resolve_input(id))
                    .ok_or(VerifierError::MissingOpeningClaim { id: (*id).into() })
            },
            |id| {
                (challenges.resolve_challenge(id))
                    .ok_or(VerifierError::MissingStageClaimChallenge { id: (*id).into() })
            },
            |id| self.derive_input_term(id, challenges),
        )?;
        match (self.stall, challenges.stall) {
            (Some((_, read)), Some(weight)) => Ok(input + read * weight),
            (None, None) => Ok(input),
            _ => Err(VerifierError::MissingStageClaimDerived {
                id: DerivedId::BytecodeReadAddress(BytecodeAddressDerived::FinalPc).into(),
            }),
        }
    }
    fn wire_output_openings(&self) -> BTreeSet<OpeningId> {
        // The remaining lanes feed batch `reduce.cycles`'s weights and the static opening.
        BytecodeReadAddressOutputClaims::<F>::opening_ids(SHEET_COLUMNS).collect()
    }
    fn derive_opening_points(
        &self,
        point: &[F],
        _inputs: &BytecodeReadAddressInputClaims<Vec<F>>,
    ) -> Result<BytecodeReadAddressOutputClaims<Vec<F>>, VerifierError> {
        if point.len() != self.rounds() {
            return Err(VerifierError::StageClaimSumcheckFailed {
                stage: "BytecodeReadAddress".to_owned(),
                reason: PointsError::Dimension {
                    expected: self.rounds(),
                    actual: point.len(),
                }
                .to_string(),
            });
        }
        Ok(BytecodeReadAddressOutputClaims {
            address_claim: point.to_vec(),
            columns: vec![point.to_vec()],
        })
    }
    #[expect(
        clippy::wildcard_enum_match_arm,
        reason = "foreign derived ids fail closed as missing claims"
    )]
    fn derive_input_term(
        &self,
        id: &DerivedId,
        challenges: &BytecodeReadAddressChallenges<F>,
    ) -> Result<F, VerifierError> {
        match id {
            DerivedId::BytecodeReadAddress(BytecodeAddressDerived::EntryPc) => Ok(self.entry_pc),
            DerivedId::BytecodeReadAddress(BytecodeAddressDerived::FinalPc) => self
                .final_pc
                .ok_or(VerifierError::MissingStageClaimDerived { id: (*id).into() }),
            DerivedId::BytecodeReadAddress(BytecodeAddressDerived::StraddleFold) => self
                .straddle
                .zip(challenges.straddle)
                .map(|(value, weight)| value * weight)
                .ok_or(VerifierError::MissingStageClaimDerived { id: (*id).into() }),
            _ => Err(VerifierError::MissingStageClaimDerived { id: (*id).into() }),
        }
    }
    fn expected_output(
        &self,
        _inputs: &BytecodeReadAddressInputClaims<Vec<F>>,
        values: &BytecodeReadAddressOutputClaims<F>,
        points: &BytecodeReadAddressOutputClaims<Vec<F>>,
        challenges: &BytecodeReadAddressChallenges<F>,
    ) -> Result<F, VerifierError> {
        self.expected_in(
            &ClearDomain,
            &values.address_claim,
            &values.columns,
            &points.address_claim,
            challenges,
        )
    }

    fn derive_output_term(
        &self,
        id: &DerivedId,
        _inputs: &BytecodeReadAddressInputClaims<Vec<F>>,
        outputs: &BytecodeReadAddressOutputClaims<Vec<F>>,
        _challenges: &BytecodeReadAddressChallenges<F>,
    ) -> Result<F, VerifierError> {
        if *id == DerivedId::BytecodeReadAddress(BytecodeAddressDerived::EqFinal) {
            return self.eq_final(&outputs.address_claim);
        }
        if let DerivedId::BytecodeReadAddress(BytecodeAddressDerived::HaltCoefficient(code)) = *id {
            return Ok(Self::halt_coefficient(code));
        }
        Err(VerifierError::MissingStageClaimDerived { id: (*id).into() })
    }
}

impl<F: JoltField> DimensionedRelation<F> for BytecodeReadAddress<F> {
    type Dimensions = (usize, Configuration);

    fn symbolic_with(dimensions: Self::Dimensions) -> Self::Symbolic {
        BytecodeReadAddressSymbolic::new(dimensions)
    }

    fn dimensions(_log_T: usize, layout: &Layout) -> Self::Dimensions {
        (layout.log_K_bytecode(), layout.configuration())
    }
}

#[cfg(all(test, feature = "test-utils"))]
#[expect(
    clippy::unwrap_used,
    clippy::indexing_slicing,
    reason = "the draw comparison reads a bounded stream and fails by assertions"
)]
mod tests {
    use super::*;
    use crate::public::routes::SHORT_VARIABLES;
    use crate::transcript::recorded_fixture;
    use binary_jolt_arith::Addon;
    use jolt_field::Zero;

    fn zero_points(configuration: Configuration) -> BytecodeReadPoints<F128> {
        BytecodeReadPoints::configured(
            configuration,
            &[F128::zero(); SHORT_VARIABLES],
            vec![F128::zero(); configuration.log_register_count()],
            vec![F128::zero(); 3],
            vec![F128::zero(); 3],
            vec![F128::zero(); 3],
        )
        .unwrap()
    }

    // keep: (e) bytecode openings omit retired lanes and reject mismatched points or coefficients
    #[test]
    fn port_bytecode_openings_omit_retired_memory_lanes_and_reject_bad_points() {
        let mixed = Configuration::RV64I
            .with(Addon::Xkeccak)
            .with(Addon::Xbigint);
        for configuration in Configuration::ALL.into_iter().chain([mixed]) {
            let relation =
                BytecodeReadAddress::for_geometry(6, zero_points(configuration), configuration)
                    .unwrap()
                    .with_occupancy(FamilyOccupancy {
                        bigint: configuration.xbigint(),
                        ..FamilyOccupancy::EMPTY
                    });
            let mut transcript = recorded_fixture(b"memory-consumers");
            let mut challenges = relation.draw_challenges(&mut transcript).unwrap();
            let consumers = challenges.consumers();
            assert!(
                consumers.iter().all(|(claim, _)| matches!(
                    claim,
                    BytecodeConsumer::Exit | BytecodeConsumer::Advice
                )),
                "{configuration}: {consumers:?}"
            );
            challenges.capture = Some(F128::zero());
            assert_eq!(
                relation.public_weights(&challenges).err().unwrap(),
                PointsError::BytecodeConfiguration { configuration }
            );
            let mut short = zero_points(configuration);
            let _coordinate = short.a_reg.pop();
            assert_eq!(
                BytecodeReadAddress::for_geometry(6, short, configuration)
                    .err()
                    .unwrap(),
                PointsError::Dimension {
                    expected: configuration.log_register_count(),
                    actual: configuration.log_register_count() - 1,
                }
            );
        }
    }

    // keep: (d) native and consumer draws keep their order with no capture draw
    #[test]
    fn bytecode_coefficients_follow_transcript_order_without_capture() {
        let mul = [BytecodeConsumer::Advice];
        for (configuration, consumers) in [
            (Configuration::RV64I, vec![]),
            (Configuration::RV64I.with(Addon::Zicclsm), vec![]),
            (Configuration::RV64I.with(Addon::M), mul.to_vec()),
            (
                Configuration::RV64I.with(Addon::Xgf128),
                vec![BytecodeConsumer::Exit, BytecodeConsumer::Advice],
            ),
            (
                Configuration::RV64I.with(Addon::M).with(Addon::Zicclsm),
                mul.to_vec(),
            ),
        ] {
            let extra = consumers.len();
            let relation =
                BytecodeReadAddress::for_geometry(6, zero_points(configuration), configuration)
                    .unwrap();
            let mut transcript = recorded_fixture(b"bytecode-coefficients");
            let challenges = relation.draw_challenges(&mut transcript).unwrap();
            let mut raw = recorded_fixture(b"bytecode-coefficients");
            let draws = (0..18 + extra)
                .map(|_| raw.challenge().unwrap())
                .collect::<Vec<F128>>();
            assert_eq!(
                [challenges.imm, challenges.store, challenges.kappa],
                [draws[0], draws[13], draws[16]],
                "{configuration}"
            );
            let expected = consumers
                .iter()
                .copied()
                .zip(draws[17..].iter().copied())
                .collect::<Vec<_>>();
            assert_eq!(challenges.consumers(), expected, "{configuration}");
            assert_eq!(
                challenges.exit,
                configuration.ap().then(|| draws[17]),
                "{configuration}"
            );
            assert_eq!(challenges.capture, None, "{configuration}");
            assert!(
                relation.public_weights(&challenges).is_ok(),
                "{configuration}"
            );
            let next: F128 = transcript.challenge().unwrap();
            assert_eq!(next, draws[17 + extra], "{configuration}");
        }
    }
}
