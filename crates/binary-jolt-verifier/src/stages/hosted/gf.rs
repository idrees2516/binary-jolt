//! Binary multiplication's product member of the constraint sum-check.

use super::Fields;
use crate::points;
use crate::stages::engine::Hosted;
use crate::{
    domain::{StageDomain, Sum},
    error::{BinaryJoltVerifierError, ProofDecodeError},
};
use binary_jolt_arith::family::capacity::{Declared, RecordEntries};
use binary_jolt_arith::FamilyKind;
use jolt_field::F128;
use jolt_verifier::VerifierError;

/// The first three values go to the gather. The last opens the committed product term.
#[derive(Clone, Debug)]
pub struct ProductEndpoint<V = F128> {
    pub family: FamilyKind,
    pub point: Vec<F128>,
    pub values: [V; 4],
}

pub fn rounds<E: Declared>(
    records: &RecordEntries<E>,
) -> impl Iterator<Item = (FamilyKind, usize)> + '_ {
    [FamilyKind::GfMultiply, FamilyKind::CarrylessMultiply]
        .into_iter()
        .filter_map(|family| {
            let capacity = records.family_capacity(family);
            Some((family, capacity.checked_sub(1)?.bit_width() as usize))
        })
}

pub fn degrees(rounds: usize) -> Vec<usize> {
    vec![3; rounds]
}

pub(crate) fn terminal<D: StageDomain>(
    domain: &mut D,
    tau: &[F128],
    point: &[F128],
    [a, b, virtual_product, high]: &[D::Value; 4],
) -> Result<Sum<D::Value>, BinaryJoltVerifierError> {
    let weight =
        points::eq(tau, point).map_err(|error| VerifierError::StageClaimSumcheckFailed {
            stage: "spartan.outer".to_owned(),
            reason: error.to_string(),
        })?;
    let mut term = Sum::new(domain.add(virtual_product, high));
    term.add_product(domain, a.clone(), b.clone())?;
    Ok(term.scale(domain, weight))
}

/// The product member of one family, over its own point `tau`, hosted at
/// `index` among its batch's hosted members.
pub struct ProductHost<'a> {
    pub tau: &'a [F128],
    pub degrees: &'a [usize],
    pub index: usize,
}

impl<D: StageDomain, I, O: Fields<D::Value>> Hosted<D, I, O> for ProductHost<'_> {
    fn degrees(&self) -> &[usize] {
        self.degrees
    }

    fn input(&self, _: &I, domain: &mut D) -> Result<D::Value, BinaryJoltVerifierError> {
        Ok(domain.constant(F128::default()))
    }

    fn terminal(
        &self,
        outputs: &O,
        point: &[F128],
        domain: &mut D,
    ) -> Result<Option<Sum<D::Value>>, BinaryJoltVerifierError> {
        let fields = outputs
            .fields(self.index)
            .and_then(|fields| fields.try_into().ok());
        terminal(
            domain,
            self.tau,
            point,
            fields.ok_or(ProofDecodeError::ProofShape)?,
        )
        .map(Some)
    }
}
