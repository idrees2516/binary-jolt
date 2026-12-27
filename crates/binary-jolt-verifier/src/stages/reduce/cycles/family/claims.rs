//! The shared family-claims accumulator of the `reduce.cycles` family member: binary-family,
//! Keccak and M producers each register their tensor claims here, and the
//! list is drawn in global kind order whatever the hosting schedule.

use super::{terminal::TerminalPlan, TensorClaim};
use crate::bitz::bridge::bigint_record::BigintRecordReduction;
use crate::bitz::bridge::certificate::PointerCertificate;
use crate::{domain::StageDomain, error::BinaryJoltVerifierError};
use crate::stages::link::binary;
use crate::stages::link::keccak::{RoutedClaims, Routing};
use crate::stages::reduce::ports::{DeferredPortFamily, PortFamilies};
use crate::statement::FamilyDescriptor;
use binary_jolt_arith::integer::placement::RecordPlacement;
use binary_jolt_arith::FamilyKind;
use jolt_field::F128;
use jolt_verifier::VerifierError;
use std::collections::BTreeMap;
use std::ops::Range;
use std::sync::{Arc, Mutex};

fn failure(reason: impl Into<String>) -> BinaryJoltVerifierError {
    VerifierError::StageClaimSumcheckFailed {
        stage: "family.claims".to_owned(),
        reason: reason.into(),
    }
    .into()
}

/// Completed claims retain their family until all producers finish, then draw
/// coefficients in global key order regardless of their hosting schedule.
pub struct FamilyClaims<V = F128> {
    groups: Vec<(u16, Vec<TensorClaim<V>>)>,
    deferred: Vec<(u16, Vec<DeferredPortFamily<V>>)>,
}

/// The ordered claims, the deferred port families and their draw schedule.
type Split<V> = (Vec<TensorClaim<V>>, Vec<DeferredPortFamily<V>>, Vec<(usize, usize)>);

impl<V> Default for FamilyClaims<V> {
    fn default() -> Self {
        Self {
            groups: Vec::new(),
            deferred: Vec::new(),
        }
    }
}

impl<V> FamilyClaims<V> {
    /// Registers the unified M table's authenticated pointer reads.
    pub fn extend_integer(
        &mut self,
        placement: &RecordPlacement,
        claims: Vec<TensorClaim<V>>,
    ) -> Result<(), BinaryJoltVerifierError> {
        if claims.len() != PointerCertificate::planned_read_count(placement)
            || self
                .groups
                .iter()
                .any(|(kind, _)| *kind == FamilyKind::IntegerM.code())
        {
            return Err(failure(
                "integer tensor registration disagrees with the descriptor",
            ));
        }
        if !claims.is_empty() {
            self.groups.push((FamilyKind::IntegerM.code(), claims));
        }
        Ok(())
    }

    pub fn extend_integer_advice(
        &mut self,
        claims: Vec<TensorClaim<V>>,
    ) -> Result<(), BinaryJoltVerifierError> {
        if !claims.is_empty() {
            self.groups
                .iter_mut()
                .find(|(kind, _)| *kind == FamilyKind::IntegerM.code())
                .ok_or_else(|| failure("integer advice precedes its pointer registration"))?
                .1
                .extend(claims);
        }
        Ok(())
    }

    pub fn extend_binary(
        &mut self,
        descriptor: &FamilyDescriptor,
        claims: Vec<TensorClaim<V>>,
    ) -> Result<(), BinaryJoltVerifierError> {
        let mut claims = claims.into_iter();
        for shape in binary::shapes(descriptor)? {
            let group = claims
                .by_ref()
                .take(shape.output_count())
                .collect::<Vec<_>>();
            if group.len() != shape.output_count() {
                return Err(failure("missing binary tensor claims"));
            }
            self.groups.push((shape.kind(), group));
        }
        if claims.next().is_some() {
            return Err(failure("extra binary tensor claims"));
        }
        Ok(())
    }

    #[cfg(feature = "test-utils")]
    pub(crate) fn len(&self) -> usize {
        self.groups
            .iter()
            .map(|(_, group)| group.len())
            .sum::<usize>()
            + self
                .deferred
                .iter()
                .flat_map(|(_, fams)| fams)
                .map(DeferredPortFamily::claim_count)
                .sum::<usize>()
    }

    pub fn extend_straddles(&mut self, claims: Vec<TensorClaim<V>>) {
        if !claims.is_empty() {
            self.groups.push((FamilyKind::StraddleLoad.code(), claims));
        }
    }

    /// Registers families whose claims the terminal evaluates directly, after
    /// the tensor claims of their kind.
    pub(crate) fn extend_deferred(
        &mut self,
        families: impl IntoIterator<Item = (FamilyKind, DeferredPortFamily<V>)>,
    ) {
        for (kind, family) in families {
            let kind = kind.code();
            if !self.groups.iter().any(|(known, _)| *known == kind) {
                self.groups.push((kind, Vec::new()));
            }
            match self.deferred.iter_mut().find(|(known, _)| *known == kind) {
                Some((_, known)) => known.push(family),
                None => self.deferred.push((kind, vec![family])),
            }
        }
    }

    pub(super) fn split_ordered(mut self) -> Split<V> {
        self.groups.sort_by_key(|(kind, _)| *kind);
        let mut out = Vec::with_capacity(self.groups.iter().map(|(_, g)| g.len()).sum());
        let mut deferred_out = Vec::new();
        let mut draw_schedule = Vec::with_capacity(self.groups.len());
        for (kind, claims) in self.groups {
            let t_len = claims.len();
            out.extend(claims);
            let mut d_len = 0usize;
            if let Some(pos) = self.deferred.iter().position(|(k, _)| *k == kind) {
                let (_, fams) = self.deferred.swap_remove(pos);
                d_len = fams.iter().map(DeferredPortFamily::claim_count).sum();
                deferred_out.extend(fams);
            }
            draw_schedule.push((t_len, d_len));
        }
        (out, deferred_out, draw_schedule)
    }

    pub fn extend_bigint(
        &mut self,
        claims: Vec<TensorClaim<V>>,
    ) -> Result<(), BinaryJoltVerifierError> {
        if claims.is_empty()
            || self
                .groups
                .iter()
                .any(|(kind, _)| *kind == FamilyKind::Bigint.code())
        {
            return Err(failure("invalid bigint tensor registration"));
        }
        self.groups.push((FamilyKind::Bigint.code(), claims));
        Ok(())
    }

    pub fn extend_keccak(&mut self, claims: RoutedClaims<V>) -> Result<(), BinaryJoltVerifierError> {
        if self
            .groups
            .iter()
            .any(|(kind, _)| *kind == FamilyKind::Keccak.code())
        {
            return Err(failure("duplicate Keccak tensor registration"));
        }
        self.groups.push((FamilyKind::Keccak.code(), claims.claims));
        Ok(())
    }
}

impl FamilyClaims {
    pub fn ordered(mut self) -> Vec<TensorClaim> {
        self.groups.sort_by_key(|(kind, _)| *kind);
        let mut out = Vec::new();
        for (kind, claims) in self.groups {
            out.extend(claims);
            if let Some(pos) = self.deferred.iter().position(|(k, _)| *k == kind) {
                let (_, fams) = self.deferred.swap_remove(pos);
                for fam in fams {
                    if let Ok(materialized) = fam.materialize_claims() {
                        out.extend(materialized);
                    }
                }
            }
        }
        out
    }

}

#[derive(Default)]
pub(crate) struct FamilyTerminalPlan {
    dimensions: (usize, usize),
    prefix: BTreeMap<u16, PlannedClaims>,
    suffix: BTreeMap<u16, PlannedClaims>,
    /// The Xbigint suffix with S4's split reads, which a domain without public digits sends,
    /// followed by the port claims as in `suffix`.
    split: Option<PlannedClaims>,
}

struct PlannedClaims {
    count: usize,
    terminal: Mutex<Option<Arc<TerminalPlan>>>,
}

impl FamilyTerminalPlan {
    pub(crate) fn compile(
        families: &FamilyDescriptor,
        ports: &PortFamilies,
    ) -> Result<Self, BinaryJoltVerifierError> {
        let dimensions = (
            families.log_T(),
            families.placement().log_committed_sheets(),
        );
        let mut prefix = BTreeMap::new();
        if let Some(placement) = families.integer_placement() {
            let count = PointerCertificate::planned_read_count(placement);
            if count != 0 {
                let _ = prefix.insert(FamilyKind::IntegerM.code(), PlannedClaims::new(count));
            }
        }
        for shape in binary::shapes(families)? {
            let _ = prefix.insert(
                shape.kind(),
                PlannedClaims::new(if shape.is_gf() {
                    shape.output_count()
                } else {
                    shape.record_outputs()
                }),
            );
        }
        let (mut tail, mut split) = (ports.terminal_counts()?, None);
        if let Some(placement) = families.bigint_placement() {
            let mut reads = tail.get(&FamilyKind::Bigint.code()).copied().unwrap_or_default();
            for class in placement.classes() {
                let pointer = (class.pointer())
                    .ok_or_else(|| failure("missing bigint pointer placement"))?
                    .pointer();
                *tail.entry(FamilyKind::Bigint.code()).or_default() +=
                    BigintRecordReduction::claim_count_for(pointer, false);
                reads += BigintRecordReduction::claim_count_for(pointer, true);
            }
            split = Some(PlannedClaims::new(reads));
        }
        for keccak in families.keccak_ports() {
            *tail.entry(FamilyKind::Keccak.code()).or_default() +=
                Routing::terminal_count(keccak.shape.partition());
        }
        let suffix = tail
            .into_iter()
            .map(|(kind, count)| (kind, PlannedClaims::new(count)))
            .collect();
        Ok(Self {
            dimensions,
            prefix,
            suffix,
            split,
        })
    }

    #[expect(
        clippy::type_complexity,
        reason = "internal tuple unpacks claims, terminal plan, deferred ports, and draw schedule"
    )]
    pub(super) fn bind<D: StageDomain>(
        &self,
        mut claims: FamilyClaims<D::Value>,
    ) -> Result<
        (
            Vec<TensorClaim<D::Value>>,
            TerminalPlan,
            Vec<DeferredPortFamily<D::Value>>,
            Vec<(usize, usize)>,
        ),
        BinaryJoltVerifierError,
    > {
        let mut ordered = Vec::with_capacity(claims.groups.iter().map(|(_, g)| g.len()).sum());
        let mut parts = Vec::new();
        let mut deferred_out = Vec::new();
        let mut draw_schedule = Vec::with_capacity(claims.groups.len());
        claims.groups.sort_by_key(|(kind, _)| *kind);
        for (kind, group_claims) in claims.groups {
            let group_deferred = claims
                .deferred
                .iter()
                .position(|(k, _)| *k == kind)
                .map(|pos| claims.deferred.swap_remove(pos).1)
                .unwrap_or_default();
            let deferred_count: usize = group_deferred
                .iter()
                .map(DeferredPortFamily::claim_count)
                .sum();
            let has_deferred = deferred_count != 0;
            let first = ordered.len();
            let tensor_len = group_claims.len();
            let tensor_end = first + tensor_len;
            let logical_end = tensor_end + deferred_count;
            let prefix = self.prefix.get(&kind);
            let suffix = match &self.split {
                Some(split) if kind == FamilyKind::Bigint.code() && D::PUBLIC_DIGIT.is_none() => {
                    Some(split)
                }
                _ => self.suffix.get(&kind),
            };
            let after_prefix = prefix.map_or(first, |plan| first + plan.count);
            let Some(before_suffix) = logical_end
                .checked_sub(suffix.map_or(0, |plan| plan.count))
                .filter(|&before| after_prefix <= before)
            else {
                return Err(failure("terminal claim group disagrees with its plan"));
            };
            ordered.extend(group_claims);
            deferred_out.extend(group_deferred);
            draw_schedule.push((tensor_len, deferred_count));
            if let Some(plan) = prefix {
                if after_prefix > tensor_end {
                    return Err(failure("terminal claim prefix disagrees with its plan"));
                }
                let range = first..after_prefix;
                let terminal = plan.bind(&ordered, range.clone(), self.dimensions)?;
                parts.push((range, terminal));
            }
            let gap_end = before_suffix.min(tensor_end);
            if after_prefix < gap_end {
                let gap = after_prefix..gap_end;
                let claims = ordered
                    .get(gap.clone())
                    .ok_or_else(|| failure("invalid terminal claim range"))?;
                let plan =
                    TerminalPlan::new_instance(claims, self.dimensions.0, self.dimensions.1)?;
                parts.push((gap, Arc::new(plan)));
            }
            if let Some(plan) = suffix {
                let suffix_start = before_suffix.min(tensor_end);
                if suffix_start < tensor_end {
                    let range = suffix_start..tensor_end;
                    let terminal = if has_deferred {
                        let slice = ordered
                            .get(range.clone())
                            .ok_or_else(|| failure("invalid terminal claim range"))?;
                        Arc::new(TerminalPlan::new(
                            slice,
                            self.dimensions.0,
                            self.dimensions.1,
                        )?)
                    } else {
                        plan.bind(&ordered, range.clone(), self.dimensions)?
                    };
                    parts.push((range, terminal));
                }
            }
        }
        Ok((
            ordered,
            TerminalPlan::partitioned(parts),
            deferred_out,
            draw_schedule,
        ))
    }
}

impl PlannedClaims {
    fn new(count: usize) -> Self {
        Self {
            count,
            terminal: Mutex::new(None),
        }
    }

    // These claims' rectangles, window kinds, and point sharing come from the
    // admitted shape. Bind their first instance without synthesizing dummy reads.
    fn bind<V>(
        &self,
        claims: &[TensorClaim<V>],
        range: Range<usize>,
        (log_t, log_sheets): (usize, usize),
    ) -> Result<Arc<TerminalPlan>, BinaryJoltVerifierError> {
        let claims = claims
            .get(range)
            .ok_or_else(|| failure("invalid terminal claim range"))?;
        let mut terminal = self
            .terminal
            .lock()
            .map_err(|_| failure("terminal plan cache poisoned"))?;
        if let Some(plan) = &*terminal {
            // The Node guest also enables test-utils for fixture admission.
            #[cfg(all(feature = "test-utils", not(target_arch = "riscv64")))]
            if TerminalPlan::new(claims, log_t, log_sheets)? != **plan {
                return Err(failure("admitted and bound terminal geometry differ"));
            }
            return Ok(Arc::clone(plan));
        }
        let plan = Arc::new(TerminalPlan::new(claims, log_t, log_sheets)?);
        *terminal = Some(Arc::clone(&plan));
        Ok(plan)
    }
}

// keep: (c) the d digits and J each draw once across all spans, after the variable claims
#[cfg(test)]
#[test]
#[expect(clippy::unwrap_used, reason = "the fixture covers aligned rank spans")]
fn bigint_terminal_suffix_excludes_variable_claims() {
    use super::{FamilyMember, TensorRead, Window};
    use crate::transcript::recorded_fixture;
    use binary_jolt_arith::family::segments::Rect;
    use jolt_field::F128;
    use jolt_transcript::{ClearDomain, FieldTranscript, Transcript};

    let digits = 8;
    let mut plan = FamilyTerminalPlan {
        dimensions: (4, 0),
        ..Default::default()
    };
    let _ = plan
        .suffix
        .insert(FamilyKind::Bigint.code(), PlannedClaims::new(digits + 1));
    let claim = |i: usize| TensorClaim {
        value: F128::from_raw(i as u128),
        reads: [(0, 3), (8, 2), (12, 0)]
            .map(|(row, log_rows)| TensorRead {
                rect: Rect {
                    column: i,
                    row,
                    log_columns: 0,
                    log_rows,
                },
                windows: vec![Window::Eq(vec![F128::from_raw(3); log_rows as usize])],
                omitted: Vec::new(),
            })
            .into(),
    };
    for extra in [0, 1, 3] {
        let claims: Vec<_> = (0..extra)
            .map(|i| claim(32 + i))
            .chain((0..=digits).map(claim))
            .collect();
        let mut transcript = recorded_fixture(b"bigint-terminal");
        let mut expected = recorded_fixture(b"bigint-terminal");
        for claim in &claims {
            transcript.append(&claim.value);
            expected.append(&claim.value);
        }
        let mut groups = FamilyClaims::default();
        groups.extend_bigint(claims).unwrap();
        let member = FamilyMember::draw_admitted::<ClearDomain, _>(
            groups,
            Some(&plan),
            (4, 0, 0),
            &mut transcript,
        )
        .unwrap();
        assert_eq!(member.gammas().len(), extra + digits + 1);
        for &gamma in member.gammas() {
            assert_eq!(gamma, expected.challenge().unwrap());
        }
    }
}
