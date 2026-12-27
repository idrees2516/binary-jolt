//! Port tensor claims closed by the family member of `reduce.cycles`: the
//! records' segments committed at their placement, the member run as a
//! standalone batch, then `open.columns` or the trace sheet fold, and the WHIR
//! opening of the committed table.

use crate::key::{segment_widths, Key};
use crate::stage::{ported, Kind};
use binary_jolt_arith::family::segments::Placement;
use binary_jolt_arith::{BitsRow, Configuration, Layout, LOG_SHEET_COLUMNS};
use binary_jolt_prover::commitment::BitsCommitmentProver;
use binary_jolt_prover::stages::hosted::{prove_standalone, HostedProver};
use binary_jolt_prover::stages::link::ports::PortRecord;
use binary_jolt_prover::stages::reduce::cycles::family::{
    column_values, evaluate, prove_columns_stream, FamilyProver,
};
use binary_jolt_transcript::event::ClearSends;
use binary_jolt_transcript::schedule::Output;
use binary_jolt_verifier::commitment::{BitsCommitmentScheme, BitsGeometry, BitsOpening};
use binary_jolt_verifier::domain::Sum;
use binary_jolt_verifier::error::BinaryJoltVerifierError;
use binary_jolt_verifier::hash_suite::HashSuite;
use binary_jolt_verifier::program::ProgramMode;
use binary_jolt_verifier::proof::stream::{ProofChannel, Stream};
use binary_jolt_verifier::stages::engine::{Hosted, HostedOnly};
use binary_jolt_verifier::stages::reduce::cycles::columns::{self, ColumnsClaim};
use binary_jolt_verifier::stages::reduce::cycles::family::{FamilyMember, TensorClaim};
use binary_jolt_verifier::stages::reduce::ports::PortFamily;
use binary_jolt_verifier::sumcheck::degree_schedule;
use binary_jolt_verifier::transcript::recorded_fixture;
use binary_jolt_verifier::verifier::SheetFold;
use binary_jolt_verifier::whir::error::WhirError;
use binary_jolt_verifier::whir::{params::ParameterSet, params::TraceOpening, WhirBits};
use jolt_field::{One, F128};
use jolt_transcript::{ClearDomain, FieldTranscript};
use std::iter::once;
use std::sync::Arc;

/// Cell `index` of a record's `segment` under the segment layout: bit
/// `index mod 64` of word lane `index / 64`, the flag of flavour `index`, or
/// indicator `index` of the pointer block.
pub fn cell(family: &PortFamily, record: &PortRecord, segment: usize, index: usize) -> bool {
    let segments = &family.segments;
    if let Some((source, _)) = segments
        .words
        .iter()
        .find(|(_, word)| word.segment == segment)
    {
        let words = record.words.iter().find(|(other, _)| other == source);
        let word = words.and_then(|(_, words)| words.get(index / 64));
        return word.is_some_and(|word| word >> (index % 64) & 1 == 1);
    }
    if segments.flags == Some(segment) {
        return record.flavour == Some(index);
    }
    let values =
        once(record.cycle).chain((0..3).map(|port| record.bases.get(port).map_or(0, |b| *b)));
    let layouts = once(&family.cycle).chain(&family.bases);
    let pointers = once(&segments.cycle).chain(&segments.bases);
    for ((pointer, layout), value) in pointers.zip(layouts).zip(values) {
        if let Some(block) = (pointer.blocks.iter()).find(|block| block.segment == segment) {
            let committed = block.columns.start + index;
            return committed < block.columns.end
                && pointer
                    .layout_column(layout, committed)
                    .is_some_and(|column| layout.encode(value).unwrap()[column] == F128::one());
        }
    }
    panic!("segment {segment} outside the family");
}

fn set(rows: &mut [BitsRow], (column, row): (usize, u64)) {
    rows[row as usize][column / 64] |= 1 << (column % 64);
}

/// Proves the port batch on `kinds` with every segment at its placement,
/// commits the records' segments beside the trace, and closes the port
/// claims through the family member. Returns whether the member grew.
fn close(kinds: &[Kind]) -> bool {
    let key = Key::new(Configuration::RV64I, ProgramMode::Committed);
    let witness = &key.prepared.witness;
    let layout = witness.layout().clone();
    let log_T = key.checked().log_T();
    let mut placement = None;
    let ported = ported(&key, kinds, false, |families| {
        let widths: Vec<Vec<u32>> = (families.iter())
            .map(|family| {
                (segment_widths(family).into_iter())
                    .map(|w| w + family.records as u32)
                    .collect()
            })
            .collect();
        let placed = placement.insert(Placement::new(&layout, log_T, &widths.concat()).unwrap());
        let mut rects = placed.rects().iter().copied();
        (widths.iter())
            .map(|widths| rects.by_ref().take(widths.len()).collect())
            .collect()
    });
    let placement = placement.unwrap();
    let (_, claims) = ported.prove(&mut recorded_fixture(b"rf-ports")).unwrap();

    let log_committed = placement.log_committed_sheets();
    let mut rows = witness.bits().to_vec();
    rows.resize((placement.committed_sheets() as usize) << log_T, [0; 4]);
    let geometries = ported.checked.port_families().families();
    for (geometry, case) in geometries.iter().zip(&ported.cases) {
        let family = &geometry.family;
        let empty = PortRecord {
            flavour: None,
            cycle: 0,
            bases: vec![0; family.bases.len()],
            words: Vec::new(),
        };
        let records = (0..1 << family.records).map(|g| case.records.get(g).unwrap_or(&empty));
        for (g, record) in records.enumerate() {
            let segments = geometry.rects.iter().zip(segment_widths(family));
            for (segment, (&rect, width)) in segments.enumerate() {
                for index in 0..1usize << width {
                    if cell(family, record, segment, index) {
                        set(&mut rows, rect.cell((index | g << width) as u64));
                    }
                }
            }
        }
    }
    let claims = [claims.keccak, claims.bigint].concat();
    for claim in &claims {
        assert_eq!(
            evaluate(claim, &rows),
            claim.value,
            "a port claim off its segments"
        );
    }

    close_claims(
        (log_T, log_committed, &layout),
        (&claims, &rows),
        &claims,
        rows.clone(),
    )
    .unwrap()
}

const STAGE: &str = "reduce.cycles";

/// The family member over the trace columns `C`, which its terminal reads.
struct Family<'a> {
    member: &'a FamilyMember,
    degrees: Vec<usize>,
    trace: &'a [F128],
}

impl Hosted<ClearDomain, F128, Vec<F128>> for Family<'_> {
    fn degrees(&self) -> &[usize] {
        &self.degrees
    }

    fn input(&self, _: &F128, _: &mut ClearDomain) -> Result<F128, BinaryJoltVerifierError> {
        Ok(self.member.input_claim())
    }

    fn terminal(
        &self,
        _: &Vec<F128>,
        point: &[F128],
        _: &mut ClearDomain,
    ) -> Result<Option<Sum<F128>>, BinaryJoltVerifierError> {
        if self.member.defers_columns() {
            return Ok(None);
        }
        Ok(Some(Sum::new(
            self.member.trace_terminal(point, self.trace)?,
        )))
    }
}

/// The verifier's first rejection while closing port claims.
#[derive(Debug)]
pub enum Rejection {
    Cycles(BinaryJoltVerifierError),
    Opening(WhirError),
}

/// Runs the family member of `reduce.cycles` on the prover's `claims` over
/// `rows`, with the verifier drawing its member from `verified`. A growing
/// member closes through `open.columns`; otherwise the verifier checks its
/// terminal from the trace columns `C`, which the trace sheet fold and `rho`
/// then open. Opens `committed` at that claim through WHIR. Returns whether
/// the member grew.
pub fn close_claims(
    (log_T, log_committed, layout): (usize, usize, &Layout),
    (claims, rows): (&[TensorClaim], &[BitsRow]),
    verified: &[TensorClaim],
    committed: Vec<BitsRow>,
) -> Result<bool, Rejection> {
    let (mut p, mut v) = (
        recorded_fixture(b"rf-columns"),
        recorded_fixture(b"rf-columns"),
    );
    let log_sheets = layout.log_sheets();
    let draw = |claims: &[TensorClaim], t: &mut _| {
        FamilyMember::draw(claims.to_vec(), log_T, log_committed, log_sheets, t)
    };
    let member = draw(claims, &mut p).unwrap();
    let family: Box<dyn HostedProver> = Box::new(FamilyProver::new(&member, rows).unwrap());
    let schedule = degree_schedule(&member.degrees()).unwrap();
    let (recorded, outcomes) = prove_standalone(vec![family], schedule.clone(), &mut p).unwrap();
    let point = &outcomes[0].point;
    let values = column_values(rows, log_committed, point).unwrap();
    let trace = &values[..member.trace_columns()];

    let checked = draw(verified, &mut v).map_err(Rejection::Cycles)?;
    if verified == claims {
        assert_eq!(checked, member);
    }
    let family = Family {
        member: &checked,
        degrees: checked.degrees(),
        trace,
    };
    let batch = HostedOnly::new(STAGE, &schedule, vec![(&family, checked.input_claim(), 0)]);
    let endpoints = batch
        .verify(&mut v, &recorded.proof, Vec::new())
        .map_err(Rejection::Cycles)?;
    let endpoint = endpoints.into_iter().next().unwrap();
    let cycle = endpoint.point.clone();
    let geometry = BitsGeometry {
        log_rows: log_T + log_committed,
    };
    let (columns_claim, folded, rho);
    let grows = checked.grows();
    let opening = if let Some(deferred) = checked.defer(endpoint).map_err(Rejection::Cycles)? {
        let mut wire = Output::default();
        let (weight, residual) = (deferred.weight, deferred.residual);
        let point = &deferred.point;
        let channels = (&mut p, &mut wire);
        let sends = &mut ClearSends;
        let _ = prove_columns_stream(
            &member, rows, point, trace, weight, residual, channels, sends,
        )
        .unwrap();
        let bytes = wire.into_bytes();
        let mut channel = ProofChannel {
            stream: Stream::new(&bytes, 0),
            transcript: v,
        };
        let verified = columns::verify_stream(&deferred, trace, &mut channel, &mut ClearDomain);
        v = channel.transcript;
        let (q, partials) = verified.map_err(Rejection::Cycles)?;
        columns_claim = ColumnsClaim::at(point, &q, partials);
        columns_claim.opening()
    } else {
        let _ = SheetFold::new(layout, trace, point, &mut p).unwrap();
        let _ = p.challenge_vector(LOG_SHEET_COLUMNS).unwrap();
        folded = SheetFold::new(layout, trace, &cycle, &mut v).map_err(Rejection::Cycles)?;
        rho = v.challenge_vector(LOG_SHEET_COLUMNS).unwrap();
        BitsOpening {
            geometry,
            column_point: &rho,
            row_point: &folded.row_point,
            columns: &folded.columns,
        }
    };
    let bits: Arc<[BitsRow]> = committed.into();
    let (parameters, mode) = (ParameterSet::default(), TraceOpening::Public);
    let (mut commit, mut retain) = (
        recorded_fixture(b"rf-commit"),
        recorded_fixture(b"rf-commit"),
    );
    let (commitment, state) = WhirBits::commit(
        &(),
        HashSuite::Sha3_256,
        &parameters,
        geometry,
        mode,
        &bits,
        &mut commit,
    )
    .unwrap();
    let retained = WhirBits::verify_commit(
        &(),
        HashSuite::Sha3_256,
        geometry,
        mode,
        &commitment,
        &mut retain,
    )
    .unwrap();
    let proof = WhirBits::open(&(), state, &opening, &mut p).unwrap();
    WhirBits::verify_opening(&(), retained, &opening, &proof, &mut v)
        .map_err(Rejection::Opening)?;
    Ok(grows)
}

// keep: (a) port claims on trace-sheet segments close through the trace terminal and the opening
#[test]
fn one_sheet_closes_port_claims_through_the_trace_opening() {
    assert!(!close(&[Kind::Mulmod {
        records: 1,
        live: 2
    }]));
}

// keep: (a) port claims on growth-sheet segments close through open.columns and the opening
#[test]
fn growth_sheet_closes_port_claims_through_open_columns() {
    assert!(close(&[
        Kind::Keccak { records: 3 },
        Kind::Mulmod {
            records: 2,
            live: 3
        }
    ]));
}
