#[cfg(all(target_os = "zkvm", feature = "test-utils"))]
use super::census;
#[cfg(all(feature = "observe-openings", not(target_os = "zkvm")))]
use super::entry::{record_geometry, record_opening};
use super::{
    memory::Memory, reduce, CycleSession, Replayed, RouterSession, SheetFold, VerifiedChunk,
};
use crate::advice::AdviceError;
use crate::bitz::auxiliary::{self, AuxError, AuxPending};
use crate::bitz::front::FrontError;
use crate::commitment::{
    BitsCommitmentScheme, BitsGeometry, BitsOpening, Face, OpeningRequest, StaticOpening,
};
use crate::continuation::{self, Requests};
use crate::domain::{StageDomain, TraceRead};
use crate::error::{BinaryJoltVerifierError, ProofDecodeError};
#[cfg(all(target_os = "zkvm", feature = "node-row-profile"))]
use crate::node_row_profile::{RowPhase, Span};
use crate::points;
use crate::proof::stream::ProofChannel;
#[cfg(all(feature = "test-utils", not(target_os = "zkvm")))]
use crate::proof::stream::{ProofReads, ReadSection};
use crate::stages::memory::cut;
use crate::stages::{
    memory::{
        bytecode as memory_bytecode, image as memory_image, prefix as memory_prefix,
        records as memory_records,
    },
    reduce::cycles::{
        columns::{self, ColumnsClaim},
        family::TensorClaim,
        verify::Reduced,
    },
};
use crate::statement::CheckedInputs;
use crate::transcript::SessionTranscript;
use crate::whir::{error::WhirError, merkle::MerkleScratch, verify::WhirVerifierState, WhirBits};
use binary_jolt_arith::{LOG_SHEET_COLUMNS, SHEET_COLUMNS};
use jolt_field::{Zero, F128};

/// The trace claim and the memory claims that the stages leave for the
/// openings, with the rest of the session.
pub(super) struct Stages<'wire, T, St, V> {
    channel: ProofChannel<'wire, T>,
    state: St,
    genesis: Option<WhirVerifierState>,
    auxiliary: Option<AuxPending<V>>,
    memory: Memory<V>,
    trace: TraceClaim<V>,
}

impl<'wire, T, St, V> Stages<'wire, T, St, V> {
    pub(super) fn into_parts(self) -> Replayed<'wire, T, St, V> {
        Replayed {
            transcript: self.channel.transcript,
            stream: self.channel.stream,
            trace: self.state,
            auxiliary: self.auxiliary,
        }
    }
}

/// The weights `eq(column_point, c)` of the sheet's columns `c`.
fn column_weights(column_point: &[F128]) -> Vec<F128> {
    let weight = |c| points::eq_bits(column_point, c);
    (0..SHEET_COLUMNS).map(weight).collect()
}

/// The read claim `Σ_c weights[c]·columns[c]` on `domain`.
fn read_claim<D: StageDomain>(domain: &D, columns: &[D::Value], weights: &[F128]) -> D::Value {
    let zero = domain.constant(F128::zero());
    (columns.iter().zip(weights)).fold(zero, |sum, (column, &weight)| {
        domain.add_scaled(&sum, column, weight)
    })
}

/// The trace opening's points and its column values.
struct TraceClaim<V> {
    log_rows: usize,
    column_point: Vec<F128>,
    row_point: Vec<F128>,
    columns: Vec<V>,
}

/// [`finish_stages`] and then [`open`] on the clear claims.
pub(super) fn verify_stream<
    S: BitsCommitmentScheme,
    T: SessionTranscript,
    D: StageDomain<Value = F128>,
>(
    checked: &CheckedInputs<'_, S>,
    router: RouterSession<'_, '_, T, S::VerifierState>,
    cycles: CycleSession,
    memory: Memory,
    integer_claims: Option<Vec<TensorClaim>>,
    scratch: &mut MerkleScratch,
    domain: &mut D,
) -> Result<(T, VerifiedChunk), BinaryJoltVerifierError> {
    let stages = finish_stages(checked, router, cycles, memory, integer_claims, domain)?;
    open(checked, stages, scratch)
}

/// `reduce.cycles`, the column continuation or sheet fold and a zero-knowledge row's
/// endpoint lookup and stall, cut, records and advice hosts, through the last draw before the openings.
pub(super) fn finish_stages<
    'wire,
    S: BitsCommitmentScheme,
    T: SessionTranscript,
    D: StageDomain,
>(
    checked: &CheckedInputs<'_, S>,
    mut router: RouterSession<'_, 'wire, T, S::VerifierState, D::Value>,
    cycles: CycleSession<D::Value>,
    mut memory: Memory<D::Value>,
    integer_claims: Option<Vec<TensorClaim<D::Value>>>,
    domain: &mut D,
) -> Result<Stages<'wire, T, S::VerifierState, D::Value>, BinaryJoltVerifierError> {
    record!(stage("reduce.cycles"));
    let result = reduce::verify_stream(
        checked,
        &mut router,
        cycles,
        &mut memory,
        integer_claims,
        domain,
    );
    record!(sync(&router.channel.transcript));
    let Reduced {
        output,
        deferred,
        columns,
        ..
    } = result?;
    record!(stage("open"));
    let RouterSession {
        mut channel,
        phases,
        trace: state,
        log_rows,
        genesis,
        auxiliary,
        ..
    } = router;
    phases.finish()?;
    let trace = if let Some(deferred) = deferred {
        let (q, partials) = columns::verify_stream(&deferred, &columns, &mut channel, domain)
            .map_err(|error| reduce::in_batch(error, "open.columns"))?;
        let claim = ColumnsClaim::at(&deferred.point, &q, partials);
        TraceClaim {
            log_rows: claim.row_point.len(),
            column_point: claim.column_point,
            row_point: claim.row_point,
            columns: claim.columns,
        }
    } else {
        let folded = SheetFold::fold(
            checked.layout(),
            &columns,
            &output.point,
            &mut channel.transcript,
            &*domain,
        )?;
        TraceClaim {
            log_rows,
            column_point: channel.transcript.challenge_vector(LOG_SHEET_COLUMNS)?,
            row_point: folded.row_point,
            columns: folded.columns.into_owned(),
        }
    };
    domain.oblige_trace(|domain| {
        let value = read_claim(domain, &trace.columns, &column_weights(&trace.column_point));
        let read = TraceRead::Columns {
            row_point: trace.row_point.clone(),
            column_point: trace.column_point.clone(),
        };
        (value, read)
    });
    let geometry = checked.static_geometry();
    let bytecode = memory
        .bytecode
        .face_claim()
        .map(|claim| (Face::Bytecode, claim));
    let image = memory
        .image
        .as_ref()
        .map(|image| (Face::Image, image.face_claim()));
    let faces = bytecode.into_iter().chain(image);
    let faces = faces.filter_map(|(face, claim)| Some((geometry?.face_offset(face), claim)));
    for (start, claim) in faces {
        let weights = column_weights(claim.column_point);
        domain.oblige_trace(|domain| {
            let value = read_claim(domain, claim.columns, &weights);
            let row_point = claim.row_point.to_vec();
            (
                value,
                TraceRead::Face {
                    start,
                    row_point,
                    weights,
                },
            )
        });
    }
    if let Some((_, claim)) = &memory.advice_eval {
        let weights = column_weights(&claim.column_point);
        domain.oblige_trace(|domain| {
            let value = read_claim(domain, &claim.columns, &weights);
            let read = TraceRead::Advice {
                row_point: claim.row_point.clone(),
                column_point: claim.column_point.clone(),
            };
            (value, read)
        });
    }
    memory_bytecode::lookup::verify_stream(checked, memory.endpoint.take(), &mut channel, domain)?;
    memory_bytecode::stall::verify_stream(checked, &mut channel, domain)?;
    cut::verify_stream(cut::host(checked), &mut channel, domain)?;
    memory_records::verify_stream(checked, &mut channel, domain)?;
    memory_prefix::verify_stream(memory.prefix.take(), &mut channel, domain)?;
    Ok(Stages {
        channel,
        state,
        genesis,
        auxiliary,
        memory,
        trace,
    })
}

/// The trace, auxiliary and advice openings of the clear claims.
fn open<S: BitsCommitmentScheme, T: SessionTranscript>(
    checked: &CheckedInputs<'_, S>,
    stages: Stages<'_, T, S::VerifierState, F128>,
    scratch: &mut MerkleScratch,
) -> Result<(T, VerifiedChunk), BinaryJoltVerifierError> {
    let Stages {
        mut channel,
        state,
        genesis,
        auxiliary,
        memory,
        trace: claim,
    } = stages;
    let trace = BitsOpening {
        geometry: BitsGeometry {
            log_rows: claim.log_rows,
        },
        column_point: &claim.column_point,
        row_point: &claim.row_point,
        columns: &claim.columns,
    };
    let request = request(checked, trace, &memory)?;
    let preprocessing = checked.preprocessing();
    #[cfg(all(target_os = "zkvm", feature = "test-utils"))]
    census::main_opening_begin();
    {
        #[cfg(all(target_os = "zkvm", feature = "node-row-profile"))]
        let _phase = Span::enter(RowPhase::Whir);
        #[cfg(all(feature = "test-utils", not(target_os = "zkvm")))]
        let _section = ProofReads::enter(ReadSection::MainOpening);
        record!(fields("trace.row", request.trace.row_point));
        record!(fields("trace.column", request.trace.column_point));
        let result = S::verify_trace_stream(
            preprocessing.scheme(),
            state,
            preprocessing.key().map(|key| key.static_state()),
            &request,
            &mut channel.stream,
            (&mut channel.transcript, scratch),
        );
        record!(sync(&channel.transcript));
        result?;
    }
    #[cfg(all(target_os = "zkvm", feature = "test-utils"))]
    census::main_opening_end();
    if let Some(pending) = auxiliary {
        #[cfg(all(target_os = "zkvm", feature = "test-utils"))]
        census::auxiliary_opening_begin();
        #[cfg(all(feature = "observe-openings", not(target_os = "zkvm")))]
        {
            let claim = pending.claim().opening();
            record_opening("auxiliary", claim.row_point, claim.column_point);
        }
        #[cfg(all(feature = "test-utils", not(target_os = "zkvm")))]
        let _section = ProofReads::enter(ReadSection::AuxiliaryOpening);
        auxiliary::open_stream(
            pending,
            &mut channel.stream,
            &mut channel.transcript,
            scratch,
        )
        .map_err(|error| {
            opening_error(error, |source| {
                FrontError::from(AuxError::Whir(source)).into()
            })
        })?;
        #[cfg(all(target_os = "zkvm", feature = "test-utils"))]
        census::auxiliary_opening_end();
    }
    match (genesis, memory.advice_eval) {
        (Some(state), Some((_, claim))) => {
            #[cfg(all(target_os = "zkvm", feature = "test-utils"))]
            census::advice_opening_begin();
            let opening = claim.opening();
            #[cfg(all(feature = "observe-openings", not(target_os = "zkvm")))]
            record_opening("advice", opening.row_point, opening.column_point);
            #[cfg(all(feature = "test-utils", not(target_os = "zkvm")))]
            let _section = ProofReads::enter(ReadSection::AdviceOpening);
            WhirBits::verify_opening_stream(
                state,
                &opening,
                &mut channel.stream,
                &mut channel.transcript,
                scratch,
            )
            .map_err(|error| opening_error(error, |source| AdviceError::Opening(source).into()))?;
            #[cfg(all(target_os = "zkvm", feature = "test-utils"))]
            census::advice_opening_end();
        }
        (None, None) => {}
        _ => {
            return Err(BinaryJoltVerifierError::ProofShape(
                ProofDecodeError::ProofShape,
            ))
        }
    }
    channel.stream.finish()?;
    finish(checked, channel.transcript, memory.requests)
}

// The generic scheme boundary erases the concrete WHIR error. Restore the
// auxiliary or advice context without wrapping an absolute wire failure.
fn opening_error(
    error: BinaryJoltVerifierError,
    wrap: impl FnOnce(WhirError) -> BinaryJoltVerifierError,
) -> BinaryJoltVerifierError {
    let BinaryJoltVerifierError::Opening(source) = error else {
        return error;
    };
    match source.downcast::<WhirError>() {
        Ok(source) => wrap(*source),
        Err(source) => BinaryJoltVerifierError::Opening(source),
    }
}

fn request<'a, S: BitsCommitmentScheme>(
    checked: &CheckedInputs<'_, S>,
    trace: BitsOpening<'a>,
    memory: &'a Memory,
) -> Result<OpeningRequest<'a>, BinaryJoltVerifierError> {
    let request = OpeningRequest {
        trace,
        statics: StaticOpening::of_faces(
            checked.static_geometry(),
            memory.bytecode.face_claim(),
            memory.image.as_ref().map(memory_image::Output::face_claim),
        )
        .map_err(BinaryJoltVerifierError::ProofShape)?,
    };
    #[cfg(all(feature = "observe-openings", not(target_os = "zkvm")))]
    {
        record_geometry(checked.families(), checked.final_pc());
        record_opening("trace", request.trace.row_point, request.trace.column_point);
        if let Some(statics) = &request.statics {
            record_opening(
                "bytecode",
                statics.bytecode.row_point,
                statics.bytecode.column_point,
            );
            if let Some(image) = statics.image {
                record_opening("image", image.row_point, image.column_point);
            }
        }
    }
    Ok(request)
}

fn finish<S: BitsCommitmentScheme, T: SessionTranscript>(
    checked: &CheckedInputs<'_, S>,
    mut transcript: T,
    requests: Requests,
) -> Result<(T, VerifiedChunk), BinaryJoltVerifierError> {
    let seal = if checked.continuation().is_some() {
        Some(continuation::seal(&mut transcript)?)
    } else {
        None
    };
    Ok((
        transcript,
        VerifiedChunk {
            request_in: requests.input,
            request_out: requests.output,
            seal,
        },
    ))
}
