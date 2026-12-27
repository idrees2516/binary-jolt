//! Execution headers, transcript streams and admitted message dimensions.

#[cfg(test)]
#[path = "../tests/support/allocation_watch.rs"]
#[expect(
    unsafe_code,
    reason = "the test allocator forwards its pointers to System"
)]
pub(crate) mod allocation_watch;

/// Test-only counters for the early header boundary: entries to the first
/// count-dependent geometry and to the first commitment read.
#[cfg(any(test, feature = "test-utils"))]
pub mod header_probe {
    use std::cell::Cell;

    std::thread_local! {
        static COUNT_GEOMETRY: Cell<usize> = const { Cell::new(0) };
        static SCHEME: Cell<usize> = const { Cell::new(0) };
        static CLASS_HEADERS: Cell<usize> = const { Cell::new(0) };
        #[cfg(test)]
        static RECONSTRUCTIONS: Cell<usize> = const { Cell::new(0) };
    }

    /// Entries on this thread to count-dependent geometry and to the scheme decoder.
    #[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
    pub struct Entries {
        pub count_geometry: usize,
        pub scheme: usize,
        #[cfg(test)]
        pub reconstructions: usize,
    }

    /// Runs `run` and returns the boundary entries it made on this thread.
    pub fn observe<T>(run: impl FnOnce() -> T) -> (T, Entries) {
        COUNT_GEOMETRY.set(0);
        SCHEME.set(0);
        #[cfg(test)]
        RECONSTRUCTIONS.set(0);
        let result = run();
        let entries = Entries {
            count_geometry: COUNT_GEOMETRY.get(),
            scheme: SCHEME.get(),
            #[cfg(test)]
            reconstructions: RECONSTRUCTIONS.get(),
        };
        (result, entries)
    }

    /// Counts projections of the record block into class counts and capacities on this thread.
    pub fn observe_class_projections<T>(run: impl FnOnce() -> T) -> (T, usize) {
        CLASS_HEADERS.set(0);
        let result = run();
        (result, CLASS_HEADERS.get())
    }

    pub(crate) fn record_count_geometry() {
        COUNT_GEOMETRY.with(|calls| calls.set(calls.get() + 1));
    }

    pub(super) fn record_class_header() {
        CLASS_HEADERS.with(|calls| calls.set(calls.get() + 1));
    }

    #[cfg(test)]
    pub(crate) fn record_reconstruction() {
        RECONSTRUCTIONS.with(|calls| calls.set(calls.get() + 1));
    }

    pub(crate) fn record_scheme_read() {
        SCHEME.with(|calls| calls.set(calls.get() + 1));
    }
}

mod advice_envelope;
mod bigint;
#[cfg(test)]
pub(crate) mod class_header;
mod execution_header;
mod integer_envelope;

/// Inspect the admitted dimensions and placement without authenticating the proof body.
#[cfg(feature = "test-utils")]
pub fn inspect_checked<'a, S: BitsCommitmentScheme>(
    bytes: &[u8],
    preprocessing: &'a VerifierPreprocessing<S>,
    statement: &'a Statement,
) -> Result<CheckedInputs<'a, S>, BinaryJoltVerifierError> {
    use crate::advice::AdvicePolicy;
    admit(bytes, preprocessing, statement, AdvicePolicy::Permit, None).map(|(_, checked)| checked)
}
#[cfg(feature = "test-utils")]
pub use integer_envelope::{admit_advised_single, admit_integer_chunk};
pub use integer_envelope::{admit_integer, AdmittedInteger};
mod keccak_wire;
mod resources;
use ports::PortWire;
pub use resources::{check_frontend, check_staged_frontend, staged_integer_wire_bound};
mod router_cycle;
mod schedule;
pub mod stream;
mod values;
#[cfg(feature = "test-utils")]
pub use execution_header::advised_record_counts;
pub(crate) use execution_header::{
    admit, admit_request, check_kind, read_header, staged_stream, ExecutionStream, StreamAdmission,
};
pub use execution_header::{
    admit_declarations, advised_single_header, at_field, check_registered_execution_prefix_for,
    format_error, inspect, padded, read_advice_binding, write_header, write_staged_header, Header,
};
#[cfg(any(test, feature = "shape-replay"))]
pub use execution_header::{check_length, shape_header};
use keccak_wire::KeccakWire;
pub use router_cycle::{LinkPresence, RouterCycleValues};
pub(crate) use schedule::geometry_for_role;
pub use schedule::{geometry, geometry_for_layout, Schedule};
pub use values::{
    BitsColumns, BytecodeAddressValues, ImageBatchProof, ReadCheckingValues, SnapshotValues,
    StaticColumns,
};

use crate::admission::bounds::FrontendWireBound;
use crate::admission::descriptor::{contains, DomainError, RegistrationDescriptor};
use crate::stages::{
    link::binary::{self as binary_link, BinaryRecordShape},
    memory::bytecode::MemoryBytecodeBatchSumchecks,
    memory::image::MemoryImageBatchSumchecks,
    memory::read::MemoryReadBatchSumchecks,
    memory::value::MemoryValueBatchSumchecks,
    reduce::cycles::columns::PARTIALS,
    reduce::cycles::ReduceCyclesBatchSumchecks,
    router::cycles::RouterCyclesBatchSumchecks,
    router::slots::RouterSlotsBatchSumchecks,
    spartan::lane::{verify::LaneValues, SpartanLaneBatchSumchecks},
};
use crate::{
    commitment::{BitsCommitmentScheme, BitsGeometry, StaticGeometry},
    continuation::Role,
    error::{BinaryJoltVerifierError, ProofDecodeError},
    grinding::{GrindBits, PhaseTable, RoundBatch},
    hosting::Hosting,
    program::ProgramShape,
    statement::{CheckedInputs, FamilyDescriptor, LOG_T_MAX},
};
#[cfg(any(test, feature = "test-utils"))]
use crate::{preprocessing::VerifierPreprocessing, statement::Statement};
use binary_jolt_arith::layout::{LOG_SHEET_COLUMNS, MAX_LOG_K_RAM, MIN_LOG_K_RAM};
use binary_jolt_arith::{Configuration, Layout, TraceExponent, SHEET_COLUMNS};
use binary_jolt_keccak::Shape as KeccakShape;
use binary_jolt_transcript::sumcheck::BinaryDegreeSchedule;

use jolt_field::{JoltField, F128};

use jolt_protocol_traits::expr::SymbolicSumcheck;
use jolt_sumcheck::{
    BatchMember, BatchPrelude, CompressedSumcheckProof, DegreeSchedule, MemberDegrees,
    SumcheckError,
};
use jolt_verifier::stages::relations::ConcreteSumcheck;
use jolt_verifier::VerifierError;

#[derive(Clone, Debug)]
pub struct BatchProof<V> {
    /// Ordinary rounds with the linear coefficient omitted and exactly D stored fields.
    pub rounds: CompressedSumcheckProof<F128>,
    /// Only the batch's transmitted evaluations, excluding derived values and aliased copies.
    pub values: V,
}

impl LaneValues {
    const ELEMENTS: usize = 3;
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RouterFoldValues {
    pub variant: F128,
    pub shift: F128,
    pub memory: F128,
    pub compare: F128,
    pub branch: F128,
}

impl RouterFoldValues {
    const ELEMENTS: usize = 5;
}
mod ports;
pub use ports::PortBatchProof;
#[cfg(any(test, feature = "test-utils"))]
pub use ports::StandalonePortProof;
pub use ports::{ReadPortValues, ValuePortValues};

/// Batch `memory.value`'s transmitted cells; its port section follows the hosted outputs.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ValEvaluationValues {
    pub rd_wa: F128,
    pub store: F128,
    pub inc: F128,
    pub ram_ra: F128,
    pub pair: Option<[F128; 2]>,
    pub ports: ValuePortValues,
}

pub(super) fn column_elements(hosting: &Hosting) -> usize {
    if hosting.columns().is_empty() {
        0
    } else {
        hosting.columns().iter().sum::<usize>() + PARTIALS
    }
}
struct BinaryWire {
    shapes: Vec<BinaryRecordShape>,
}
impl BinaryWire {
    fn of_descriptor(descriptor: &FamilyDescriptor) -> Result<Option<Self>, ProofDecodeError> {
        let shapes = binary_link::shapes(descriptor).map_err(|_| ProofDecodeError::ProofShape)?;
        Ok((!shapes.is_empty()).then_some(Self { shapes }))
    }
    fn elements(&self) -> usize {
        self.shapes
            .iter()
            .map(BinaryRecordShape::record_outputs)
            .sum()
    }
}

struct Cursor<'a> {
    pub(super) bytes: &'a [u8],
}
impl<'a> Cursor<'a> {
    pub(super) fn ram_exponent(&mut self) -> Result<u8, ProofDecodeError> {
        let (log_K_ram, rest) = read_ram_exponent(self.bytes)?;
        self.bytes = rest;
        Ok(log_K_ram)
    }

    pub(super) fn require(&self, length: usize) -> Result<(), ProofDecodeError> {
        if length <= self.bytes.len() {
            Ok(())
        } else {
            Err(ProofDecodeError::Truncated)
        }
    }
    pub(super) fn take(&mut self, length: usize) -> Result<&'a [u8], ProofDecodeError> {
        self.require(length)?;
        let (head, tail) = self.bytes.split_at(length);
        self.bytes = tail;
        Ok(head)
    }
    pub(super) fn word(&mut self) -> Result<u64, ProofDecodeError> {
        Ok(u64::from_le_bytes(
            self.take(8)?
                .try_into()
                .map_err(|_| ProofDecodeError::Truncated)?,
        ))
    }
}
pub(crate) trait DimensionedRelation<F: JoltField>: ConcreteSumcheck<F> {
    type Dimensions;

    fn symbolic_with(dimensions: Self::Dimensions) -> Self::Symbolic;
    fn dimensions(log_T: usize, layout: &Layout) -> Self::Dimensions;

    fn symbolic_for(log_T: usize, layout: &Layout) -> Self::Symbolic {
        Self::symbolic_with(Self::dimensions(log_T, layout))
    }

    /// Whether the layout's configuration has this member; optional members override it.
    fn present(_layout: &Layout) -> bool {
        true
    }

    fn point_offset(rounds: usize, batch_num_vars: usize) -> Result<usize, VerifierError> {
        batch_num_vars
            .checked_sub(rounds)
            .ok_or_else(|| VerifierError::StageClaimSumcheckFailed {
                stage: format!("{:?}", Self::Symbolic::id()),
                reason: format!("batch has {batch_num_vars} variables, fewer than {rounds} rounds"),
            })
    }
}

/// The schedule of a native batch from its member windows.
/// `windows` holds each present member's round count
/// and degree in member order; `offsets` returns their point offsets at the
/// batch width, by each relation's own offset rule. Every rule right-aligns its
/// window except `RamOutputCheck` in `memory.read`, whose short window takes
/// offset zero by design (`stages/memory/read/ram_output_check.rs`).
pub(crate) fn native_prelude<F: JoltField>(
    label: &str,
    windows: &[(usize, usize)],
    offsets: impl FnOnce(usize) -> Result<Vec<usize>, VerifierError>,
) -> Result<BatchPrelude<F>, VerifierError> {
    let max_num_vars = windows.iter().map(|&(rounds, _)| rounds).max().unwrap_or(0);
    let max_degree = windows.iter().map(|&(_, degree)| degree).max().unwrap_or(0);
    let offsets = offsets(max_num_vars)?;
    let members = windows
        .iter()
        .zip(&offsets)
        .map(|(&(rounds, _), &offset)| BatchMember {
            input_claim: F::zero(),
            coefficient: F::zero(),
            windows: vec![(offset, rounds)],
        })
        .collect();
    let error = |error: SumcheckError<F>| VerifierError::StageClaimSumcheckFailed {
        stage: label.to_owned(),
        reason: error.to_string(),
    };
    let schedule = if windows.contains(&(max_num_vars, max_degree)) {
        DegreeSchedule::binary_uniform(max_num_vars, max_degree)
    } else {
        DegreeSchedule::binary_batched::<F>(
            max_num_vars,
            windows
                .iter()
                .zip(offsets)
                .map(|(&(rounds, degree), offset)| MemberDegrees {
                    degree,
                    windows: vec![(offset, vec![degree; rounds])],
                }),
        )
        .map_err(error)?
    };
    BatchPrelude::try_new_scheduled(members, schedule).map_err(error)
}

/// Checks the proof's exponent against the selected registration before deriving dimensions.
pub fn check_trace_exponent(
    log_T: TraceExponent,
    row: Option<&RegistrationDescriptor>,
) -> Result<(), ProofDecodeError> {
    if log_T.get() == 0 {
        return Err(ProofDecodeError::Dimensions);
    }
    if row.is_some_and(|row| !contains(row.fields().sizes.trace_bits, usize::from(log_T.get()))) {
        return Err(DomainError::Dimension("trace").into());
    }
    Ok(())
}

/// Reads the trace byte after the format and registration prefix.
pub fn read_trace_exponent<'a>(
    bytes: &'a [u8],
    row: Option<&RegistrationDescriptor>,
) -> Result<(TraceExponent, &'a [u8]), ProofDecodeError> {
    let (&byte, body) = bytes.split_first().ok_or(ProofDecodeError::Truncated)?;
    let log_T = TraceExponent::try_from(u64::from(byte))?;
    check_trace_exponent(log_T, row)?;
    Ok((log_T, body))
}

/// Reads the RAM byte after the trace exponent.
pub fn read_ram_exponent(bytes: &[u8]) -> Result<(u8, &[u8]), ProofDecodeError> {
    let (&log_K_ram, rest) = bytes.split_first().ok_or(ProofDecodeError::Truncated)?;
    if !ram_exponent_admitted(usize::from(log_K_ram)) {
        return Err(ProofDecodeError::Dimensions);
    }
    Ok((log_K_ram, rest))
}

fn ram_exponent_admitted(log_K_ram: usize) -> bool {
    (MIN_LOG_K_RAM..=MAX_LOG_K_RAM).contains(&log_K_ram)
}

// The derive callback supplies member order to the concrete and dimension-only schedules.
// An optional member joins the schedule when the instance holds it, or, from
// dimensions alone, when the layout admits it. A batch on the engine expands only this.
macro_rules! batch_prelude {
    (@member $self:ident . $member:ident required) => {
        Some(&$self.$member)
    };
    (@member $self:ident . $member:ident optional) => {
        $self.$member.as_ref()
    };
    (batch = $batch:ident, label = $label:literal,
     aggregates = {
        input_claims = $input_claims:ident,
        input_points = $input_points:ident,
        output_claims = $output_claims:ident,
        output_points = $output_points:ident,
        challenges = $challenges:ident,
     },
     shape = $shape:ident, members = [ $({name: $member:ident, relation: $relation:ident, presence: $presence:ident},)+ ]) => {
        impl<F: ::jolt_field::JoltField> $batch<F> {
            /// Returns the generated member windows and maximum round count and degree without transcript operations.
            /// Concrete member dimensions determine the schedule; invalid windows return a typed verifier error.
            pub fn geometry(&self) -> Result<::jolt_sumcheck::BatchPrelude<F>, ::jolt_verifier::VerifierError> {
                use ::jolt_verifier::stages::relations::ConcreteSumcheck as _;
                let mut windows = Vec::new();
                $(
                    if let Some(member) = $crate::proof::batch_prelude!(@member self.$member $presence) {
                        windows.push((member.rounds(), member.degree()));
                    }
                )+
                $crate::proof::native_prelude($label, &windows, |max_num_vars| {
                    let mut offsets = Vec::new();
                    $(
                        if let Some(member) = $crate::proof::batch_prelude!(@member self.$member $presence) {
                            offsets.push(member.instance_point_offset(max_num_vars)?);
                        }
                    )+
                    Ok(offsets)
                })
            }

            /// Reads the symbolic members in generated order from dimensions alone.
            /// Allocates only the member list; invalid placement windows return a typed verifier error.
            pub(crate) fn geometry_for(log_T: usize, layout: &::binary_jolt_arith::Layout)
                -> Result<::jolt_sumcheck::BatchPrelude<F>, ::jolt_verifier::VerifierError> {
                use ::jolt_protocol_traits::expr::SymbolicSumcheck as _;
                use $crate::proof::DimensionedRelation as _;
                if !(1..=usize::from($crate::statement::LOG_T_MAX)).contains(&log_T) {
                    return Err(::jolt_verifier::VerifierError::StageClaimSumcheckFailed {
                        stage: $label.to_owned(),
                        reason: format!("trace width {log_T} is outside the admitted dimensions"),
                    });
                }
                $(let $member = $relation::<F>::present(layout)
                    .then(|| $relation::<F>::symbolic_for(log_T, layout));)+
                let mut windows = Vec::new();
                $(
                    if let Some(member) = &$member {
                        windows.push((member.rounds(), member.degree()));
                    }
                )+
                $crate::proof::native_prelude($label, &windows, |max_num_vars| {
                    let mut offsets = Vec::new();
                    $(
                        if let Some(member) = &$member {
                            offsets.push($relation::<F>::point_offset(member.rounds(), max_num_vars)?);
                        }
                    )+
                    Ok(offsets)
                })
            }
        }
    };
}
pub(crate) use batch_prelude;

// The prelude and the native input claims of a batch on the engine.
macro_rules! native_geometry {
    (batch = $batch:ident, label = $label:literal,
     aggregates = {
        input_claims = $input_claims:ident,
        input_points = $input_points:ident,
        output_claims = $output_claims:ident,
        output_points = $output_points:ident,
        challenges = $challenges:ident,
     },
     shape = $shape:ident, members = [ $({name: $member:ident, relation: $relation:ident, presence: $presence:ident},)+ ]) => {
        $crate::proof::batch_prelude! {
            batch = $batch, label = $label,
            aggregates = {
                input_claims = $input_claims,
                input_points = $input_points,
                output_claims = $output_claims,
                output_points = $output_points,
                challenges = $challenges,
            },
            shape = $shape, members = [ $({name: $member, relation: $relation, presence: $presence},)+ ]
        }

    };
}
pub(crate) use native_geometry;

#[cfg(test)]
#[expect(
    clippy::unwrap_used,
    clippy::indexing_slicing,
    reason = "tests inspect a bounded proof encoding and malformed variants"
)]
mod tests;
