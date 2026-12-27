//! Family projections in the resident Bytecode batch. A family binds its tables
//! once. All its members read the same local challenges where their windows overlap.

use std::ffi::c_void;
use std::fmt::Debug;

use binary_jolt_prover::error::BinaryJoltProverError;
use binary_jolt_prover::prover::backend::{MemoryBytecodeInputs, PortReplaySpec};
use binary_jolt_prover::stages::hosted::HostedProver;
use binary_jolt_prover::state::{PortReplayState, ProofScope};
use binary_jolt_transcript::schedule::Failure;
use binary_jolt_verifier::bitz::bridge::bigint_record::BigintRecordReduction;
use binary_jolt_verifier::commitment::BitsCommitmentScheme;
use binary_jolt_verifier::hosting::Hosting;
use binary_jolt_verifier::stages::link::binary::gf::RecordReduction as ProductReduction;
use binary_jolt_verifier::stages::memory::bytecode::verify::Partition;
use binary_jolt_verifier::stages::reduce::ports::PortFamilies;
use binary_jolt_verifier::statement::{CheckedInputs, FamilyDescriptor};
use binary_jolt_verifier::transcript::BinaryJoltTranscript;
use jolt_field::F128;

use super::super::outer::Slots;
use super::super::ram::batch::{BoundMember, LocalStep, Projection};
use super::ScheduleError;
use crate::device::{DeviceTable, ExpandedTrace, ProofContext};

pub use binary_jolt_verifier::stages::memory::bytecode::verify::{Family, Group};

/// The checked hosting includes the late port schedule and prepared integer rounds.
pub fn hosted_groups<S: BitsCommitmentScheme>(
    checked: &CheckedInputs<'_, S>,
) -> Result<Vec<Group>, ScheduleError> {
    Group::for_checked(checked).map_err(|_| malformed())
}

/// The verifier's Bytecode groups, with each member's degrees taken from `hosting`.
pub fn hosted_groups_for(
    descriptor: &FamilyDescriptor,
    hosting: &Hosting,
    ports: &PortFamilies,
) -> Result<Vec<Group>, ScheduleError> {
    Group::for_descriptor(descriptor, hosting, ports).map_err(|_| malformed())
}

fn malformed() -> ScheduleError {
    ScheduleError::at(0, Failure::ClaimShape)
}

/// Proof-scoped leases and the public draws preceding the hosted prelude.
#[derive(Clone, Copy)]
pub struct Sources<'a> {
    pub context: &'a ProofContext,
    pub proof: ProofScope,
    pub trace: &'a ExpandedTrace,
    pub committed: Option<&'a DeviceTable<F128>>,
    pub upstream: &'a MemoryBytecodeInputs<'a>,
    pub before_host: &'a BinaryJoltTranscript,
    pub port_replay: Option<&'a PortReplayState>,
    /// Shared full 32-width Lagrange interpolation table (`32 × 32 × 32` F128s) across port groups.
    pub port_interpolation: Option<&'a DeviceTable<F128>>,
    /// Shared fault latch (`u32[4]`, checked `fault[0] == 0` after `run_batch`) across port groups.
    pub port_fault: Option<&'a DeviceTable<u32>>,
    /// Shared RAM port `Prefix` tensor packet for `Pushed` port columns across port groups.
    pub port_prefix: Option<&'a DeviceTable<F128>>,
}

/// What a group adds to the verifier's shape of batch `memory.bytecode`. The
/// first port group stands for the whole port suffix, which the verifier's
/// `prepare_ports` builds together, from the proof's port replay state or
/// else from the group's replay metadata.
pub enum Piece<'a> {
    Keccak(Partition<'a>),
    Binary(&'a ProductReduction),
    Bigint(&'a BigintRecordReduction),
    Ports(Option<&'a PortReplaySpec>),
}

/// The scheduler reserves the largest request once for all groups. Scratch
/// expires after each enqueue. Persistent folds belong to the group's plan.
pub trait ProjectionPlan: Debug + Send + Sync {
    fn scratch_fields(&self) -> usize;

    /// Bind the proof's resident sources and any small challenge-dependent metadata.
    fn prepare<'a>(
        &'a self,
        sources: Sources<'a>,
        members: &'a [Box<dyn HostedProver>],
    ) -> Result<Box<dyn ResidentProjection + 'a>, BinaryJoltProverError>;
}

pub trait ResidentProjection {
    /// Leases shared by the group's local members, including any fold banks.
    fn inputs(&self) -> Vec<&DeviceTable<F128>>;

    /// Enqueue on the given stream without synchronizing. The first active
    /// member may bind shared columns for all members at this challenge.
    fn enqueue(&self, member: usize, step: Step<'_>) -> Result<i32, Failure>;

    fn piece(&self) -> Result<Piece<'_>, BinaryJoltProverError>;
}

#[derive(Clone, Copy, Debug)]
pub enum Operation {
    /// Write the weighted compressed coefficients, followed by the linear term.
    Round { round: usize, degree: u8 },
    /// Write unweighted fields. Scalar members reach this step without a round.
    Outputs { fields: usize },
}

/// All pointers are device addresses valid for the duration of this stream submission.
pub struct Step<'a> {
    pub operation: Operation,
    pub destination: *mut c_void,
    pub stream: *mut c_void,
    pub scratch: Option<(*mut c_void, usize)>,
    pub(crate) slots: &'a Projection<'a, 'a>,
}

impl Step<'_> {
    pub fn input(&self, table: &DeviceTable<F128>) -> Result<*const c_void, Failure> {
        self.slots.input(table)
    }

    /// Includes the zero-extension scale from earlier idle rounds.
    pub fn coefficient(&self) -> Result<*const c_void, Failure> {
        if matches!(self.operation, Operation::Outputs { .. }) {
            return Err(Failure::UnsetValue);
        }
        self.slots.draw(0)
    }

    pub fn challenge(&self, round: usize) -> Result<*const c_void, Failure> {
        self.slots
            .draw(round.checked_add(1).ok_or(Failure::UnsetValue)?)
    }

    /// Previous common round's challenge (or the final batch challenge during `Outputs`).
    pub fn previous_challenge(&self) -> Option<*const c_void> {
        self.slots.previous_challenge()
    }
}

pub(crate) fn bind<'a>(
    producer: &'a dyn ResidentProjection,
    group: &'a Group,
    scratch: Option<&'a DeviceTable<F128>>,
) -> Vec<BoundMember<'a>> {
    group
        .degrees
        .iter()
        .enumerate()
        .map(|(member, degrees)| {
            let mut inputs = Vec::new();
            if member == 0 {
                inputs = producer.inputs();
                inputs.extend(scratch);
            }
            BoundMember {
                inputs,
                emit: Box::new(move |slots: &Projection<'_, '_>, local| {
                    let (operation, width) = match local {
                        LocalStep::Round(round) => {
                            let degree = degrees
                                .get(round)
                                .and_then(|&d| u8::try_from(d).ok())
                                .ok_or(Failure::RoundWidth)?;
                            (Operation::Round { round, degree }, degree)
                        }
                        LocalStep::Outputs { first: 0, len }
                            if member == group.sender && len == group.fields =>
                        {
                            (Operation::Outputs { fields: len }, 0)
                        }
                        LocalStep::Outputs { .. } => return Err(Failure::TableShape),
                    };
                    let (destination, stream) = slots.destination();
                    let scratch = scratch
                        .map(|table| slots.input(table).map(|p| (p.cast_mut(), table.len())))
                        .transpose()?;
                    let status = producer.enqueue(
                        member,
                        Step {
                            operation,
                            destination,
                            stream,
                            scratch,
                            slots,
                        },
                    )?;
                    Ok((status, width))
                }),
            }
        })
        .collect()
}
