use super::*;
use std::sync::Arc;

use crate::backend::{CudaBackend, CudaOracle, CudaResidentRows, CudaSession, StagedRows};
#[cfg(not(feature = "cuda"))]
use crate::device::schedule::bytecode::projection::ResidentProjection;
use crate::device::schedule::bytecode::projection::{
    hosted_groups, Family, Piece, ProjectionPlan, Sources,
};
use crate::device::schedule::bytecode::OUTPUTS;
use crate::device::schedule::hosted_records::ports::{
    interpolation_table, CompactPortFamilyImage, PortProjectionPlan, PortSourceBinding,
};
use crate::device::schedule::ram::ports::{
    CompactPortHeaders, CompactPortIdentity, CompactPortKind, Prefix, ValidatedCompactPortSlot,
};
use crate::device::whir::RecordRowsLease;
use crate::device::{DeviceTable, ExpandCapacity, MEMORY_BYTECODE};
use crate::test_fixture::prepare_elf;
use binary_jolt_arith::straddle::{Pair, WORDS};
use binary_jolt_arith::AccessKind;
use binary_jolt_prover::commitment::{CommitExecution, PcsDispatchError};
use binary_jolt_prover::prover::backend::MemoryBytecodeInputs;
use binary_jolt_prover::prover::{
    prove as prove_cpu, prove_owned, ClearSends, TraceCommit, TraceRows,
};
use binary_jolt_prover::stages::hosted::device::HostedDeviceSpec;
#[cfg(not(feature = "cuda"))]
use binary_jolt_prover::stages::hosted::HostedProver;
use binary_jolt_prover::state::{Host, ProofScope, TakeHosted};
use binary_jolt_prover::test_programs::asm;
use binary_jolt_verifier::bitz::bridge::weights::{Omega, OmegaTensor, WORD_BITS};
use binary_jolt_verifier::grinding::{phase_bits, RoundBatch, VectorProver};
use binary_jolt_verifier::proof::{inspect_checked, stream::Stream};
use binary_jolt_verifier::stages::engine::Decoded;
use binary_jolt_verifier::stages::memory::bytecode::verify::{
    self, Output, Sender, Shape as Members,
};
use binary_jolt_verifier::stages::reduce::ports::{Held, Selector};
use binary_jolt_verifier::stages::spartan::lane::Output as OuterOutput;
use jolt_poly::CompressedPoly;
use jolt_sumcheck::CompressedSumcheckProof;
use jolt_transcript::ClearDomain;
use tracer::emulator::elf_analyzer::test_elf::{build_elf64, StrtabOrder};

fn open_backend(shape: &Shape) -> CudaBackend {
    #[cfg(feature = "cuda")]
    {
        CudaBackend::new(0, shape).unwrap()
    }
    #[cfg(not(feature = "cuda"))]
    {
        CudaBackend::emulated(shape).unwrap()
    }
}

#[derive(Debug, thiserror::Error)]
#[error("prepared binary projection")]
struct Prepared;

#[cfg(not(feature = "cuda"))]
impl ProjectionPlan for Prepared {
    fn scratch_fields(&self) -> usize {
        0
    }

    fn prepare<'a>(
        &'a self,
        sources: Sources<'a>,
        _: &'a [Box<dyn HostedProver>],
    ) -> Result<Box<dyn ResidentProjection + 'a>, BinaryJoltProverError> {
        let table = sources.committed.unwrap();
        assert!(table.is_read_only());
        assert_eq!(table.len(), 2 * sources.trace.rows().unwrap().claim.rows());
        Err(BinaryJoltProverError::Device(Box::new(Prepared)))
    }
}

fn commit_into_session<S: BitsCommitmentProver, T: PreparedTranscript>(
    session: &CudaSession<'_>,
    commit: TraceCommit<'_, S>,
    rows: TraceRows<'_, CudaResidentRows>,
    transcript: &mut T,
    execution: CommitExecution,
) -> Result<(S::Commitment, CudaOracle<S>), PcsDispatchError> {
    let binding = session.proofs.lock().unwrap().commit(&rows)?;
    let TraceRows::Resident { host, resident } = rows else {
        return Err(PcsDispatchError::Scheme(
            "expected staged resident rows".into(),
        ));
    };
    let staged = StagedRows::new(&resident);
    let owner = Arc::clone(&staged.owner);
    *session.staged.lock().unwrap() = Some(staged);
    let record_rows = session.shape.holds_record_rows().then(|| {
        let lease = RecordRowsLease::new(&resident.claimed, Arc::clone(host));
        *session.record_rows.lock().unwrap() = Some(lease.downgrade());
        lease
    });
    let (commitment, state) =
        CpuBackend.commit_trace(commit, TraceRows::Host(host), transcript, execution)?;
    Ok((
        commitment,
        CudaOracle::Host {
            binding,
            state,
            expansion_owner: Some(owner),
            record_rows,
        },
    ))
}

fn expand_into_session<S: BitsCommitmentScheme, D: DigitWord>(
    session: &CudaSession<'_>,
    checked: &CheckedInputs<'_, S>,
    kernels: &mut CpuKernels<'_, D>,
    witness: BinaryWitnessView<'_>,
) -> Result<(), BinaryJoltProverError> {
    let scope = kernels.session().proof_scope();
    let proof = session.for_proof(checked)?;
    proof.bind_scope(scope)?;
    let native = witness.bits().unwrap();
    let staged = session.rows_for_expansion(native).unwrap();
    let expanded = proof
        .expand_trace(kernels, witness, native, staged, Some(checked.families()))?
        .unwrap();
    *session.expanded.lock().unwrap() = Some(expanded.bind_proof(scope));
    session.record(4);
    Ok(())
}

// Zbc is outside whole-proof CUDA admission. Exercise its resident stages directly.
#[cfg(not(feature = "cuda"))]
struct Binary<'a>(&'a CudaSession<'a>);

#[cfg(not(feature = "cuda"))]
impl ProvingBackend for Binary<'_> {
    type Sink = ClearSends;
    type Oracle<S: BitsCommitmentProver> = CudaOracle<S>;
    type Resident = CudaResidentRows;

    fn from_host_state<S: BitsCommitmentProver>(state: S::DispatchState) -> CudaOracle<S> {
        CudaSession::from_host_state::<S>(state)
    }

    fn host_state<S: BitsCommitmentProver>(
        oracle: CudaOracle<S>,
    ) -> Result<S::DispatchState, CudaOracle<S>> {
        CudaSession::host_state::<S>(oracle)
    }

    fn ingress<'a, S: BitsCommitmentScheme>(
        &self,
        checked: &CheckedInputs<'_, S>,
        rows: TraceRows<'a, CudaResidentRows>,
    ) -> Result<TraceRows<'a, CudaResidentRows>, BinaryJoltProverError> {
        self.0.track_ingress(checked, || self.0.stage_ingress(rows))
    }

    fn commit_trace<S: BitsCommitmentProver, T: PreparedTranscript>(
        &self,
        commit: TraceCommit<'_, S>,
        rows: TraceRows<'_, CudaResidentRows>,
        transcript: &mut T,
        execution: CommitExecution,
    ) -> Result<(S::Commitment, CudaOracle<S>), PcsDispatchError> {
        commit_into_session(self.0, commit, rows, transcript, execution)
    }

    fn outer_stream<S: BitsCommitmentScheme, T: PreparedTranscript, D: DigitWord>(
        &self,
        checked: &CheckedInputs<'_, S>,
        kernels: &mut CpuKernels<'_, D>,
        witness: BinaryWitnessView<'_>,
        transcript: &mut T,
        vectors: &mut VectorProver,
        wire: &mut WireOutput,
        sends: &mut Self::Sink,
    ) -> Result<OuterOutput, BinaryJoltProverError> {
        expand_into_session(self.0, checked, kernels, witness)?;
        CpuBackend.outer_stream(checked, kernels, witness, transcript, vectors, wire, sends)
    }

    fn memory_bytecode_stream<S: BitsCommitmentScheme, T: PreparedTranscript, D: DigitWord>(
        &self,
        checked: &CheckedInputs<'_, S>,
        kernels: &mut CpuKernels<'_, D>,
        transcript: (&mut T, &mut WireOutput),
        inputs: MemoryBytecodeInputs<'_>,
        host: impl FnOnce(
            &mut T,
            &mut CpuKernels<'_, D>,
            &mut WireOutput,
            &mut Self::Sink,
        ) -> Result<(), BinaryJoltProverError>,
        sends: &mut Self::Sink,
    ) -> Result<Output, BinaryJoltProverError> {
        assert_eq!(self.0.expansions(), 1);
        assert!(self.0.staged.lock().unwrap().is_none());
        self.0
            .memory_bytecode_stream(checked, kernels, transcript, inputs, host, sends)
    }
}

// keep: (b) expansion consumes staging before a binary-only projection without reduce.cycles
#[cfg(not(feature = "cuda"))]
#[test]
fn binary_projection_borrows_committed_rows_after_expansion() {
    let words = [
        asm::addi(2, 0, 3),
        asm::addi(4, 0, 5),
        0x0a41_1633, // CLMUL
        asm::jolt_success(),
    ];
    let elf = build_elf64(&words, &[], StrtabOrder::GnuLd);
    let (f, _) = prepare_elf(&elf, Configuration::RV64I.with(Addon::Zbc), 8).unwrap();
    let cpu = BinaryJoltBackend::optimized();
    let proof = prove_cpu(&f.preprocessing, &f.statement, &f.witness, &cpu).unwrap();
    let checked = inspect_checked(&proof, f.preprocessing.verifier(), &f.statement).unwrap();
    let sheets = 1 << checked.families().placement().log_committed_sheets();
    let log_t = checked.log_T() as u32;
    let mut shape = Shape::new(log_t, sheets, vec![]);
    shape
        .expand(ExpandCapacity::for_trace(
            log_t,
            false,
            f.witness.bytecode().rows().len(),
        ))
        .unwrap();
    shape.memory_bytecode(checked.log_K_bytecode()).unwrap();
    shape
        .hosted_bytecode(&checked, |_, group, _| {
            assert!(matches!(group.family, Family::Binary { .. }));
            Ok(Box::new(Prepared))
        })
        .unwrap();
    assert!(!shape.has_reduce_cycles());
    let backend = CudaBackend::emulated(&shape).unwrap();
    let session = backend.session(&shape).unwrap();
    let result = prove_owned(
        &f.preprocessing,
        &f.statement,
        f.witness,
        &cpu,
        &Binary(&session),
        |_| {},
    );
    assert!(
        matches!(&result, Err(BinaryJoltProverError::Batch { batch: "memory.bytecode", source })
            if matches!(source.as_ref(), BinaryJoltProverError::Device(error) if error.is::<Prepared>())),
        "{:?}",
        result.err()
    );
}

fn straddle_elf() -> Vec<u8> {
    let words = [
        asm::auipc(18, 1),
        asm::addi(19, 0, 7),
        asm::sd(18, 19, 7),
        asm::ld(19, 18, 7),
        asm::jolt_success(),
    ];
    build_elf64(&words, &[], StrtabOrder::GnuLd)
}

fn rv64im_straddle_elf() -> Vec<u8> {
    let words = [
        asm::auipc(18, 1),
        asm::addi(19, 0, 7),
        asm::addi(20, 0, 5),
        0x0349_89b3, // MUL x19, x19, x20
        asm::sd(18, 19, 7),
        asm::ld(19, 18, 7),
        asm::jolt_success(),
    ];
    build_elf64(&words, &[], StrtabOrder::GnuLd)
}

// Both programs have one public tile of size one per family.
fn fixture_prefix_capacity<S: BitsCommitmentScheme>(checked: &CheckedInputs<'_, S>) -> usize {
    let tensor = OmegaTensor::word_window(0, Vec::new(), &[F128::zero(); WORD_BITS]).unwrap();
    let fields = Prefix::weight_fields(&Omega::tensors(vec![tensor]).unwrap());
    let families = checked.port_plan().families();
    Prefix::capacity(families, families.len() * WORDS * fields).unwrap()
}

struct CheckPorts<'a> {
    session: &'a CudaSession<'a>,
    shape: &'a Shape,
    reference: &'a [u8],
    checked_count: Cell<usize>,
}

impl ProvingBackend for CheckPorts<'_> {
    type Sink = ClearSends;
    type Oracle<S: BitsCommitmentProver> = CudaOracle<S>;
    type Resident = CudaResidentRows;
    fn from_host_state<S: BitsCommitmentProver>(s: S::DispatchState) -> CudaOracle<S> {
        CudaSession::from_host_state::<S>(s)
    }
    fn host_state<S: BitsCommitmentProver>(
        o: CudaOracle<S>,
    ) -> Result<S::DispatchState, CudaOracle<S>> {
        CudaSession::host_state::<S>(o)
    }
    fn ingress<'a, S: BitsCommitmentScheme>(
        &self,
        checked: &CheckedInputs<'_, S>,
        rows: TraceRows<'a, CudaResidentRows>,
    ) -> Result<TraceRows<'a, CudaResidentRows>, BinaryJoltProverError> {
        self.session
            .track_ingress(checked, || self.session.stage_ingress(rows))
    }
    fn commit_trace<S: BitsCommitmentProver, T: PreparedTranscript>(
        &self,
        commit: TraceCommit<'_, S>,
        rows: TraceRows<'_, CudaResidentRows>,
        transcript: &mut T,
        execution: CommitExecution,
    ) -> Result<(S::Commitment, CudaOracle<S>), PcsDispatchError> {
        commit_into_session(self.session, commit, rows, transcript, execution)
    }
    fn outer_stream<S: BitsCommitmentScheme, T: PreparedTranscript, D: DigitWord>(
        &self,
        checked: &CheckedInputs<'_, S>,
        kernels: &mut CpuKernels<'_, D>,
        witness: BinaryWitnessView<'_>,
        transcript: &mut T,
        vectors: &mut VectorProver,
        wire: &mut WireOutput,
        sends: &mut Self::Sink,
    ) -> Result<OuterOutput, BinaryJoltProverError> {
        expand_into_session(self.session, checked, kernels, witness)?;
        CpuBackend.outer_stream(checked, kernels, witness, transcript, vectors, wire, sends)
    }
    fn has_resident_ports<S: BitsCommitmentScheme>(
        &self,
        checked: &CheckedInputs<'_, S>,
        proof: ProofScope,
    ) -> bool {
        let resident = self.session.has_resident_ports(checked, proof);
        if resident {
            assert!(
                !self
                    .session
                    .has_resident_ports(checked, ProofScope::issue().unwrap()),
                "has_resident_ports must reject foreign ProofScope"
            );
        }
        resident
    }
    fn memory_bytecode_stream<S: BitsCommitmentScheme, T: PreparedTranscript, D: DigitWord>(
        &self,
        checked: &CheckedInputs<'_, S>,
        kernels: &mut CpuKernels<'_, D>,
        (transcript, wire): (&mut T, &mut WireOutput),
        inputs: MemoryBytecodeInputs<'_>,
        host: impl FnOnce(
            &mut T,
            &mut CpuKernels<'_, D>,
            &mut WireOutput,
            &mut Self::Sink,
        ) -> Result<(), BinaryJoltProverError>,
        sends: &mut Self::Sink,
    ) -> Result<Output, BinaryJoltProverError> {
        let admitted = verify::from_upstream(
            checked,
            inputs.router_slots,
            inputs.router_cycles,
            inputs.memory_read,
            inputs.memory_value,
            inputs.bigint_lanes,
        )?;
        let challenges = admitted.batch.draw_challenges(transcript).unwrap();
        let before_host = replay_verifier(transcript.integer_prover_transcript());
        host(transcript, kernels, wire, sends)?;
        let mut verifier = replay_verifier(transcript.integer_prover_transcript());
        let members = kernels.apply_state(TakeHosted(Host::Bytecode)).unwrap();
        self.shape.validate_hosted_bytecode(checked, &members)?;
        let groups = hosted_groups(checked).unwrap();
        let mut cursor = 0;
        let mut first_port = None;
        for group in &groups {
            let slice = &members[cursor..cursor + group.degrees.len()];
            if let Family::Port { id } = group.family {
                let geometry = checked
                    .port_families()
                    .families()
                    .iter()
                    .find(|g| g.id == id)
                    .unwrap();
                let Selector::Tiles(tiles) = &geometry.family.selector else {
                    return Err(BinaryJoltProverError::Device("expected tiled ports".into()));
                };
                let live = tiles.live() as usize;
                assert_eq!(live, 1);
                let image =
                    CompactPortFamilyImage::lower(slice, group, &geometry.family, live).unwrap();
                assert_eq!(image.num_pushed_cols, 1);
                assert_eq!(image.replay.is_some(), first_port.is_none());
                if first_port.is_none() {
                    first_port = Some((group, geometry, (cursor, cursor + group.degrees.len())));
                }
            }
            cursor += group.degrees.len();
        }
        let (first_port_group, first_geometry, (first_start, first_end)) = first_port.unwrap();
        let replay = kernels.session().port_replay().unwrap();
        let prefix = Prefix::new(
            checked.port_plan(),
            &replay.prefix.as_ref().unwrap().as_prefix(),
        )
        .unwrap();
        assert_eq!(prefix.field_count(), fixture_prefix_capacity(checked));
        let (slot, family) = checked
            .port_plan()
            .families()
            .iter()
            .enumerate()
            .find(|(_, family)| family.id == first_geometry.id)
            .unwrap();
        let kind = CompactPortKind::for_family(family).unwrap().unwrap();
        let (cycle, event) = inputs
            .witness
            .ram_port_events()
            .records()
            .find(|(_, words)| words[0].id.family == family.id)
            .unwrap();
        let pair = Pair {
            kind: if family.writes {
                AccessKind::SD
            } else {
                AccessKind::LD
            },
            offset: 7,
        };
        let local = family
            .lowering
            .pairs()
            .iter()
            .position(|p| *p == pair)
            .unwrap();
        let keys = [cycle as u64 | ((event[0].address as u64) << 32) | ((local as u64) << 57)];
        let words: Vec<_> = event
            .iter()
            .map(|w| w.access.delta().unwrap_or(0))
            .collect();
        assert_eq!(words.len(), kind.word_stride());
        let mut sub = Shape::new(checked.log_T() as u32, 1, vec![]);
        let stage = MEMORY_BYTECODE..=MEMORY_BYTECODE;
        let keys_id = sub.table(keys.len(), stage.clone()).unwrap();
        let words_id = sub.table(words.len(), stage.clone()).unwrap();
        let prefix_id = sub.table(prefix.field_count(), stage).unwrap();
        let interp_data = interpolation_table().unwrap();
        let interp_id = sub
            .table(interp_data.len(), MEMORY_BYTECODE..=MEMORY_BYTECODE)
            .unwrap();
        let fault_id = sub
            .table::<u32>(4, MEMORY_BYTECODE..=MEMORY_BYTECODE)
            .unwrap();
        let plan = PortProjectionPlan::declare(
            &mut sub,
            first_geometry,
            first_port_group,
            MEMORY_BYTECODE,
            slot,
        )
        .unwrap();
        #[cfg(feature = "cuda")]
        let sub_backend = CudaBackend::new(0, &sub).unwrap();
        #[cfg(not(feature = "cuda"))]
        let sub_backend = CudaBackend::backed(&sub).unwrap();
        let sub_session = sub_backend.session(&sub).unwrap();
        let interp_tbl = DeviceTable::from_host(sub_session.context(), interp_id, &interp_data)
            .unwrap()
            .into_read_only();
        let fault_tbl =
            DeviceTable::from_host(sub_session.context(), fault_id, &[0u32; 4]).unwrap();
        let scope = kernels.session().proof_scope();
        let ctx = sub_session.context();
        let prefix_tbl = DeviceTable::from_host(ctx, prefix_id, prefix.fields())
            .unwrap()
            .into_read_only();
        let headers = DeviceTable::from_host(ctx, keys_id, &keys)
            .unwrap()
            .into_read_only();
        let deltas = DeviceTable::from_host(ctx, words_id, &words)
            .unwrap()
            .into_read_only();
        plan.bind_source(PortSourceBinding::CompactScatter {
            slot: ValidatedCompactPortSlot {
                slot,
                family_id: first_geometry.id,
                kind,
                record_bits: first_geometry.family.records,
                capacity: plan.declared_capacities().capacity,
                live: keys.len(),
                headers: Some(CompactPortHeaders::Crossing(headers)),
                words: Some(deltas),
            },
            identity: CompactPortIdentity {
                proof: scope,
                generation: 1,
                log_t: checked.log_T() as u32,
                address_bits: checked.log_K_ram() as u32,
                lowest_address: checked.layout().lowest_address(),
                families_count: checked.port_families().families().len() as u32,
            },
            prefix: None,
        })
        .unwrap();
        let mut stream = Stream::new(&self.reference[wire.position()..], wire.position());
        let widths = checked
            .hosting()
            .unwrap()
            .widths(RoundBatch::Bytecode, &admitted.batch.geometry().unwrap())
            .unwrap();
        let mut rounds = CompressedSumcheckProof {
            round_polynomials: Vec::with_capacity(widths.len()),
            pow_nonces: Vec::new(),
        };
        for width in widths {
            let (fields, nonce) = stream.round(width, phase_bits(width as u64).unwrap())?;
            rounds.round_polynomials.push(CompressedPoly::new(
                fields.lanes().map(F128::from_raw).collect(),
            ));
            rounds.pow_nonces.extend(nonce.map(u64::from));
        }
        let native = stream.vector(OUTPUTS)?;
        let committed = checked.preprocessing().key().is_some();
        let mut fields = native[..if committed { native.len() } else { 1 }].to_vec();
        let mut wires = groups
            .iter()
            .map(|group| stream.vector(group.fields).unwrap())
            .collect::<Vec<_>>()
            .into_iter();
        self.session.with_proof_expansion(scope, |trace| {
            let trace = trace.unwrap();
            let sources = Sources {
                context: sub_session.context(),
                proof: scope,
                trace,
                committed: None,
                upstream: &inputs,
                before_host: &before_host,
                port_replay: kernels.session().port_replay(),
                port_interpolation: Some(&interp_tbl),
                port_fault: Some(&fault_tbl),
                port_prefix: Some(&prefix_tbl),
            };
            let mut senders: Vec<Box<dyn Sender<ClearDomain>>> = Vec::new();
            if groups[0].family == Family::IntegerM {
                let Some(HostedDeviceSpec::RecordCheck(spec)) = members[0].device_spec() else {
                    return Err(BinaryJoltProverError::Device("expected IntegerM".into()));
                };
                fields.extend(wires.next().unwrap());
                senders.push(Box::new(spec.reduction));
            }
            let wire_refs: Vec<&[F128]> = wires.as_slice().iter().map(Vec::as_slice).collect();
            fields.extend(wire_refs.concat());
            let port = &members[first_start..first_end];
            let no_prefix = Sources {
                port_prefix: None,
                ..sources
            };
            assert!(plan.prepare(no_prefix, port).is_err());
            let resident = plan.prepare(sources, port).unwrap();
            let piece = resident.piece();
            let spec = if let Ok(Piece::Ports(spec)) = piece {
                Some(spec)
            } else {
                None
            };
            let spec = spec.unwrap();
            sources.port_checks(checked, spec, &wire_refs, |held| {
                let mut senders: Vec<Box<dyn Sender<ClearDomain> + '_>> = senders;
                senders.extend(held.iter().map(|held| Box::new(held) as _));
                let shape = Members {
                    senders,
                    columns: None,
                };
                let mut evidence =
                    Decoded::hosted("memory.bytecode", &mut verifier, &rounds, fields);
                let (.., endpoints) = verify::verify_batch(
                    checked,
                    admitted.view(),
                    &challenges,
                    &shape,
                    (&mut evidence, &mut ClearDomain),
                )?;
                let checks = held.iter().flat_map(Held::checks).collect::<Vec<_>>();
                let checked_count = shape.members().count();
                assert_eq!(endpoints.len(), checked_count);
                #[cfg(feature = "test-utils")]
                {
                    let points = &endpoints[first_start..first_end];
                    let mirror = plan.eval_host_mirror_for_test(
                        port,
                        &points[0].point,
                        Some(prefix.fields()),
                    )?;
                    assert_eq!(mirror.outputs, wire_refs[0]);
                    for (i, rounds) in mirror.rounds.into_iter().enumerate() {
                        let point = &points[i].point;
                        assert_eq!(rounds.len(), point.len());
                        let mut claim = port[i].input_claim();
                        for (mut wire, &draw) in rounds.into_iter().zip(point) {
                            assert_eq!(wire[1..].iter().copied().sum::<F128>(), claim);
                            if wire.len() > 2 {
                                wire[1..].rotate_right(1);
                            }
                            claim = wire.iter().rev().fold(F128::zero(), |v, &c| v * draw + c);
                        }
                        assert_eq!(claim, checks[i].expected_final_claim(point).unwrap());
                    }
                }
                self.checked_count.set(checked_count);
                Ok(())
            })?;
            drop(resident);
            drop(plan.prepare(sources, port)?);
            plan.clear_source();
            assert!(plan.check_bound_proof(scope).is_err());
            Ok(())
        })?;
        assert_eq!(self.checked_count.get(), members.len());
        Err(BinaryJoltProverError::Device(Box::new(Prepared)))
    }
}

// keep: (a) hosted_bytecode_ports refuses shapes without compact memory.read before CUDA setup, and validates symbolic straddle proofs when memory.read+value are declared
#[cfg(not(feature = "cuda"))]
#[test]
fn hosted_bytecode_ports_prepares_and_validates_straddle_proof() {
    use crate::CapabilityMiss;
    use std::error::Error as StdError;

    let find_capability_miss = |err: &BinaryJoltProverError| -> Option<CapabilityMiss> {
        std::iter::successors(Some(err as &dyn StdError), |&e| e.source())
            .find_map(|e| e.downcast_ref::<CapabilityMiss>())
            .copied()
    };

    for (elf, cfg) in [
        (straddle_elf(), Configuration::RV64I.with(Addon::Zicclsm)),
        (
            rv64im_straddle_elf(),
            Configuration::RV64I.with(Addon::M).with(Addon::Zicclsm),
        ),
    ] {
        let (f, _) = prepare_elf(&elf, cfg, 8).unwrap();
        let (f2, _) = prepare_elf(&elf, cfg, 8).unwrap();
        let cpu = BinaryJoltBackend::optimized();
        let proof = prove_cpu(&f.preprocessing, &f.statement, &f.witness, &cpu).unwrap();
        let checked = inspect_checked(&proof, f.preprocessing.verifier(), &f.statement).unwrap();
        let sheets = 1 << checked.families().placement().log_committed_sheets();
        let log_t = checked.log_T() as u32;

        // Without compact `memory.read` + `memory.value`, normal ingress refuses early
        // with `CapabilityMiss::HostedPortReadLayout` before any CUDA setup.
        let mut missing_read = Shape::new(log_t, sheets, vec![]);
        missing_read
            .expand(ExpandCapacity::for_trace(
                log_t,
                true,
                f.witness.bytecode().rows().len(),
            ))
            .unwrap();
        missing_read
            .memory_bytecode(checked.log_K_bytecode())
            .unwrap();
        let assert_missing = |result| {
            assert!(matches!(
                result,
                Err(ScheduleError::Capability(
                    CapabilityMiss::HostedPortReadLayout
                ))
            ));
        };
        assert_missing(missing_read.hosted_bytecode_ports(&checked));
        assert_missing(missing_read.hosted_bytecode_mixed(&checked));
        // Construct an incomplete layout directly to exercise the independent ingress check.
        missing_read
            .declare_port_groups(&checked, &hosted_groups(&checked).unwrap())
            .unwrap();
        let _ = fits(&missing_read).unwrap();
        let backend = CudaBackend::emulated(&missing_read).unwrap();
        let session = backend.session(&missing_read).unwrap();
        let err = session
            .ingress(&checked, TraceRows::Host(f.witness.bits()))
            .err()
            .unwrap();
        assert_eq!(
            find_capability_miss(&err),
            Some(CapabilityMiss::HostedPortReadLayout),
            "{cfg:?}: expected CapabilityMiss::HostedPortReadLayout, got {err:?}"
        );
        assert_eq!(session.device_work().ingress, 0);
        assert_eq!(session.expansions(), 0);

        // With compact `memory.read` + `memory.value`, ingress admits hosted ports and
        // `CheckPorts` prepares `PortProjectionPlan` and checks the batch on the engine.
        let mut complete = Shape::new(log_t, sheets, vec![]);
        complete
            .expand(ExpandCapacity::for_trace(
                log_t,
                true,
                f2.witness.bytecode().rows().len(),
            ))
            .unwrap();
        complete
            .memory_read_for_families(
                checked.families(),
                checked.port_plan(),
                checked.port_families(),
                fixture_prefix_capacity(&checked),
            )
            .unwrap();
        complete.memory_bytecode(checked.log_K_bytecode()).unwrap();
        assert_missing(complete.hosted_bytecode_ports(&checked));
        assert_missing(complete.hosted_bytecode_mixed(&checked));
        complete.memory_value(checked.layout()).unwrap();
        complete.hosted_bytecode_ports(&checked).unwrap();
        let _ = fits(&complete).unwrap();
        let backend2 = open_backend(&complete);
        let session2 = backend2.session(&complete).unwrap();
        let probe = CheckPorts {
            session: &session2,
            shape: &complete,
            reference: &proof,
            checked_count: Cell::new(0),
        };
        let check_res = prove_owned(
            &f2.preprocessing,
            &f2.statement,
            f2.witness,
            &cpu,
            &probe,
            |_| {},
        );
        assert!(
            matches!(
                &check_res,
                Err(BinaryJoltProverError::Batch { batch: "memory.bytecode", source })
                    if matches!(source.as_ref(), BinaryJoltProverError::Device(error) if error.is::<Prepared>())
            ),
            "{:?}",
            check_res.err()
        );
        assert!(probe.checked_count.get() > 0);
    }
}

// keep: (c) CUDA hosted_bytecode_ports prepares and validates the stride-32 PortProjectionPlan on GPU
#[cfg(feature = "cuda")]
#[test]
#[ignore = "device suite: cargo nextest run --run-ignored only -p binary-jolt-cuda"]
fn hosted_bytecode_ports_cuda_prepares_and_validates_straddle_proof() {
    let cpu = BinaryJoltBackend::optimized();

    for (elf, cfg) in [
        (straddle_elf(), Configuration::RV64I.with(Addon::Zicclsm)),
        (
            rv64im_straddle_elf(),
            Configuration::RV64I.with(Addon::M).with(Addon::Zicclsm),
        ),
    ] {
        let (f, _) = prepare_elf(&elf, cfg, 8).unwrap();
        let expected = prove_cpu(&f.preprocessing, &f.statement, &f.witness, &cpu).unwrap();
        let checked = inspect_checked(&expected, f.preprocessing.verifier(), &f.statement).unwrap();
        let sheets = 1 << checked.families().placement().log_committed_sheets();
        let log_t = checked.log_T() as u32;
        let mut shape = Shape::new(log_t, sheets, vec![]);
        shape
            .expand(ExpandCapacity::for_trace(
                log_t,
                true,
                f.witness.bytecode().rows().len(),
            ))
            .unwrap();
        shape
            .memory_read_for_families(
                checked.families(),
                checked.port_plan(),
                checked.port_families(),
                fixture_prefix_capacity(&checked),
            )
            .unwrap();
        shape.memory_value(checked.layout()).unwrap();
        shape.memory_bytecode(checked.log_K_bytecode()).unwrap();
        shape.hosted_bytecode_ports(&checked).unwrap();

        let check_backend = open_backend(&shape);
        let check_session = check_backend.session(&shape).unwrap();
        let probe = CheckPorts {
            session: &check_session,
            shape: &shape,
            reference: &expected,
            checked_count: Cell::new(0),
        };
        let check_res = prove_owned(
            &f.preprocessing,
            &f.statement,
            f.witness,
            &cpu,
            &probe,
            |_| {},
        );
        assert!(
            matches!(
                &check_res,
                Err(BinaryJoltProverError::Batch { batch: "memory.bytecode", source })
                    if matches!(source.as_ref(), BinaryJoltProverError::Device(error) if error.is::<Prepared>())
            ),
            "{:?}",
            check_res.err()
        );
        assert!(probe.checked_count.get() > 0);
    }
}
