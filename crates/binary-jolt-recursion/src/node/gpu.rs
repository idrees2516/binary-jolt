use std::{
    panic::resume_unwind,
    thread::{Builder as ThreadBuilder, JoinHandle},
};

use binary_jolt_arith::{
    family::capacity::{RecordEntries, RecordEntry, RecordType},
    integer::MOpcode,
    keccak::KeccakPartition,
    Mode,
};
use binary_jolt_cuda::{device::ExpandCapacity, CudaBackend, GpuError, MemoryWork, Shape};
use binary_jolt_isa::PortCall;
use binary_jolt_prover::{
    continuation::capacity::CapacityPolicy, error::BinaryJoltProverError,
    optimized::source::SourcePreparation, plane::BinaryJoltWitness,
    prover::prove_with_untrusted_advice_in,
};
use binary_jolt_verifier::statement::FamilyDescriptor;

use super::{
    AdviceRegion, BinaryJoltBackend, CheckedInputs, Error, Execution, GuestImage, HostNode,
    LeafPreparation, NodeImage, NodeKind, NodeProof, NodeProver, NodeResult, PipelineResult,
    PreparedNode, RegistrationDescriptor, SerializedNodeProof,
};

/// Proves recursion nodes on one CUDA device, allocating or replanning its arena on dispatch.
#[derive(Default)]
pub struct GpuNodeProver {
    ordinal: usize,
    arena: Option<Arena>,
    idle: Option<CudaBackend>,
    retiring: Option<JoinHandle<()>>,
}

struct Arena {
    program: [u8; 32],
    advice_log_words: u8,
    expansion: ExpandCapacity,
    families: FamilyDescriptor,
    shape: Shape,
    backend: CudaBackend,
}

struct GpuNodePlan {
    program: [u8; 32],
    advice_log_words: u8,
    expansion: ExpandCapacity,
    families: FamilyDescriptor,
    shape: Shape,
}

pub struct GpuNodeRequest {
    prepared: PreparedNode,
    #[cfg(all(test, unix, any(target_arch = "aarch64", target_arch = "x86_64")))]
    records: RecordEntries,
    plan: GpuNodePlan,
}

fn device(error: impl Into<Box<dyn Error + Send + Sync>>) -> BinaryJoltProverError {
    BinaryJoltProverError::Device(error.into())
}

impl GpuNodeProver {
    pub fn new(ordinal: usize) -> Self {
        Self {
            ordinal,
            arena: None,
            idle: None,
            retiring: None,
        }
    }

    fn join_retiring(&mut self) {
        if let Some(handle) = self.retiring.take() {
            if let Err(payload) = handle.join() {
                resume_unwind(payload);
            }
        }
    }

    fn retire_witness(&mut self, witness: BinaryJoltWitness, advice: Vec<u8>) {
        // Keep at most one retired witness unmapping off the GPU thread at a time.
        self.join_retiring();
        self.retiring = ThreadBuilder::new()
            .name("jolt-node-drop".to_owned())
            .spawn(move || {
                drop(witness);
                drop(advice);
            })
            .ok();
    }

    fn finish_backends(&mut self) -> Result<(), GpuError> {
        self.join_retiring();
        let mut first_error = None;
        if let Some(arena) = self.arena.take() {
            if let Err(error) = arena.backend.finish_idle() {
                let _ = first_error.get_or_insert(error);
            }
        }
        if let Some(backend) = self.idle.take() {
            if let Err(error) = backend.finish_idle() {
                let _ = first_error.get_or_insert(error);
            }
        }
        first_error.map_or(Ok(()), Err)
    }
}

impl Drop for GpuNodeProver {
    fn drop(&mut self) {
        if let Some(handle) = self.retiring.take() {
            let _ = handle.join();
        }
    }
}

// Count only the captured events before replay consumes them. The witness retains
// the per-opcode M buckets, but not a public census of the flag families.
fn flag_counts(execution: &Execution) -> NodeResult<[usize; RecordType::COUNT]> {
    let records = execution
        .precompile_records
        .as_ref()
        .ok_or("missing node precompile records")?;
    let mut counts = [0; RecordType::COUNT];
    for record in &records.gf {
        let ty = record
            .class()
            .and_then(|class| u8::try_from(class).ok())
            .and_then(|class| RecordType::binary(Mode::Gf(class)))
            .ok_or("invalid node GF record class")?;
        counts[usize::from(ty.id())] += 1;
    }
    for record in &records.carryless {
        let ty = record
            .class()
            .and_then(|class| u8::try_from(class).ok())
            .and_then(|class| RecordType::binary(Mode::Cl(class)))
            .ok_or("invalid node carryless record class")?;
        counts[usize::from(ty.id())] += 1;
    }
    for port in &execution.ports {
        let PortCall::Keccak(call) = port.call else {
            return Err("recursion node trace contains a bigint instruction".into());
        };
        counts[usize::from(RecordType::Keccak(KeccakPartition::of(call)).id())] += 1;
    }
    for straddle in &execution.straddles {
        let ty = RecordType::straddle(straddle.pair).ok_or("invalid node straddle pair")?;
        counts[usize::from(ty.id())] += 1;
    }
    Ok(counts)
}

impl NodeProver for GpuNodeProver {
    type Image = HostNode;
    type Request = GpuNodeRequest;
    type Proof = SerializedNodeProof;

    fn load(
        &mut self,
        image: GuestImage,
        kind: NodeKind,
        row: RegistrationDescriptor,
        key: Option<&[u8]>,
    ) -> PipelineResult<NodeImage<HostNode>> {
        // Release any arena from an earlier run before a new base stream allocates on the card.
        self.finish_backends()?;
        let loaded = HostNode::load(image, kind, row, key)?;
        loaded.prepared.prewarm();
        Ok(loaded)
    }

    fn prepare(node: &HostNode, public: &[u8], advice: &[u8]) -> NodeResult<GpuNodeRequest> {
        let (trace, mut counts) = node.prepare_with(
            public,
            advice,
            #[cfg(feature = "scoped-eth")]
            Default::default(),
            |_, _| {},
            flag_counts,
        )?;
        let prepared = trace.into_request();
        let integer = prepared
            .witness
            .integer_records()
            .ok_or("missing node integer records")?;
        for opcode in MOpcode::ALL {
            counts[usize::from(RecordType::M(opcode).id())] = integer.cycles(opcode).len();
        }
        let policy = CapacityPolicy::default();
        let mut entries = Vec::new();
        for (id, count) in counts.into_iter().enumerate() {
            let ty = RecordType::from_id(id as u8).ok_or("unknown node record type")?;
            let count = u32::try_from(count)?;
            if let Some(capacity) = policy.capacity(ty, count)? {
                entries.push(RecordEntry::new(
                    ty,
                    capacity.get(),
                    ty.has_count().then_some(count),
                )?);
            }
        }
        let records = RecordEntries::new(entries)?;
        #[cfg(all(test, unix, any(target_arch = "aarch64", target_arch = "x86_64")))]
        let saved_records = records.clone();
        let pre = &node.preprocessing;
        let checked = CheckedInputs::of_record_header(
            pre,
            &prepared.statement,
            prepared.witness.trace_exponent()?,
            u8::try_from(prepared.witness.layout().log_K_ram())?,
            records,
            prepared.witness.final_pc(),
            true,
        )?;
        let region = AdviceRegion::new(
            &prepared.statement.device.memory_layout,
            prepared.advice.len() as u64,
        )?;
        let expansion = ExpandCapacity::of_witness(&prepared.witness).map_err(device)?;
        let shape = Shape::strict_node(pre, &checked, region, expansion).map_err(device)?;
        let plan = GpuNodePlan {
            program: node.program_digest,
            advice_log_words: region.log_words(),
            expansion,
            families: checked.families().clone(),
            shape,
        };
        Ok(GpuNodeRequest {
            prepared,
            #[cfg(all(test, unix, any(target_arch = "aarch64", target_arch = "x86_64")))]
            records: saved_records,
            plan,
        })
    }

    fn dispatch(
        &mut self,
        node: &HostNode,
        request: GpuNodeRequest,
    ) -> NodeResult<SerializedNodeProof> {
        let GpuNodeRequest {
            prepared:
                PreparedNode {
                    statement,
                    witness,
                    advice,
                    expanded_rows,
                },
            #[cfg(all(test, unix, any(target_arch = "aarch64", target_arch = "x86_64")))]
                records: _,
            plan,
        } = request;
        let pre = &node.preprocessing;
        let matches_arena = self.arena.as_ref().is_some_and(|arena| {
            arena.program == plan.program
                && arena.advice_log_words == plan.advice_log_words
                && arena.expansion.holds(plan.expansion)
                && arena.families == plan.families
        });
        if !matches_arena {
            if !cfg!(feature = "cuda") {
                return Err(device("GpuNodeProver requires the cuda feature").into());
            }
            // Sessions borrow their original shape. Replan the idle backend when one exists.
            let existing = self
                .arena
                .take()
                .map(|arena| arena.backend)
                .or_else(|| self.idle.take());
            let backend = match existing {
                Some(backend) => backend.replan(&plan.shape).map_err(device)?,
                None => CudaBackend::new(self.ordinal, &plan.shape).map_err(device)?,
            };
            self.arena = Some(Arena {
                program: plan.program,
                advice_log_words: plan.advice_log_words,
                expansion: plan.expansion,
                families: plan.families,
                shape: plan.shape,
                backend,
            });
        }
        let wire = {
            let arena = self
                .arena
                .as_ref()
                .ok_or_else(|| device("missing node CUDA arena"))?;
            let session = arena.backend.session(&arena.shape).map_err(device)?;
            if !session.stage_image(pre) {
                return Err(device("could not stage the node image").into());
            }
            let wire = prove_with_untrusted_advice_in(
                pre,
                &statement,
                &witness,
                &BinaryJoltBackend::optimized(),
                &session,
                &advice,
                SourcePreparation::Cpu,
            )?;
            if !session.strict_release_completions().published
                || session.memory_fallbacks() != MemoryWork::default()
            {
                return Err(device("incomplete strict CUDA node proof").into());
            }
            wire
        };
        self.retire_witness(witness, advice);
        Ok(SerializedNodeProof {
            statement,
            wire,
            expanded_rows,
        })
    }

    fn prepare_ahead(
        _active: Option<&GpuNodeRequest>,
    ) -> Option<LeafPreparation<HostNode, GpuNodeRequest>> {
        rayon::current_thread_index()
            .is_none()
            .then_some(Self::prepare)
    }

    fn expanded_rows(request: &GpuNodeRequest) -> Option<usize> {
        Some(request.prepared.expanded_rows)
    }

    fn proof_bytes(proof: &SerializedNodeProof) -> Option<usize> {
        Some(proof.wire.len())
    }

    fn verify(node: &HostNode, proof: SerializedNodeProof) -> NodeResult<NodeProof> {
        node.verify(proof)
    }

    fn route(&self) -> &'static str {
        "strict_node_cuda"
    }

    fn reuse_cuda_backend(&mut self, ordinal: usize, backend: CudaBackend) {
        if self.ordinal == ordinal && self.arena.is_none() {
            self.idle = Some(backend);
        }
    }

    fn finish(mut self) -> PipelineResult<()> {
        self.finish_backends()?;
        Ok(())
    }
}

#[cfg(all(test, unix, any(target_arch = "aarch64", target_arch = "x86_64")))]
#[expect(
    clippy::unwrap_used,
    reason = "the synthetic node must prove and verify"
)]
mod tests;
