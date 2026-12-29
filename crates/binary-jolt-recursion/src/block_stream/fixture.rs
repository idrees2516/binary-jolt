use super::ChunkPublication;
#[cfg(feature = "scoped-eth")]
use super::{scoped::admit_genesis, BlockSource, ProgramRequest, ScoutSource};
#[cfg(feature = "scoped-eth")]
use crate::guest::fixture::{CutObservation, FixtureExecution};
use crate::{
    continuation::request::{encode_scoped, EncodeRequest, Incoming, Predecessor},
    guest::ChunkRequest,
    PipelineResult,
};
#[cfg(feature = "scoped-eth")]
use binary_jolt_trace::IncrementalMemoryCallAdapter;
use binary_jolt_verifier::admission::descriptor::RegistrationDescriptor;
#[cfg(feature = "scoped-eth")]
use binary_jolt_verifier::{admission::Admission, statement::Statement};
#[cfg(feature = "scoped-eth")]
use std::num::NonZeroUsize;

#[cfg(feature = "scoped-eth")]
pub(crate) struct FixtureReplay {
    pub(crate) genesis: Statement,
    pub(crate) rows: usize,
    pub(crate) cuts: Vec<CutObservation>,
}

#[cfg(feature = "scoped-eth")]
pub(crate) fn replay_scoped_base(
    request: ProgramRequest<'_>,
    admission: &Admission,
    key: &[u8],
    mut execution: FixtureExecution,
    cut_ends: Option<&[usize]>,
) -> PipelineResult<FixtureReplay> {
    let advice = request.advice;
    let (program, genesis) = admit_genesis(request, admission, key)?;
    let source = BlockSource {
        genesis: &genesis,
        source: &program.source,
        preprocessing: &program.preprocessing,
        memory: program.memory,
        protected: &program.protected,
        advice,
        native_scout: ScoutSource::Interpreter,
    };
    let mut cuts = CutObservation::for_ends(cut_ends)?;
    let image = program.preprocessing.image();
    let bytecode = program.preprocessing.bytecode();
    let sink = IncrementalMemoryCallAdapter::new(
        bytecode,
        &image,
        genesis.device.memory_layout.clone(),
        program
            .preprocessing
            .verifier()
            .program()
            .metadata()
            .entry_pc,
        |batch| {
            execution.observe(
                bytecode,
                cut_ends.map(|ends| (ends, cuts.as_mut_slice())),
                batch,
            )
        },
    )?;
    let mut traced = source
        .tracer()
        .with_streaming_rows(NonZeroUsize::new(1 << 16).ok_or("zero source batch")?)
        .trace_into(&program.source, source.inputs(), sink)?;
    traced.device.untrusted_advice.clear();
    if traced.device != genesis.device || traced.device.panic {
        return Err("trace public I/O or terminal differs from statement".into());
    }
    let (_, stall) = traced.trace;
    execution.check_halt(bytecode, stall.next_pc)?;
    Ok(FixtureReplay {
        genesis,
        rows: execution.rows,
        cuts,
    })
}

impl ChunkPublication<'_> {
    pub(crate) fn encode_in_scope(
        &self,
        index: usize,
        count: u32,
        row: &RegistrationDescriptor,
    ) -> PipelineResult<ChunkRequest> {
        let proof = self.proof(index)?;
        let statement = self.statement(index)?;
        let certificate = self.certificate(index)?;
        let first = self.chunks.first().ok_or("missing first chunk")?;
        let incoming = match index.checked_sub(1).zip(certificate) {
            Some((previous, certificate)) => {
                let prior = self.chunks.get(previous).ok_or("missing prior chunk")?;
                Some(Incoming {
                    predecessor: Predecessor {
                        statement: self.statement(previous)?,
                        log_ram: prior.log_K_ram,
                        receipt: self.receipt(previous)?,
                    },
                    certificate,
                })
            }
            None => None,
        };
        let (context, request) = encode_scoped(
            EncodeRequest {
                configuration: self.configuration,
                key: self.key,
                genesis: self.genesis,
                genesis_log_ram: first.log_K_ram,
                chunk: statement,
                chunk_count: count,
                advice: self.advice,
                proof,
                incoming,
            },
            row,
        )
        .map_err(|code| format!("could not encode chunk {index} ({code})"))?;
        Ok(ChunkRequest { context, request })
    }

    /// Encodes a non-last chunk with `chunk_cap` as a placeholder count so the
    /// invariant wire body is built during the base stream and bound once the final count arrives.
    pub(crate) fn encode_invariant(
        &self,
        index: usize,
        row: &RegistrationDescriptor,
    ) -> PipelineResult<(ChunkRequest, u32)> {
        let cap = self.advice.n_max();
        let idx = u32::try_from(index)?;
        if cap < 2 || idx.saturating_add(1) >= cap {
            return Err(format!("chunk {index} cannot use invariant placeholder {cap}").into());
        }
        let first = self.chunks.first().ok_or("missing first chunk")?;
        let req = self.encode_in_scope(index, cap, row)?;
        let mut hdr = [0_u8; 14];
        hdr[0] = u8::try_from(self.configuration.mask())?;
        hdr[1] = first.log_K_ram;
        hdr[2..6].copy_from_slice(&cap.to_le_bytes());
        hdr[6..10].copy_from_slice(&cap.to_le_bytes());
        hdr[10..14].copy_from_slice(&idx.to_le_bytes());
        let ctx_len = u64::try_from(req.context.len())?.to_le_bytes();
        let req_hdr = REQUEST_CONTEXT_PREFIX + CONTEXT_HEADER_START;
        if req.request.get(8..16) != Some(ctx_len.as_slice())
            || req
                .context
                .get(CONTEXT_HEADER_START..CONTEXT_HEADER_START + 14)
                != Some(&hdr[..])
            || req.request.get(req_hdr..req_hdr + 14) != Some(&hdr[..])
        {
            return Err(
                "chunk request header layout disagrees with invariant patch offsets".into(),
            );
        }
        Ok((req, cap))
    }

    /// Patches the final `chunk_count` into a pre-encoded non-last chunk request and validates it.
    pub(crate) fn bind_invariant_count(
        request: &mut ChunkRequest,
        index: usize,
        chunk_cap: u32,
        count: u32,
    ) -> PipelineResult<()> {
        if !(2..=chunk_cap).contains(&count) || index >= count as usize {
            return Err(format!("chunk {index} cannot bind count {count}").into());
        }
        let bytes = count.to_le_bytes();
        for (buf, off) in [
            (&mut request.context, CONTEXT_COUNT_OFFSET),
            (
                &mut request.request,
                REQUEST_CONTEXT_PREFIX + CONTEXT_COUNT_OFFSET,
            ),
        ] {
            buf.get_mut(off..off + 4)
                .ok_or("missing chunk_count slot")?
                .copy_from_slice(&bytes);
        }
        let _ = request
            .parse()
            .map_err(|code| format!("could not bind chunk {index} count ({code})"))?;
        Ok(())
    }
}

const CONTEXT_HEADER_START: usize = 8 + 32;
const CONTEXT_COUNT_OFFSET: usize = CONTEXT_HEADER_START + 2 + 4;
const REQUEST_CONTEXT_PREFIX: usize = 16;

#[cfg(test)]
mod tests {
    use binary_jolt_arith_test_support::asm;
    use binary_jolt_verifier::admission::{
        descriptor::rows::{self, RV64IM_ALL_XBIGINT},
        Admission, DescriptorPolicy,
    };
    use common::jolt_device::MemoryConfig;
    use tracer::emulator::elf_analyzer::test_elf::{build_elf64, StrtabOrder};

    use super::*;
    use crate::block_stream::{ProgramRequest, RamPlan, StreamEvent, StreamPurpose, CHUNK_CAP};

    // keep: (d) binding the final chunk count onto a pre-encoded request must match encode_in_scope byte-for-byte
    #[test]
    fn invariant_chunk_request_binds_byte_identical_to_encode_in_scope() -> PipelineResult<()> {
        const LOG_T: u8 = 6;
        let row = rows::scoped_eth_block(RV64IM_ALL_XBIGINT)?;
        let admission = Admission::admit(
            DescriptorPolicy::with_continuations(CHUNK_CAP),
            &row.encode(),
        )?;
        let mut words = vec![asm::addi(0, 0, 0); (2 << LOG_T) + 2];
        words.push(asm::jolt_success());
        let program = ProgramRequest {
            program: build_elf64(&words, &[], StrtabOrder::GnuLd),
            public_input: Vec::new(),
            advice: b"advised",
            chunk_cap: CHUNK_CAP,
            expected_output: Vec::new(),
            memory: MemoryConfig {
                max_input_size: 0,
                max_output_size: 32,
                max_trusted_advice_size: 0,
                max_untrusted_advice_size: 256,
                stack_size: 256,
                heap_size: 0x20000,
                program_size: Some(0),
            },
            configuration: row.fields().configuration,
            log_T: LOG_T,
            ram: RamPlan::Automatic,
            replay_cuts: None,
            native_scout: None,
        };
        let mut preencoded: Vec<(ChunkRequest, u32)> = Vec::new();
        program.run_admitted(&admission, StreamPurpose::Recursive, |event| {
            if let StreamEvent::Chunk(publication) = event {
                if !publication.last {
                    for index in preencoded.len()..publication.chunks.len() {
                        preencoded.push(publication.encode_invariant(index, &row)?);
                    }
                } else {
                    let count = u32::try_from(publication.chunks.len())?;
                    assert_eq!(preencoded.len() + 1, publication.chunks.len());
                    for (index, (mut bound, cap)) in preencoded.drain(..).enumerate() {
                        ChunkPublication::bind_invariant_count(&mut bound, index, cap, count)?;
                        let direct = publication.encode_in_scope(index, count, &row)?;
                        assert_eq!(bound.context, direct.context);
                        assert_eq!(bound.request, direct.request);
                    }
                }
            }
            Ok(())
        })?;
        Ok(())
    }
}
