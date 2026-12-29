use std::{
    collections::{BTreeMap, BTreeSet, HashMap, HashSet},
    fmt::Write,
};

use binary_jolt_arith::{integer::MOpcode, Addon, Configuration, MemoryCall};
use binary_jolt_isa::{
    BinaryMultiply, PortCall, SourceExecutionError, SourceTraceError, Stride, INSTRUCTION_BYTES,
};
use jolt_program::{execution::TraceError, preprocess::ram::code_region};
use jolt_riscv::SourceInstructionKind as Kind;

use super::{CaptureAbi, NativeBasePlan, StraddleRows, TranspileError};
use crate::source_trace::InstructionTable;
use tracer::instruction::Instruction;

mod access;
mod base;
mod dispatch;
mod segment;

use access::{expanded_access, miss_helper, node_access, straddle_completion, width, word_access};
use base::write_base_preamble;
use segment::{reachable, write_segment_ports, SegmentCodegen};

// The emitted C tests PC alignment and indexes the bytecode table by text slot.
// It steps PCs by the instruction length.
const TEXT_SLOT_BYTES: u64 = Stride::FULL.bytes();
const TEXT_ALIGN_MASK: u64 = TEXT_SLOT_BYTES - 1;
const EXECUTION_REGION_SHIFT: u32 = 10;
pub(super) const BASE_REGION_SHIFT: u32 = 8;
pub(super) const SEGMENT_REGION_SHIFT: u32 = 9;
const SEGMENT_MAX_BB_LEN: usize = 16;
const BASE_MEMORY: &str = include_str!("generate/base_memory.c");

pub(super) struct Source {
    pub text: String,
    pub shards: Option<Shards>,
}

pub(super) struct Shards {
    pub preamble: usize,
    pub regions: Vec<(u64, usize)>,
    pub declarations: String,
    pub dispatcher: usize,
}

const REGION_PARAMETERS: &str = "State*__restrict s,uint64_t budget,Row*out,void*ctx,Memory memory";
const SHARD_LINKAGE: &str = "__attribute__((visibility(\"hidden\"))) ";

#[derive(Clone, Copy)]
struct ExecutionRegion<'a> {
    id: u64,
    shift: u32,
    table: &'a InstructionTable,
    capture: Option<CaptureAbi<'a>>,
    segment: Option<&'a SegmentCodegen>,
    block_targets: Option<&'a HashSet<u64>>,
    known_regions: Option<&'a HashSet<u64>>,
}

impl ExecutionRegion<'_> {
    fn native_call(self, instruction: &Instruction) -> bool {
        let fixture_ports = match self.capture {
            Some(CaptureAbi::Base(plan)) => plan.is_fixture(),
            Some(CaptureAbi::Segment(NativeBasePlan::Fixture(_), _)) => true,
            _ => false,
        };
        self.table.native_call(instruction)
            || (fixture_ports
                && instruction
                    .source_instruction()
                    .row()
                    .inline
                    .and_then(MemoryCall::from_key)
                    .is_some())
    }
}

fn literal(value: u64) -> String {
    format!("UINT64_C({value})")
}

/// Generate direct labels for instructions; runs of canonical NOP padding are
/// encoded as address/index ranges so fixed20 text does not require 2^20 labels.
///
/// With `straddles`, every mode admits misaligned accesses through the
/// second-word callback, and the trace log counts expanded witness rows: a
/// straddling access adds its extra rows to `count` and logs its second old
/// word. Without it, M-free text retains the RV64I translation byte for byte.
///
/// Every entry point returns 0 at a halt (`jolt.success` or `ebreak`), which it
/// neither counts nor records, 1 at the budget, 2 at a PC outside the text, 3
/// at ECALL, 4 at a native call or after a failed memory callback, and 6 after
/// any other fixed point. Region functions also return 5 when control leaves
/// their region, which `jolt_execute` consumes.
#[expect(clippy::unwrap_used, reason = "writing into a String cannot fail")]
pub(super) fn generate(
    instructions: &[Instruction],
    entry: u64,
    straddles: Option<&StraddleRows>,
    execution_plan: Option<&InstructionTable>,
    capture: Option<CaptureAbi<'_>>,
) -> Result<Source, TranspileError> {
    let segment = match capture {
        Some(CaptureAbi::Segment(_, domains)) => Some(SegmentCodegen::new(domains)),
        _ => None,
    };
    let keep = segment
        .as_ref()
        .and_then(|_| reachable(instructions, entry));
    let emitted = || {
        instructions.iter().enumerate().filter(|(index, _)| {
            keep.as_deref()
                .and_then(|rows| rows.get(*index))
                .copied()
                .unwrap_or(true)
        })
    };
    let expanded = straddles.is_some();
    // The expanded ABI appends fields; the RV64I prefix of each struct is shared.
    let (row, ram_bytes) = if expanded {
        (",row_base,added,captures", 96)
    } else {
        ("", 72)
    };
    let (second, memory_bytes) = match capture {
        Some(CaptureAbi::Node(_)) => ("; uint64_t *ram", 40),
        Some(CaptureAbi::Base(_) | CaptureAbi::Segment(..)) => {
            (",second_pre,second_post; uint64_t *ram", 56)
        }
        None if expanded => (",second_pre,second_post", 48),
        None => ("", 32),
    };
    let mut output = format!(
        r#"#include <stdint.h>
#include <stddef.h>
typedef struct {{ uint64_t pc,next_pc,a,b,old,result,address,pre,post; uint32_t index; uint8_t rs1,rs2,rd,tags; }} Row;
typedef struct {{ uint64_t x[32],pc,count; }} State;
typedef struct {{ uint64_t address,pre,post,loaded{second}; }} Mem;
typedef struct {{ uint64_t *ram; uint64_t fast_end,canary_start,canary_end,lowest,ram0,log_base,min_address,max_address{row}; }} FastRam;
static void le64(uint8_t *p,uint64_t v) {{ for(unsigned i=0;i<8;i++)p[i]=(uint8_t)(v>>(8*i)); }}
static inline uint64_t jolt_sltu(uint64_t a,uint64_t b) {{
    uint64_t r=(uint64_t)(a<b);
#if defined(__clang__) && __clang_major__ == 18
    /* Avoid Clang 18 SelectionDAG LegalizeTypes ICE on combineCarryDiamond. */
    __asm__("" : "+r"(r));
#endif
    return r;
}}
typedef int (*Memory)(void*,uint32_t,uint64_t,uint64_t,Mem*);
_Static_assert(sizeof(Row)==80,"source row ABI");
_Static_assert(offsetof(Row,index)==72,"source row ABI");
_Static_assert(sizeof(State)==272,"native state ABI");
_Static_assert(sizeof(FastRam)=={ram_bytes},"native RAM ABI");
_Static_assert(sizeof(Mem)=={memory_bytes},"native memory ABI");
"#
    );
    if capture.is_some() {
        writeln!(
            output,
            "typedef struct {{ uint64_t *next, m_counts[{}], *ram, ram_end, store_floor, min_address, max_address; }} NodeLog;\n_Static_assert(sizeof(NodeLog)=={},\"native node log ABI\");",
            MOpcode::ALL.len(),
            (MOpcode::ALL.len() + 6) * 8,
        )
        .unwrap();
    }
    let base = capture.and_then(CaptureAbi::base).is_some();
    if let Some(segment) = &segment {
        segment.preamble(&mut output);
    }
    if base {
        write_base_preamble(&mut output, expanded, segment.is_some());
    }
    if segment.is_some()
        && emitted().any(|(_, instruction)| {
            instruction
                .source_instruction()
                .row()
                .inline
                .and_then(BinaryMultiply::from_key)
                .is_some()
        })
    {
        output.push_str(include_str!("generate/segment/gf.h"));
    }
    let text_words = code_region(
        instructions
            .iter()
            .map(|instruction| (instruction.address(), false)),
        0,
    )
    .map_err(|error| SourceExecutionError::Trace(TraceError::Preprocessing(error)))?;
    let text = (
        text_words.start as u64 * 8,
        text_words
            .end
            .checked_sub(1)
            .map_or(0, |word| word as u64 * 8 + 7),
    );
    if expanded && !base {
        output.push_str(&miss_helper(text));
    }
    let mut shards = None;
    if let Some(table) = execution_plan {
        let shift = if segment.is_some() {
            SEGMENT_REGION_SHIFT
        } else if base {
            BASE_REGION_SHIFT
        } else {
            EXECUTION_REGION_SHIFT
        };
        let block_targets = if segment.is_some() {
            let mut targets = HashSet::new();
            let _ = targets.insert(entry);
            for (_, instruction) in emitted() {
                let source = instruction.source_instruction();
                if matches!(
                    source.kind(),
                    Kind::BEQ
                        | Kind::BNE
                        | Kind::BLT
                        | Kind::BGE
                        | Kind::BLTU
                        | Kind::BGEU
                        | Kind::JAL
                ) {
                    let imm = source.row().operands.imm as u64;
                    let _ = targets.insert(instruction.address().wrapping_add(imm));
                }
            }
            Some(targets)
        } else {
            None
        };
        let mut regions = BTreeMap::<u64, Vec<_>>::new();
        for (index, instruction) in emitted() {
            let id = instruction.address() >> shift;
            regions.entry(id).or_default().push((index, instruction));
        }
        let known_regions: Option<HashSet<u64>> =
            segment.is_some().then(|| regions.keys().copied().collect());
        let mut dispatch = String::new();
        let preamble = output.len();
        let mut offsets = Vec::new();
        let mut region_ids = Vec::new();
        let mut declarations = String::new();
        if segment.is_some() {
            writeln!(
                declarations,
                "{SHARD_LINKAGE}int jolt_segment_dispatch({REGION_PARAMETERS});"
            )
            .unwrap();
        }
        // Bound each generated function so the optimizer can compile full guests.
        for (id, group) in regions {
            if base {
                offsets.push((id, output.len()));
                region_ids.push(id);
                writeln!(
                    declarations,
                    "{SHARD_LINKAGE}int jolt_region_{id}({REGION_PARAMETERS});"
                )
                .unwrap();
            }
            write_functions(
                &mut output,
                group,
                straddles,
                text,
                Some(ExecutionRegion {
                    id,
                    shift,
                    table,
                    capture,
                    segment: segment.as_ref(),
                    block_targets: block_targets.as_ref(),
                    known_regions: known_regions.as_ref(),
                }),
            )?;
            if !base {
                writeln!(
                    dispatch,
                    "case {}: status=jolt_region_{id}(s,count<budget?budget-count:0,out,ctx,memory);break;",
                    literal(id)
                )
                .unwrap();
            }
        }
        if base && !offsets.is_empty() {
            shards = Some(Shards {
                preamble,
                regions: offsets,
                declarations,
                dispatcher: output.len(),
            });
        }
        if base {
            output.push_str(BASE_MEMORY);
            if segment.is_some() {
                write_segment_ports(&mut output, emitted().map(|(_, instruction)| instruction));
            }
            dispatch::write_base_dispatch(&mut output, &region_ids, shift, segment.is_some());
        } else {
            writeln!(
                output,
                "int jolt_execute(State*s,uint64_t budget,Row*out,void*ctx,Memory memory) {{\n\
                 uint64_t count=0;int status;\n\
                 for(;;) {{\n\
                 switch(s->pc>>{shift}) {{\n\
                 {dispatch}default:s->count=count;return count>=budget?1:2;\n}}\n\
                 count+=s->count;\n\
                 if(status!=5) {{s->count=count;return status;}}\n}}\n}}"
            )
            .unwrap();
        }
    } else {
        write_functions(
            &mut output,
            instructions.iter().enumerate(),
            straddles,
            text,
            None,
        )?;
    }
    Ok(Source {
        text: output,
        shards,
    })
}

#[expect(clippy::unwrap_used, reason = "writing into a String cannot fail")]
fn write_functions<'a>(
    output: &mut String,
    instructions: impl IntoIterator<Item = (usize, &'a Instruction)>,
    straddles: Option<&StraddleRows>,
    text: (u64, u64),
    region: Option<ExecutionRegion<'_>>,
) -> Result<(), TranspileError> {
    let segment = region.and_then(|region| region.segment);
    let expanded = straddles.is_some();
    // Expanded counts can step past a budget or capture point by a body length.
    let reached = if expanded || segment.is_some() {
        ">="
    } else {
        "=="
    };
    let mut nops = Vec::new();
    let mut ordinary = Vec::new();
    let mut labels = HashMap::new();
    let mut registers = 0_u32;
    let profile = Configuration::RV64I.with(Addon::M).source_profile();
    for (index, instruction) in instructions {
        let source = instruction.source_instruction();
        let call = region.is_some_and(|region| region.native_call(instruction));
        let supported = profile.supports_source(source.kind());
        if (!call && !supported && segment.is_none()) || source.row().is_compressed {
            return Err(SourceTraceError::UnsupportedInstruction {
                pc: instruction.address(),
                kind: source.kind(),
            }
            .into());
        }
        let operands = source.row().operands;
        if source.kind() == Kind::ADDI
            && operands.rd == Some(0)
            && operands.rs1 == Some(0)
            && operands.imm == 0
            && segment.is_none_or(|segment| segment.domain(instruction.address()).is_none())
        {
            if let Some((_, end, _)) = nops
                .last_mut()
                .filter(|(_, end, _)| *end == instruction.address())
            {
                *end += INSTRUCTION_BYTES;
            } else {
                nops.push((
                    instruction.address(),
                    instruction.address() + INSTRUCTION_BYTES,
                    index,
                ));
            }
        } else {
            ordinary.push((index, instruction));
            let _ = labels.insert(instruction.address(), index);
            if call
                && region
                    .and_then(|region| region.capture)
                    .and_then(CaptureAbi::base)
                    .is_some()
                && source.row().inline.and_then(MemoryCall::from_key).is_some()
            {
                registers |= 0b111 << 10;
            }
            for register in [operands.rd, operands.rs1, operands.rs2]
                .into_iter()
                .flatten()
            {
                if register < 32 {
                    registers |= 1 << register;
                }
            }
        }
    }
    let mut seg_has_loads = false;
    let mut seg_has_stores = false;
    let mut seg_has_ports = false;
    let mut seg_has_counts = false;
    let mut seg_blocks: Vec<(usize, usize)> = Vec::new();
    let mut seg_block_starts: HashMap<u64, usize> = HashMap::new();
    if let Some(seg) = segment {
        let is_standalone = |inst: &Instruction| -> bool {
            let source = inst.source_instruction();
            let kind = source.kind();
            if matches!(kind, Kind::JoltSuccess | Kind::EBREAK | Kind::ECALL) {
                return true;
            }
            if region.is_some_and(|r| r.native_call(inst)) {
                return source
                    .row()
                    .inline
                    .and_then(BinaryMultiply::from_key)
                    .is_none();
            }
            let load = matches!(
                kind,
                Kind::LB | Kind::LBU | Kind::LH | Kind::LHU | Kind::LW | Kind::LWU | Kind::LD
            );
            let store = matches!(kind, Kind::SB | Kind::SH | Kind::SW | Kind::SD);
            !load
                && !store
                && branch_condition(kind).is_none()
                && instruction_expr(
                    kind,
                    inst.address(),
                    source.row().operands.imm as u64,
                    "UINT64_C(0)",
                )
                .is_none()
                && kind != Kind::FENCE
        };
        let ends_block = |inst: &Instruction| -> bool {
            let kind = inst.source_instruction().kind();
            branch_condition(kind).is_some() || matches!(kind, Kind::JAL | Kind::JALR)
        };
        for &(_, instruction) in &ordinary {
            let source = instruction.source_instruction();
            let kind = source.kind();
            if seg.domain(instruction.address()).is_some() {
                seg_has_counts = true;
            }
            if region.is_some_and(|r| r.native_call(instruction)) {
                if source.row().inline.and_then(PortCall::from_key).is_some() {
                    seg_has_ports = true;
                }
            } else if matches!(
                kind,
                Kind::LB | Kind::LBU | Kind::LH | Kind::LHU | Kind::LW | Kind::LWU | Kind::LD
            ) {
                seg_has_loads = true;
            } else if matches!(kind, Kind::SB | Kind::SH | Kind::SW | Kind::SD) {
                seg_has_stores = true;
            }
        }
        let targets = region.and_then(|r| r.block_targets);
        let mut pos = 0;
        while pos < ordinary.len() {
            let start = pos;
            let (start_idx, start_inst) = ordinary[start];
            let _ = seg_block_starts.insert(start_inst.address(), start_idx);
            if is_standalone(start_inst) || ends_block(start_inst) {
                pos += 1;
            } else {
                pos += 1;
                while pos < ordinary.len() && pos - start < SEGMENT_MAX_BB_LEN {
                    let prev_pc = ordinary[pos - 1].1.address();
                    let (_, next_inst) = ordinary[pos];
                    let next_pc = next_inst.address();
                    if next_pc != prev_pc.wrapping_add(INSTRUCTION_BYTES)
                        || is_standalone(next_inst)
                        || targets.is_some_and(|t| t.contains(&next_pc))
                    {
                        break;
                    }
                    pos += 1;
                    if ends_block(next_inst) {
                        break;
                    }
                }
            }
            seg_blocks.push((start, pos));
        }
    }
    let has_multi_block = seg_blocks.iter().any(|&(start, end)| end - start > 1);
    let seg_has_mem = seg_has_loads || seg_has_stores || seg_has_ports;
    let seg_has_undo = seg_has_stores || seg_has_ports;
    let seg_has_segment = seg_has_mem || seg_has_counts;
    let halts: Vec<_> = ordinary
        .iter()
        .filter(|(_, instruction)| {
            matches!(
                instruction.source_instruction().kind(),
                Kind::JoltSuccess | Kind::EBREAK
            )
        })
        .collect();
    for mode in 0..if region.is_some() { 1 } else { 3 } {
        let record = mode == 1;
        let trace_log = mode == 2;
        let capture = region.and_then(|region| region.capture);
        let base = capture.and_then(CaptureAbi::base);
        let scalar_registers = trace_log || (base.is_some() && segment.is_none());
        let locals = || (0..32).filter(|&r| trace_log || (r != 0 && registers & (1 << r) != 0));
        let name = region.map_or_else(
            || ["jolt_execute", "jolt_emit", "jolt_trace_log"][mode].to_owned(),
            |region| format!("jolt_region_{}", region.id),
        );
        let register = |r| {
            if r == 0 && base.is_some() {
                "UINT64_C(0)".to_owned()
            } else if segment.is_some() {
                format!("s->x[{r}]")
            } else if scalar_registers {
                format!("r{r}")
            } else {
                format!("x[{r}]")
            }
        };
        let extra = if trace_log {
            ",FastRam*f,uint8_t*log,uint8_t*boundaries,uint64_t C"
        } else {
            ""
        };
        let linkage = if base.is_some() {
            SHARD_LINKAGE
        } else if region.is_some() {
            "static __attribute__((noinline)) "
        } else {
            ""
        };
        if segment.is_some() && region.is_some() && has_multi_block {
            writeln!(
                output,
                "SEGMENT_STEP_FN int {name}_step({REGION_PARAMETERS});"
            )
            .unwrap();
        }
        writeln!(output, "{linkage}int {name}({REGION_PARAMETERS}{extra}) {{").unwrap();
        if scalar_registers {
            for r in locals() {
                writeln!(output, "uint64_t r{r}=s->x[{r}];").unwrap();
            }
        }
        if trace_log {
            output.push_str("uint64_t *ram=f->ram; uint64_t memcount=0,boundcount=0,next_capture=0,ram0=f->ram0,ea=0,word=0,shift=0,fast_end=f->fast_end,canary_start=f->canary_start,canary_end=f->canary_end,lowest=f->lowest,log_base=f->log_base,min_address=f->min_address,max_address=f->max_address;\n");
            write!(
                output,
                "#define CAPTURE() do {{ uint8_t *p=boundaries+{}*boundcount++; ",
                if expanded { 280 } else { 272 }
            )
            .unwrap();
            for r in 1..32 {
                write!(output, "le64(p+{},r{r});", (r - 1) * 8).unwrap();
            }
            output.push_str("le64(p+248,ip);le64(p+256,ram0);le64(p+264,log_base+memcount);");
            if expanded {
                output.push_str("le64(p+272,f->row_base+count);");
            }
            output.push_str(" } while(0)\n");
        }
        output.push_str("#define RETURN(code) do { status=(code); goto finish; } while(0)\n");
        // The expanded trace log tests one threshold, `stop`, the nearer of
        // the budget and the next capture point, and sorts them out at `tick`.
        // So does the RV64I trace log, whose count steps by one and meets
        // `stop` exactly.
        let expanded_log = expanded && trace_log;
        if segment.is_some() {
            // Neither row nor window transport is used by this translation.
        } else if base.is_some() {
            output.push_str(
                "#define TRACE_INDEX(index) do { *indices++=(index); ++count; } while(0)\n",
            );
        } else if trace_log {
            writeln!(
                output,
                "#define TICK() do {{ if(__builtin_expect(count{reached}stop,0))goto tick; }} while(0)"
            )
            .unwrap();
        } else {
            writeln!(
                output,
                "#define TICK() do {{ if(count{reached}budget)RETURN(1); }} while(0)"
            )
            .unwrap();
        }
        if !scalar_registers && segment.is_none() {
            output.push_str("uint64_t *x=s->x;\n");
        }
        if segment.is_some() {
            output.push_str("BaseLog *const base=(BaseLog*)(void*)out; uint64_t rem=budget;\n");
            if seg_has_segment {
                output.push_str("SegmentLog *const segment=base->segment;\n");
            }
            if seg_has_mem {
                output.push_str(
                    "NodeLog *const node=&base->common;\
                     BaseMemory base_mem={base,ctx,memory};\
                     uint64_t *ram=node->ram;\
                     uint64_t *tape=segment->tape;\n",
                );
            }
            if seg_has_undo {
                output.push_str("Undo *undo=segment->undo;\n");
            }
            output.push_str("int status=0; uint64_t ip=s->pc,a=0,b=0,next=0;");
            if seg_has_loads || seg_has_stores {
                output.push_str(" Mem m;");
            }
            output.push_str(" goto dispatch;\n");
        } else {
            if base.is_some() {
                output.push_str("BaseLog*base=(BaseLog*)(void*)out;BaseMemory base_mem={base,ctx,memory};uint32_t*indices=base->next_index;\n");
            } else if capture.is_some() {
                output.push_str("NodeLog*node=(NodeLog*)(void*)out;");
            }
            if capture.is_some() && base.is_none() {
                output.push_str("uint64_t*words=node->next,*ram=node->ram,ea=0,word=0,shift=0,min_address=node->min_address,max_address=node->max_address;\n");
            }
            output.push_str("int status=0; uint64_t ");
            if trace_log {
                output.push_str("stop=0,");
            }
            output.push_str("count=0,ip=s->pc,a=0,b=0,d=0,next=0,pc=0; Mem m; goto dispatch;\n");
        }
        // A halt ends the run before the budget does, so a run that stops just
        // before a halt never leaves an empty window.
        output.push_str("dispatch: ");
        if let Some(region) = region {
            if segment.is_some() {
                write!(
                    output,
                    "if((ip>>{})!={}){{goto tail_dispatch;}}",
                    region.shift,
                    literal(region.id)
                )
                .unwrap();
            } else {
                write!(
                    output,
                    "if((ip>>{})!={})RETURN(5);",
                    region.shift,
                    literal(region.id)
                )
                .unwrap();
            }
        }
        if segment.is_some() {
            write!(
                output,
                "if(rem==0 && !(ip&{TEXT_ALIGN_MASK})){{switch(ip){{"
            )
            .unwrap();
        } else {
            write!(output, "if(count{reached}budget){{switch(ip){{").unwrap();
        }
        for (index, instruction) in &halts {
            write!(
                output,
                "case {}: goto i{index};",
                literal(instruction.address())
            )
            .unwrap();
        }
        output.push_str("default: RETURN(1);}}");

        output.push_str(" switch(ip) {\n");
        if segment.is_some() {
            for &(start, end) in &seg_blocks {
                let (start_idx, start_inst) = ordinary[start];
                writeln!(
                    output,
                    "case {}: goto i{start_idx};",
                    literal(start_inst.address())
                )
                .unwrap();
                for &(_, mid_inst) in &ordinary[start + 1..end] {
                    writeln!(
                        output,
                        "case {}: goto tail_step;",
                        literal(mid_inst.address()),
                    )
                    .unwrap();
                }
            }
        } else {
            for (index, instruction) in &ordinary {
                writeln!(
                    output,
                    "case {}: goto i{index};",
                    literal(instruction.address())
                )
                .unwrap();
            }
        }
        output.push_str("default: break; }\n");
        for &(start, end, first) in &nops {
            writeln!(
                output,
                "if(ip>={} && ip<{} && !(ip&{TEXT_ALIGN_MASK})) {{",
                literal(start),
                literal(end)
            )
            .unwrap();
            if base.is_none() {
                output.push_str("TICK(); pc=ip;\n");
            }
            if record {
                writeln!(output,"out[count]=(Row){{.pc=pc,.next_pc=pc+{INSTRUCTION_BYTES},.index=(uint32_t)({first}+(pc-{})/{INSTRUCTION_BYTES}),.tags=5}};",literal(start)).unwrap();
            }
            if segment.is_some() {
                writeln!(
                    output,
                    "uint64_t rows=({}-ip)/{INSTRUCTION_BYTES};rows=rows<rem?rows:rem;rem-=rows;ip+={INSTRUCTION_BYTES}*rows;goto dispatch;}}",
                    literal(end)
                )
                .unwrap();
            } else if let Some(bytecode) = base {
                writeln!(
                    output,
                    "uint32_t index=(uint32_t)((ip-{})/{TEXT_SLOT_BYTES});uint64_t rows=({}-ip)/{INSTRUCTION_BYTES};\
                     rows=rows<budget-count?rows:budget-count;count+=rows;\
                     uint64_t end=ip+{INSTRUCTION_BYTES}*rows;for(;ip<end;ip+={INSTRUCTION_BYTES})*indices++=index++;goto dispatch;}}",
                    literal(bytecode.pc_base()),
                    literal(end),
                )
                .unwrap();
            } else {
                writeln!(output, "ip+={INSTRUCTION_BYTES};count++;goto dispatch;}}").unwrap();
            }
        }
        output.push_str("RETURN(2);\n");
        let mut tail_targets = BTreeSet::<u64>::new();
        if let Some(segment) = segment {
            let mut seg_edge = |dest: u64| -> String {
                if let Some(next_idx) = seg_block_starts.get(&dest) {
                    format!("goto i{next_idx};")
                } else if let Some(region) = region.filter(|r| (dest >> r.shift) != r.id) {
                    let dest_id = dest >> region.shift;
                    if region
                        .known_regions
                        .is_some_and(|known| known.contains(&dest_id))
                    {
                        let _ = tail_targets.insert(dest_id);
                        format!("ip={};goto tail_r{dest_id};", literal(dest))
                    } else {
                        format!("ip={};goto tail_dispatch;", literal(dest))
                    }
                } else {
                    format!("ip={};goto dispatch;", literal(dest))
                }
            };
            for &(start, end) in &seg_blocks {
                let block_len = end - start;
                let (start_idx, start_inst) = ordinary[start];
                let start_pc_lit = literal(start_inst.address());
                if block_len == 1
                    && matches!(
                        start_inst.source_instruction().kind(),
                        Kind::JoltSuccess | Kind::EBREAK
                    )
                {
                    writeln!(output, "i{start_idx}: ip={start_pc_lit}; RETURN(0);").unwrap();
                    continue;
                }
                if block_len == 1 {
                    writeln!(
                        output,
                        "i{start_idx}: if(__builtin_expect(rem==0,0)){{ip={start_pc_lit};RETURN(1);}}"
                    )
                    .unwrap();
                } else {
                    writeln!(
                        output,
                        "i{start_idx}: if(__builtin_expect(rem<{block_len},0)){{ip={start_pc_lit};if(!rem)RETURN(1);goto tail_step;}}",
                    )
                    .unwrap();
                }
                for (j, &(index, instruction)) in ordinary[start..end].iter().enumerate() {
                    let is_last = j + 1 == block_len;
                    let source = instruction.source_instruction();
                    let kind = source.kind();
                    let o = source.row().operands;
                    let pc = instruction.address();
                    let pc_lit = literal(pc);
                    let imm = literal(o.imm as u64);
                    let fallthrough = pc.wrapping_add(INSTRUCTION_BYTES);
                    let fallthrough_lit = literal(fallthrough);
                    let target = pc.wrapping_add(o.imm as u64);
                    if region.is_some_and(|region| region.native_call(instruction)) {
                        if let Some(binary) = source.row().inline.and_then(BinaryMultiply::from_key)
                        {
                            segment.binary(output, binary, pc, o)?;
                            if is_last {
                                writeln!(output, "rem-={block_len};{}", seg_edge(fallthrough))
                                    .unwrap();
                            }
                        } else if let Some(call) = source.row().inline.and_then(PortCall::from_key)
                        {
                            let call_field = match call {
                                PortCall::Keccak(flavour) => {
                                    format!("keccak[{}]", flavour as usize)
                                }
                                PortCall::Bigint(_) => "bigint".to_owned(),
                            };
                            writeln!(
                                output,
                                "{{const uint64_t bases[3]={{s->x[10],s->x[11],s->x[12]}};\
                                 segment->tape=tape;segment->undo=undo;\
                                 const int port_rc=jolt_segment_port(&base_mem,{pc_lit},base->source_row-rem,bases,{});\
                                 ram=node->ram;tape=segment->tape;undo=segment->undo;\
                                 if(__builtin_expect(port_rc!=0,0)){{ip={pc_lit};RETURN(4);}}\
                                 ++segment->calls->{call_field};}}",
                                call.advice_code(),
                            )
                            .unwrap();
                            segment.count(output, pc);
                            writeln!(output, "rem-={block_len};{}", seg_edge(fallthrough)).unwrap();
                        } else {
                            writeln!(output, "ip={pc_lit};RETURN(3);").unwrap();
                        }
                        continue;
                    }
                    if kind == Kind::ECALL {
                        writeln!(output, "ip={pc_lit};RETURN(3);").unwrap();
                        continue;
                    }
                    let load = matches!(
                        kind,
                        Kind::LB
                            | Kind::LBU
                            | Kind::LH
                            | Kind::LHU
                            | Kind::LW
                            | Kind::LWU
                            | Kind::LD
                    );
                    let store = matches!(kind, Kind::SB | Kind::SH | Kind::SW | Kind::SD);
                    let condition = branch_condition(kind);
                    let expr = instruction_expr(kind, pc, o.imm as u64, &imm);
                    if expr.is_none()
                        && !load
                        && !store
                        && condition.is_none()
                        && kind != Kind::FENCE
                    {
                        writeln!(output, "ip={pc_lit};RETURN(3);").unwrap();
                        continue;
                    }
                    if let Some(rs1) = o.rs1 {
                        writeln!(output, "a={};", register(rs1)).unwrap();
                    }
                    if let Some(rs2) = o.rs2 {
                        writeln!(output, "b={};", register(rs2)).unwrap();
                    }
                    let repeats = instruction
                        .try_jolt_instruction_row()
                        .is_ok_and(|row| row.self_jump_repeats());
                    if load {
                        let size = width(kind);
                        let signed = u8::from(matches!(kind, Kind::LB | Kind::LH | Kind::LW));
                        let site = index as u64
                            | (u64::from(size.trailing_zeros()) << 32)
                            | (u64::from(signed) << 34);
                        writeln!(
                            output,
                            "SEGMENT_LOAD({size},{signed},{},a,{imm},{pc_lit},{},{j});",
                            literal(site),
                            literal(segment.access_metadata(pc, kind, o.rd.unwrap_or(0))),
                        )
                        .unwrap();
                        if let Some(rd) = o.rd.filter(|&rd| rd != 0) {
                            writeln!(output, "{}=m.loaded;", register(rd)).unwrap();
                        }
                        if is_last {
                            writeln!(output, "rem-={block_len};{}", seg_edge(fallthrough)).unwrap();
                        }
                    } else if store {
                        let size = width(kind);
                        let site =
                            index as u64 | (u64::from(size.trailing_zeros()) << 32) | (1_u64 << 35);
                        writeln!(
                            output,
                            "SEGMENT_STORE({size},{},a,b,{imm},{pc_lit},{},{j});",
                            literal(site),
                            literal(segment.access_metadata(pc, kind, 0)),
                        )
                        .unwrap();
                        if is_last {
                            writeln!(output, "rem-={block_len};{}", seg_edge(fallthrough)).unwrap();
                        }
                    } else if let Some(condition) = condition {
                        if repeats && target == pc {
                            if j > 0 {
                                writeln!(
                                    output,
                                    "if({condition}){{rem-={j};ip={pc_lit};RETURN(6);}}"
                                )
                                .unwrap();
                            } else {
                                writeln!(output, "if({condition}){{ip={pc_lit};RETURN(6);}}")
                                    .unwrap();
                            }
                            segment.count(output, pc);
                            writeln!(output, "rem-={block_len};{}", seg_edge(fallthrough)).unwrap();
                        } else {
                            segment.count(output, pc);
                            let taken = seg_edge(target);
                            let fall = seg_edge(fallthrough);
                            writeln!(output, "rem-={block_len};if({condition}){{{taken}}}{fall}")
                                .unwrap();
                        }
                    } else if kind == Kind::JAL {
                        if repeats && target == pc {
                            if j > 0 {
                                writeln!(output, "rem-={j};ip={pc_lit};RETURN(6);").unwrap();
                            } else {
                                writeln!(output, "ip={pc_lit};RETURN(6);").unwrap();
                            }
                        } else {
                            if let Some(rd) = o.rd.filter(|&rd| rd != 0) {
                                writeln!(output, "{}={fallthrough_lit};", register(rd)).unwrap();
                            }
                            segment.count(output, pc);
                            writeln!(output, "rem-={block_len};{}", seg_edge(target)).unwrap();
                        }
                    } else if kind == Kind::JALR {
                        writeln!(output, "next=(a+{imm})&~UINT64_C(1);").unwrap();
                        if repeats {
                            if j > 0 {
                                writeln!(
                                    output,
                                    "if(next=={pc_lit}){{rem-={j};ip={pc_lit};RETURN(6);}}"
                                )
                                .unwrap();
                            } else {
                                writeln!(output, "if(next=={pc_lit}){{ip={pc_lit};RETURN(6);}}")
                                    .unwrap();
                            }
                        }
                        if let Some(rd) = o.rd.filter(|&rd| rd != 0) {
                            writeln!(output, "{}={fallthrough_lit};", register(rd)).unwrap();
                        }
                        segment.count(output, pc);
                        writeln!(output, "rem-={block_len};ip=next;goto dispatch;").unwrap();
                    } else {
                        if let Some(expr) = expr {
                            if let Some(rd) = o.rd.filter(|&rd| rd != 0) {
                                writeln!(output, "{}=(uint64_t)({expr});", register(rd)).unwrap();
                            }
                        }
                        segment.count(output, pc);
                        if is_last {
                            writeln!(output, "rem-={block_len};{}", seg_edge(fallthrough)).unwrap();
                        }
                    }
                }
            }
        } else {
            for &(index, instruction) in &ordinary {
                let source = instruction.source_instruction();
                let kind = source.kind();
                let o = source.row().operands;
                let pc = instruction.address();
                let pc_lit = literal(pc);
                let imm = literal(o.imm as u64);
                if matches!(kind, Kind::JoltSuccess | Kind::EBREAK) {
                    writeln!(output, "i{index}: ip={pc_lit}; RETURN(0);").unwrap();
                    continue;
                }
                let tick = if base.is_some() {
                    "if(__builtin_expect(count==budget,0))RETURN(1);"
                } else {
                    "TICK();"
                };
                writeln!(output, "i{index}: {tick} pc={pc_lit}; ip=pc;").unwrap();
                if region.is_some_and(|region| region.native_call(instruction)) {
                    if base.is_some_and(|plan| plan.is_fixture())
                        && source.row().inline.and_then(MemoryCall::from_key).is_some()
                    {
                        writeln!(
                            output,
                            "\n\
                         if(base->capture){{\n\
                         if(budget-count<1)RETURN(4);\n\
                         CallSite call={{pc,base->source_row+count,{{r10,r11,r12}},indices}};\n\
                         if(base->capture->call(ctx,base->capture,base,&call))RETURN(4);\n\
                         indices=call.indices;\n\
                         count+=1;ip=pc+{INSTRUCTION_BYTES};goto dispatch;}}\n"
                        )
                        .unwrap();
                    }
                    output.push_str("RETURN(4);\n");
                    continue;
                }
                if kind == Kind::ECALL {
                    output.push_str("RETURN(3);\n");
                    continue;
                }
                writeln!(
                    output,
                    "a={};b={};d={};next=pc+{INSTRUCTION_BYTES};",
                    o.rs1.map_or("0".into(), register),
                    o.rs2.map_or("0".into(), register),
                    o.rd.map_or("0".into(), register)
                )
                .unwrap();
                let load = matches!(
                    kind,
                    Kind::LB | Kind::LBU | Kind::LH | Kind::LHU | Kind::LW | Kind::LWU | Kind::LD
                );
                let store = matches!(kind, Kind::SB | Kind::SH | Kind::SW | Kind::SD);
                let condition = branch_condition(kind);
                let expr = instruction_expr(kind, pc, o.imm as u64, &imm);
                if expr.is_none() && !load && !store && condition.is_none() && kind != Kind::FENCE {
                    return Err(SourceTraceError::UnsupportedInstruction { pc, kind }.into());
                }
                if load || store {
                    if let (true, Some(straddles)) = (trace_log, straddles) {
                        expanded_access(
                            output,
                            straddles,
                            index,
                            kind,
                            store,
                            if store { 0 } else { o.rd.unwrap_or(0) },
                            &imm,
                            text,
                        );
                    } else if trace_log {
                        let miss =
                            format!("{{m=(Mem){{0}};if(memory(ctx,{index},a,b,&m))RETURN(4);}}");
                        word_access(output, kind, store, &imm, text, &miss);
                    } else if base.is_some() {
                        let size = width(kind);
                        let signed = matches!(kind, Kind::LB | Kind::LH | Kind::LW);
                        let site = index as u64
                            | (u64::from(size.trailing_zeros()) << 32)
                            | (u64::from(signed) << 34)
                            | (u64::from(store) << 35);
                        writeln!(
                        output,
                        "if(BASE_ACCESS(&base_mem,{},a,b,{imm},count,{},&m.loaded))RETURN(BASE_ACCESS_ERROR);",
                        literal(site),
                        literal(pc.wrapping_add(INSTRUCTION_BYTES)),
                    )
                    .unwrap();
                    } else if capture.is_some() {
                        node_access(output, index, kind, store, &imm);
                    } else {
                        writeln!(
                            output,
                            "m=(Mem){{0}};if(memory(ctx,{index},a,b,&m))RETURN(4);"
                        )
                        .unwrap();
                    }
                }
                if let Some(rd) = o.rd.filter(|&rd| rd != 0) {
                    if load {
                        writeln!(output, "{}=m.loaded;", register(rd)).unwrap();
                    }
                    if let Some(expr) = expr {
                        writeln!(output, "{}=(uint64_t)({expr});", register(rd)).unwrap();
                    }
                }
                if let Some(condition) = condition {
                    writeln!(output, "if({condition})next=pc+{imm};").unwrap();
                }
                if kind == Kind::JAL {
                    writeln!(output, "next=pc+{imm};").unwrap();
                }
                if kind == Kind::JALR {
                    writeln!(output, "next=(a+{imm})&~UINT64_C(1);").unwrap();
                }
                if base.is_none() {
                    writeln!(output, "{}=0;", register(0)).unwrap();
                }
                if record {
                    let tags = u8::from(o.rs1.is_some())
                        | (u8::from(o.rs2.is_some()) << 1)
                        | (u8::from(o.rd.is_some()) << 2)
                        | if load {
                            8
                        } else if store {
                            16
                        } else {
                            0
                        };
                    let mem = if load || store {
                        ".address=m.address,.pre=m.pre,.post=m.post,"
                    } else {
                        ""
                    };
                    writeln!(output,"out[count]=(Row){{.pc=pc,.next_pc=next,.a=a,.b=b,.old=d,.result={},{} .index={index},.rs1={},.rs2={},.rd={},.tags={tags}}};",o.rd.map_or("0".into(),register),mem,o.rs1.unwrap_or(0),o.rs2.unwrap_or(0),o.rd.unwrap_or(0)).unwrap();
                }
                if let Some(CaptureAbi::Node(bytecode)) = capture {
                    if let Some(opcode) = bytecode
                        .index_of_pc(pc)
                        .and_then(|index| bytecode.rows().get(index))
                        .and_then(|row| row.mode)
                        .and_then(MOpcode::from_mode)
                    {
                        writeln!(output, "node->m_counts[{}]++;", opcode as usize).unwrap();
                    }
                }
                if capture.is_some() && base.is_none() && (load || store) {
                    output.push_str("if(words)*words++=m.pre;\n");
                }
                if let Some(bytecode) = base {
                    let index = bytecode
                        .index_of_pc(pc)
                        .and_then(|index| u32::try_from(index).ok())
                        .unwrap_or(u32::MAX);
                    writeln!(output, "TRACE_INDEX({index}U);").unwrap();
                }
                if base.is_none() {
                    output.push_str("count++;");
                }
                output.push_str("ip=next;\n");
                if instruction
                    .try_jolt_instruction_row()
                    .is_ok_and(|row| row.self_jump_repeats())
                {
                    output.push_str("if(next==pc)RETURN(6);\n");
                }
                // Direct successors become native edges. Dynamic JALR targets use
                // the one checked dispatch, preserving missing-word fetch errors.
                let target = pc.wrapping_add(o.imm as u64);
                let edge = |target| {
                    labels.get(&target).map_or_else(
                        || "goto dispatch;".to_owned(),
                        |index| format!("goto i{index};"),
                    )
                };
                if kind == Kind::JALR {
                    output.push_str("goto dispatch;\n");
                } else if kind == Kind::JAL {
                    writeln!(output, "{}", edge(target)).unwrap();
                } else if let Some(condition) = condition {
                    writeln!(
                        output,
                        "if({condition}){{{}}}{}",
                        edge(target),
                        edge(pc.wrapping_add(INSTRUCTION_BYTES))
                    )
                    .unwrap();
                } else {
                    writeln!(output, "{}", edge(pc.wrapping_add(INSTRUCTION_BYTES))).unwrap();
                }
            }
        }
        if expanded_log {
            // Lane k starts at the first instruction at or past the global row
            // k*C; row_base is the window's first row, at or past such a point.
            output.push_str(
                "tick: if(count>=budget)RETURN(1);\ncapture: CAPTURE();next_capture=boundcount*C-f->row_base%C;stop=next_capture<budget?next_capture:budget;goto dispatch;\n",
            );
        } else if trace_log {
            output.push_str(
                "tick: if(count==budget)RETURN(1);\ncapture: CAPTURE();next_capture+=C;stop=next_capture<budget?next_capture:budget;goto dispatch;\n",
            );
        }
        output.push_str("finish: ");
        if expanded_log {
            straddle_completion(output);
        }
        if scalar_registers {
            for r in locals() {
                write!(output, "s->x[{r}]=r{r};").unwrap();
            }
        }
        if trace_log {
            output.push_str(
                "CAPTURE();f->ram0=ram0;f->min_address=min_address;f->max_address=max_address;",
            );
            if expanded {
                output.push_str("f->captures=boundcount;");
            }
        }
        if capture.is_some() && base.is_none() {
            output.push_str("node->next=words;node->ram=ram;node->min_address=min_address;node->max_address=max_address;");
        }
        if segment.is_some() {
            let flush = match (seg_has_mem, seg_has_undo) {
                (true, true) => "segment->tape=tape;segment->undo=undo;",
                (true, false) => "segment->tape=tape;",
                (false, true) => "segment->undo=undo;",
                (false, false) => "",
            };
            writeln!(output, "{flush}s->count=rem;s->pc=ip;return status;").unwrap();
            if has_multi_block {
                writeln!(
                    output,
                    "tail_step: {flush}s->pc=ip;\n\
                     #if JOLT_MUSTTAIL\n\
                     JOLT_TAIL_CALL({name}_step,s,rem,out,ctx,memory);\n\
                     #else\n\
                     return {name}_step(s,rem,out,ctx,memory);\n\
                     #endif"
                )
                .unwrap();
            }
            writeln!(
                output,
                "tail_dispatch: {flush}s->pc=ip;\n\
                 #if JOLT_MUSTTAIL\n\
                 JOLT_TAIL_CALL(jolt_segment_dispatch,s,rem,out,ctx,memory);\n\
                 #else\n\
                 s->count=rem;return 5;\n\
                 #endif"
            )
            .unwrap();
            for dest_id in tail_targets {
                writeln!(
                    output,
                    "tail_r{dest_id}: {flush}s->pc=ip;\n\
                     #if JOLT_MUSTTAIL\n\
                     JOLT_TAIL_CALL(jolt_region_{dest_id},s,rem,out,ctx,memory);\n\
                     #else\n\
                     s->count=rem;return 5;\n\
                     #endif"
                )
                .unwrap();
            }
        } else {
            if base.is_some() {
                output.push_str("base->source_row+=count;base->next_index=indices;");
            }
            output.push_str("s->count=count;s->pc=ip;return status;\n");
        }
        output.push_str("}\n#undef RETURN\n#undef TICK\n");
        if base.is_some() {
            output.push_str("#undef TRACE_INDEX\n");
        }
        if trace_log {
            output.push_str("#undef CAPTURE\n");
        }
        if let (Some(seg), Some(region)) = (segment, region) {
            if has_multi_block {
                write_segment_step(output, &name, region, seg, &ordinary, &seg_blocks)?;
            }
        }
    }
    Ok(())
}

#[expect(clippy::unwrap_used, reason = "writing into a String cannot fail")]
fn write_segment_step(
    output: &mut String,
    name: &str,
    region: ExecutionRegion<'_>,
    segment: &SegmentCodegen,
    ordinary: &[(usize, &Instruction)],
    seg_blocks: &[(usize, usize)],
) -> Result<(), TranspileError> {
    let mut step_has_mem = false;
    let mut step_has_counts = false;
    for &(start, end) in seg_blocks {
        if end - start <= 1 {
            continue;
        }
        for &(_, instruction) in &ordinary[start..end] {
            let kind = instruction.source_instruction().kind();
            let mem = matches!(
                kind,
                Kind::LB
                    | Kind::LBU
                    | Kind::LH
                    | Kind::LHU
                    | Kind::LW
                    | Kind::LWU
                    | Kind::LD
                    | Kind::SB
                    | Kind::SH
                    | Kind::SW
                    | Kind::SD
            );
            if mem {
                step_has_mem = true;
            } else if segment.domain(instruction.address()).is_some() {
                step_has_counts = true;
            }
        }
    }
    let register = |r: u8| {
        if r == 0 {
            "UINT64_C(0)".to_owned()
        } else {
            format!("s->x[{r}]")
        }
    };
    writeln!(
        output,
        "SEGMENT_STEP_FN int {name}_step({REGION_PARAMETERS}) {{"
    )
    .unwrap();
    output.push_str("#define RETURN(code) do { status=(code); goto finish; } while(0)\n");
    output.push_str("uint64_t rem=budget;\n");
    if step_has_mem || step_has_counts {
        output.push_str("BaseLog *const base=(BaseLog*)(void*)out;\n");
    }
    if step_has_counts {
        output.push_str("SegmentLog *const segment=base->segment;\n");
    }
    if step_has_mem {
        output.push_str("BaseMemory base_mem={base,ctx,memory}; uint64_t loaded=0;\n");
    }
    output.push_str("int status=0; uint64_t ip=s->pc,a=0,b=0,next=0;\nswitch(ip) {\n");
    for &(start, end) in seg_blocks {
        if end - start <= 1 {
            continue;
        }
        for &(index, instruction) in &ordinary[start..end] {
            writeln!(
                output,
                "case {}: goto s{index};",
                literal(instruction.address())
            )
            .unwrap();
        }
    }
    output.push_str("default: RETURN(2);\n}\n");
    for &(start, end) in seg_blocks {
        let block_len = end - start;
        if block_len <= 1 {
            continue;
        }
        for (j, &(index, instruction)) in ordinary[start..end].iter().enumerate() {
            let is_last = j + 1 == block_len;
            let source = instruction.source_instruction();
            let kind = source.kind();
            let o = source.row().operands;
            let pc = instruction.address();
            let pc_lit = literal(pc);
            let imm = literal(o.imm as u64);
            let fallthrough = pc.wrapping_add(INSTRUCTION_BYTES);
            let fallthrough_lit = literal(fallthrough);
            let target = pc.wrapping_add(o.imm as u64);
            let target_lit = literal(target);
            if j > 0 {
                writeln!(output, "s{index}: if(rem==0){{ip={pc_lit};RETURN(1);}}").unwrap();
            } else {
                writeln!(output, "s{index}:").unwrap();
            }
            if region.native_call(instruction) {
                if let Some(binary) = source.row().inline.and_then(BinaryMultiply::from_key) {
                    segment.binary(output, binary, pc, o)?;
                    if is_last {
                        writeln!(output, "--rem;ip={fallthrough_lit};goto resume_dispatch;")
                            .unwrap();
                    } else {
                        output.push_str("--rem;\n");
                    }
                } else {
                    writeln!(output, "ip={pc_lit};RETURN(3);").unwrap();
                }
                continue;
            }
            let load = matches!(
                kind,
                Kind::LB | Kind::LBU | Kind::LH | Kind::LHU | Kind::LW | Kind::LWU | Kind::LD
            );
            let store = matches!(kind, Kind::SB | Kind::SH | Kind::SW | Kind::SD);
            let condition = branch_condition(kind);
            let expr = instruction_expr(kind, pc, o.imm as u64, &imm);
            if expr.is_none() && !load && !store && condition.is_none() && kind != Kind::FENCE {
                writeln!(output, "ip={pc_lit};RETURN(3);").unwrap();
                continue;
            }
            if let Some(rs1) = o.rs1 {
                writeln!(output, "a={};", register(rs1)).unwrap();
            }
            if let Some(rs2) = o.rs2 {
                writeln!(output, "b={};", register(rs2)).unwrap();
            }
            let repeats = instruction
                .try_jolt_instruction_row()
                .is_ok_and(|row| row.self_jump_repeats());
            if load {
                let size = width(kind);
                let signed = u8::from(matches!(kind, Kind::LB | Kind::LH | Kind::LW));
                let site = index as u64
                    | (u64::from(size.trailing_zeros()) << 32)
                    | (u64::from(signed) << 34);
                writeln!(
                    output,
                    "if(__builtin_expect(jolt_base_access(&base_mem,{},a,UINT64_C(0),{imm},base->source_row-rem,{},&loaded)!=0,0)){{ip={pc_lit};RETURN(BASE_ACCESS_ERROR);}}",
                    literal(site),
                    literal(segment.access_metadata(pc, kind, o.rd.unwrap_or(0))),
                )
                .unwrap();
                if let Some(rd) = o.rd.filter(|&rd| rd != 0) {
                    writeln!(output, "{}=loaded;", register(rd)).unwrap();
                }
                if is_last {
                    writeln!(output, "--rem;ip={fallthrough_lit};goto resume_dispatch;").unwrap();
                } else {
                    output.push_str("--rem;\n");
                }
            } else if store {
                let size = width(kind);
                let site = index as u64 | (u64::from(size.trailing_zeros()) << 32) | (1_u64 << 35);
                writeln!(
                    output,
                    "if(__builtin_expect(jolt_base_access(&base_mem,{},a,b,{imm},base->source_row-rem,{},&loaded)!=0,0)){{ip={pc_lit};RETURN(BASE_ACCESS_ERROR);}}",
                    literal(site),
                    literal(segment.access_metadata(pc, kind, 0)),
                )
                .unwrap();
                if is_last {
                    writeln!(output, "--rem;ip={fallthrough_lit};goto resume_dispatch;").unwrap();
                } else {
                    output.push_str("--rem;\n");
                }
            } else if let Some(condition) = condition {
                if repeats && target == pc {
                    writeln!(output, "if({condition}){{ip={pc_lit};RETURN(6);}}").unwrap();
                    segment.count(output, pc);
                    writeln!(output, "--rem;ip={fallthrough_lit};goto resume_dispatch;").unwrap();
                } else {
                    segment.count(output, pc);
                    writeln!(
                        output,
                        "--rem;ip=({condition})?{target_lit}:{fallthrough_lit};goto resume_dispatch;"
                    )
                    .unwrap();
                }
            } else if kind == Kind::JAL {
                if repeats && target == pc {
                    writeln!(output, "ip={pc_lit};RETURN(6);").unwrap();
                } else {
                    if let Some(rd) = o.rd.filter(|&rd| rd != 0) {
                        writeln!(output, "{}={fallthrough_lit};", register(rd)).unwrap();
                    }
                    segment.count(output, pc);
                    writeln!(output, "--rem;ip={target_lit};goto resume_dispatch;").unwrap();
                }
            } else if kind == Kind::JALR {
                writeln!(output, "next=(a+{imm})&~UINT64_C(1);").unwrap();
                if repeats {
                    writeln!(output, "if(next=={pc_lit}){{ip={pc_lit};RETURN(6);}}").unwrap();
                }
                if let Some(rd) = o.rd.filter(|&rd| rd != 0) {
                    writeln!(output, "{}={fallthrough_lit};", register(rd)).unwrap();
                }
                segment.count(output, pc);
                output.push_str("--rem;ip=next;goto resume_dispatch;\n");
            } else {
                if let Some(expr) = expr {
                    if let Some(rd) = o.rd.filter(|&rd| rd != 0) {
                        writeln!(output, "{}=(uint64_t)({expr});", register(rd)).unwrap();
                    }
                }
                segment.count(output, pc);
                if is_last {
                    writeln!(output, "--rem;ip={fallthrough_lit};goto resume_dispatch;").unwrap();
                } else {
                    output.push_str("--rem;\n");
                }
            }
        }
    }
    writeln!(
        output,
        "resume_dispatch: s->pc=ip;\n\
         #if JOLT_MUSTTAIL\n\
         if((ip>>{})=={}){{JOLT_TAIL_CALL({name},s,rem,out,ctx,memory);}}\n\
         JOLT_TAIL_CALL(jolt_segment_dispatch,s,rem,out,ctx,memory);\n\
         #else\n\
         s->count=rem;return 5;\n\
         #endif\n\
         finish: s->count=rem;s->pc=ip;return status;\n\
         }}\n#undef RETURN\n",
        region.shift,
        literal(region.id),
    )
    .unwrap();
    Ok(())
}

fn branch_condition(kind: Kind) -> Option<&'static str> {
    match kind {
        Kind::BEQ => Some("a==b"),
        Kind::BNE => Some("a!=b"),
        Kind::BLT => Some("(int64_t)a<(int64_t)b"),
        Kind::BGE => Some("(int64_t)a>=(int64_t)b"),
        Kind::BLTU => Some("a<b"),
        Kind::BGEU => Some("a>=b"),
        _ => None,
    }
}

fn instruction_expr(kind: Kind, pc: u64, raw_imm: u64, imm: &str) -> Option<String> {
    match kind {
        Kind::MUL => Some("a*b".into()),
        Kind::MULH => Some("(uint64_t)(((__int128)(int64_t)a*(__int128)(int64_t)b)>>64)".into()),
        Kind::MULHSU => Some("(uint64_t)(((__int128)(int64_t)a*(__int128)b)>>64)".into()),
        Kind::MULHU => Some("(uint64_t)(((unsigned __int128)a*b)>>64)".into()),
        Kind::MULW => Some("(uint64_t)(int64_t)(int32_t)(uint32_t)(a*b)".into()),
        // Guard exceptional signed operands before a C division. Word
        // operands widen to i64 so MIN32 / -1 is representable.
        Kind::DIV => {
            Some("!b?UINT64_MAX:(b==UINT64_MAX?UINT64_C(0)-a:(uint64_t)((int64_t)a/(int64_t)b))".into())
        }
        Kind::DIVU => Some("b?a/b:UINT64_MAX".into()),
        Kind::REM => {
            Some("!b?a:(b==UINT64_MAX?UINT64_C(0):(uint64_t)((int64_t)a%(int64_t)b))".into())
        }
        Kind::REMU => Some("b?a%b:a".into()),
        Kind::DIVW => {
            Some("(uint64_t)(int64_t)(int32_t)((uint32_t)b?(int64_t)(int32_t)a/(int64_t)(int32_t)b:-1)".into())
        }
        Kind::DIVUW => {
            Some("(uint64_t)(int64_t)(int32_t)((uint32_t)b?(uint32_t)a/(uint32_t)b:UINT32_MAX)".into())
        }
        Kind::REMW => {
            Some("(uint64_t)(int64_t)(int32_t)((uint32_t)b?(int64_t)(int32_t)a%(int64_t)(int32_t)b:(int64_t)(int32_t)a)".into())
        }
        Kind::REMUW => {
            Some("(uint64_t)(int64_t)(int32_t)((uint32_t)b?(uint32_t)a%(uint32_t)b:(uint32_t)a)".into())
        }
        Kind::ADD => Some("a+b".into()),
        Kind::ADDI => Some(format!("a+{imm}")),
        Kind::SUB => Some("a-b".into()),
        Kind::ADDW => Some("(uint64_t)(int64_t)(int32_t)(uint32_t)(a+b)".into()),
        Kind::ADDIW => Some(format!("(uint64_t)(int64_t)(int32_t)(uint32_t)(a+{imm})")),
        Kind::SUBW => Some("(uint64_t)(int64_t)(int32_t)(uint32_t)(a-b)".into()),
        Kind::AND => Some("a&b".into()),
        Kind::ANDI => Some(format!("a&{imm}")),
        Kind::OR => Some("a|b".into()),
        Kind::ORI => Some(format!("a|{imm}")),
        Kind::XOR => Some("a^b".into()),
        Kind::XORI => Some(format!("a^{imm}")),
        Kind::SLT => Some("(int64_t)a<(int64_t)b".into()),
        Kind::SLTI => Some(format!("(int64_t)a<(int64_t){imm}")),
        Kind::SLTU => Some("jolt_sltu(a,b)".into()),
        Kind::SLTIU => Some(format!("a<{imm}")),
        Kind::SLL => Some("a<<(b&63)".into()),
        Kind::SLLI => Some(format!("a<<({imm}&63)")),
        Kind::SRL => Some("a>>(b&63)".into()),
        Kind::SRLI => Some(format!("a>>({imm}&63)")),
        Kind::SRA => Some("(uint64_t)((int64_t)a>>(b&63))".into()),
        Kind::SRAI => Some(format!("(uint64_t)((int64_t)a>>({imm}&63))")),
        Kind::SLLW => Some("(uint64_t)(int64_t)(int32_t)((uint32_t)a<<(b&31))".into()),
        Kind::SLLIW => Some(format!(
            "(uint64_t)(int64_t)(int32_t)((uint32_t)a<<({imm}&31))"
        )),
        Kind::SRLW => Some("(uint64_t)(int64_t)(int32_t)((uint32_t)a>>(b&31))".into()),
        Kind::SRLIW => Some(format!(
            "(uint64_t)(int64_t)(int32_t)((uint32_t)a>>({imm}&31))"
        )),
        Kind::SRAW => Some("(uint64_t)(int64_t)((int32_t)a>>(b&31))".into()),
        Kind::SRAIW => Some(format!("(uint64_t)(int64_t)((int32_t)a>>({imm}&31))")),
        Kind::LUI => Some(imm.to_owned()),
        Kind::AUIPC => Some(literal(pc.wrapping_add(raw_imm))),
        Kind::JAL | Kind::JALR => Some(literal(pc.wrapping_add(INSTRUCTION_BYTES))),
        _ => None,
    }
}
